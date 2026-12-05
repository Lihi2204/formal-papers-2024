module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Faster and shorter synthesis of Hamiltonian simulation circuits", arXiv:2404.03280,
   https://arxiv.org/abs/2404.03280. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2404_03280.CliffordGates
public import Papers.arxiv_2404_03280.Pauli

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pauli Networks, Ordered Pauli Networks, and Rotation Synthesis

This module formalizes Section 2.2 ("Pauli network synthesis", Definitions 1 and 2,
`main.tex:151-175`) of Timothée Goubault de Brugière and Simon Martiel,
*Faster and shorter synthesis of Hamiltonian simulation circuits* (`arXiv:2404.03280`).

## Main definitions

* `Papers.arxiv_2404_03280.IsCliffordCircuit`: a `Cslib.Quantum.Circuit n` whose gates are all
  Clifford operators.
* `Papers.arxiv_2404_03280.HasSupportSizeOne`: a signed Pauli operator `±P_v ∈ 𝒫*ₙ` with
  `v.supportSize = 1`.
* `Papers.arxiv_2404_03280.IsPauliNetwork`: Definition 1 (`main.tex:159-161`) in the forward
  circuit convention `W_p P_i W_p†` matching `Cslib.Quantum.Circuit.matrix` and Algorithms 1–3.
* `Papers.arxiv_2404_03280.IsAdjointPauliNetwork`: the dual left-to-right prefix formulation
  `U_p† P_i U_p` with `prefixLeftProd`.
* `Papers.arxiv_2404_03280.IsOrderedPauliNetwork`: Definition 2 (`main.tex:164-166`).
* `Papers.arxiv_2404_03280.pauliRotationProduct`: ordered unitary product
  `R_{P_{m-1}}(θ_{m-1}) ⋯ R_{P_0}(θ_0)`.
* `Papers.arxiv_2404_03280.interleaveRotations`: inserting single-qubit rotations into a
  Clifford skeleton circuit.

## Main results

* `Papers.arxiv_2404_03280.HasSupportSizeOne.exists_singleQubit_rotation`: every support-size-1
  Pauli rotation is a genuine single-qubit placed gate `place (singleEmb q) g`.
* `Papers.arxiv_2404_03280.isPauliNetwork_iff_adjoint`: exact duality between the forward
  conjugation convention `W_p P W_p†` and the adjoint left-to-right convention `U_p† P U_p`.
* `Papers.arxiv_2404_03280.source_note_cnot_gateS_conj_asymmetry`: 2-qubit witness showing
  why `D · (Z ⊗ X) · D†` has support size 1 while `D† · (Z ⊗ X) · D` has support size 2 for
  `D = CNOT_{0,1} (I ⊗ S)`.
* `Papers.arxiv_2404_03280.diagonal_isPauliNetwork_iff_ordered`: on diagonal Pauli operators,
  Pauli networks and ordered Pauli networks coincide (`main.tex:174`).
* `Papers.arxiv_2404_03280.orderedPauliNetwork_synthesizes_rotations`: inserting single-qubit
  rotations into an ordered Pauli network implements `W_L · ∏ R_{P_i}(θ_i)` in exact order.
* `Papers.arxiv_2404_03280.pauliNetwork_synthesizes_permuted_rotations`: inserting single-qubit
  rotations into an unordered Pauli network implements `W_L · ∏ R_{P_{σ(i)}}(θ_{σ(i)})`.
-/

public section

namespace Papers.arxiv_2404_03280

open Matrix Finset Cslib.Quantum Cslib.BitString

/-! ### Clifford circuits and support-size-1 Pauli rotations -/

/-- A quantum circuit is a **Clifford circuit** if every placed gate in it belongs to the
Clifford group `𝒞ₙ`. -/
def IsCliffordCircuit {n : ℕ} (C : Circuit n) : Prop :=
  ∀ g ∈ C, IsClifford g.matrix

theorem isCliffordCircuit_iff {n : ℕ} {C : Circuit n} :
    IsCliffordCircuit C ↔ ∀ g ∈ C, IsClifford g.matrix := Iff.rfl

theorem isCliffordCircuit_nil (n : ℕ) : IsCliffordCircuit ([] : Circuit n) := by
  intro g hg; simp at hg

theorem isCliffordCircuit_cons {n : ℕ} {g : PlacedGate n} {C : Circuit n}
    (hg : IsClifford g.matrix) (hC : IsCliffordCircuit C) : IsCliffordCircuit (g :: C) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hg
  · exact hC x hx

theorem isCliffordCircuit_append {n : ℕ} {C₁ C₂ : Circuit n}
    (h₁ : IsCliffordCircuit C₁) (h₂ : IsCliffordCircuit C₂) : IsCliffordCircuit (C₁ ++ C₂) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h₁ x hx
  · exact h₂ x hx

theorem isCliffordCircuit_take {n : ℕ} {C : Circuit n} (hC : IsCliffordCircuit C) (p : ℕ) :
    IsCliffordCircuit (C.take p) :=
  fun g hg => hC g (List.mem_of_mem_take hg)

/-- The unitary implemented by a Clifford circuit belongs to the Clifford group. -/
theorem IsCliffordCircuit.isClifford_matrix {n : ℕ} {C : Circuit n} (hC : IsCliffordCircuit C) :
    IsClifford (Circuit.matrix C) := by
  induction C with
  | nil => simpa using isClifford_one n
  | cons g C ih =>
    rw [Circuit.matrix_cons]
    exact isClifford_mul (ih (fun x hx => hC x (List.mem_cons_of_mem g hx)))
      (hC g List.mem_cons_self)

/-- A Hermitian Pauli operator `P ∈ 𝒫*ₙ` has **support size 1** (`main.tex:101, 160`). -/
def HasSupportSizeOne {n : ℕ} (P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  ∃ v : PauliVec n, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ P = s • pauliPlusMatrix v ∧ v.supportSize = 1

theorem hasSupportSizeOne_iff {n : ℕ} {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} :
    HasSupportSizeOne P ↔
      ∃ v : PauliVec n, ∃ s : ℂ,
        (s = 1 ∨ s = -1) ∧ P = s • pauliPlusMatrix v ∧ v.supportSize = 1 :=
  Iff.rfl

theorem HasSupportSizeOne.isPauliStar {n : ℕ} {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h : HasSupportSizeOne P) : IsPauliStar P := by
  obtain ⟨v, s, hs, rfl, _⟩ := h
  exact isPauliStar_smul hs v

/-- Every support-size-1 Pauli rotation `R_P(θ)` equals a genuine single-qubit gate placed on the
unique qubit `q` in the support of `P`. -/
theorem HasSupportSizeOne.exists_singleQubit_rotation {n : ℕ}
    {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hP : HasSupportSizeOne P) (θ : ℝ) :
    ∃ (q : Fin n) (g : Gate 1), pauliRotation P θ = (place (singleEmb q) g).1 := by
  obtain ⟨v, s, hs, rfl, hsupp⟩ := hP
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hsupp
  have hoff (k : Fin n) (hk : k ≠ q) : v.z k = false ∧ v.x k = false := by
    have hnot : k ∉ v.support := by rw [hq_eq, Finset.mem_singleton]; exact hk
    rw [PauliVec.mem_support_iff, Bool.not_eq_true, PauliVec.isNonId_eq_false_iff] at hnot
    exact hnot
  let Q1 : Matrix Bool Bool ℂ := s • singlePauliMatrix (v.z q) (v.x q)
  have hQ1_H : Q1.IsHermitian := by
    rcases hs with rfl | rfl
    · simpa [Q1] using singlePauliMatrix_isHermitian (v.z q) (v.x q)
    · simpa [Q1] using (singlePauliMatrix_isHermitian (v.z q) (v.x q)).neg
  have hQ1_sq : Q1 * Q1 = 1 := by
    simp only [Q1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, singlePauliMatrix_mul_self]
    rcases hs with rfl | rfl <;> simp
  let U1 : Matrix Bool Bool ℂ :=
    (Real.cos (θ / 2) : ℂ) • (1 : Matrix Bool Bool ℂ) - (Complex.I * (Real.sin (θ / 2) : ℂ)) • Q1
  have hU1_mem : U1 ∈ unitaryGroup Bool ℂ := by
    dsimp only [U1]
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_sub, conjTranspose_smul,
      conjTranspose_smul, conjTranspose_one, hQ1_H.eq]
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_sub, sub_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, Matrix.one_mul, hQ1_sq]
    have hcs : ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
        (-Complex.I * (Real.sin (θ / 2) : ℂ)) * (Complex.I * (Real.sin (θ / 2) : ℂ))) = 1 := by
      have h1 : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination h1 - (Real.sin (θ / 2) : ℂ) ^ 2 * hI2
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (1 : Matrix Bool Bool ℂ) a b * hcs
  let g : Gate 1 :=
    ⟨U1.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
      Matrix.submatrix_equiv_mem_unitary.mpr hU1_mem⟩
  refine ⟨q, g, ?_⟩
  have hPstar : IsPauliStar (s • pauliPlusMatrix v) := isPauliStar_smul hs v
  rw [pauliRotation_eq_cos_sub_sin hPstar.mul_self θ]
  ext y w
  rw [place_apply]
  have hiff : (∀ k, (¬∃ r : Fin 1, singleEmb q r = k) → y k = w k) ↔ ∀ k, k ≠ q → y k = w k := by
    constructor
    · intro h k hkq; exact h k (fun ⟨_, hr⟩ => hkq hr.symm)
    · intro h k hk; exact h k (fun hkq => hk ⟨0, hkq.symm⟩)
  rw [if_congr hiff rfl rfl]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    pauliPlusMatrix_apply_eq_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
  by_cases hagree : ∀ k, k ≠ q → y k = w k
  · rw [ite_eq_left hagree]
    have hrest : (∏ k ∈ Finset.univ.erase q,
          singlePauliMatrix (v.z k) (v.x k) (y k) (w k)) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hkq : k ≠ q := Finset.ne_of_mem_erase hk
      obtain ⟨hz, hx⟩ := hoff k hkq
      rw [hz, hx, singlePauliMatrix_false_false, Matrix.one_apply, ite_eq_left (hagree k hkq)]
    rw [hrest, mul_one]
    have hyw_iff : y = w ↔ y q = w q := by
      constructor
      · intro h; rw [h]
      · intro hq'; funext k
        by_cases hkq : k = q
        · subst hkq; exact hq'
        · exact hagree k hkq
    rw [if_congr hyw_iff rfl rfl]
    change (Real.cos (θ / 2) : ℂ) * (if y q = w q then 1 else 0) -
        Complex.I * (Real.sin (θ / 2) : ℂ) * (s * singlePauliMatrix (v.z q) (v.x q) (y q) (w q)) =
      U1 (y q) (w q)
    simp only [U1, Q1, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  · rw [ite_eq_right hagree]
    have hyw_ne : y ≠ w := fun h => hagree (fun k _ => congrFun h k)
    rw [ite_eq_right hyw_ne, mul_zero, zero_sub]
    push Not at hagree
    obtain ⟨k, hkq, hywk⟩ := hagree
    have hrest0 : (∏ j ∈ Finset.univ.erase q,
          singlePauliMatrix (v.z j) (v.x j) (y j) (w j)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkq, Finset.mem_univ k⟩) ?_
      obtain ⟨hz, hx⟩ := hoff k hkq
      rw [hz, hx, singlePauliMatrix_false_false, Matrix.one_apply, ite_eq_right hywk]
    rw [hrest0, mul_zero, mul_zero, mul_zero, neg_zero]

/-! ### Definition 1 (Pauli network), adjoint duality, and Definition 2 (Ordered Pauli network) -/

/-- **Definition 1 (Pauli network)** (`main.tex:159-161`) in the forward quantum-circuit convention
(`Cslib.Quantum.Circuit.matrix`): a Clifford circuit `C` is a Pauli network for `ps` iff for every
`P ∈ ps` there exists a prefix length `p ≤ C.length` whose unitary `W_p = Circuit.matrix (C.take p)`
conjugates `P` to a support-size-1 Pauli operator `W_p P W_p†`. -/
def IsPauliNetwork {n : ℕ} (C : Circuit n) (ps : List (PauliVec n)) : Prop :=
  IsCliffordCircuit C ∧
    ∀ P ∈ ps, ∃ p ≤ C.length,
      HasSupportSizeOne ((Circuit.matrix (C.take p)).1 * pauliPlusMatrix P *
        (Circuit.matrix (C.take p)).1ᴴ)

theorem isPauliNetwork_iff {n : ℕ} {C : Circuit n} {ps : List (PauliVec n)} :
    IsPauliNetwork C ps ↔
      IsCliffordCircuit C ∧
        ∀ P ∈ ps, ∃ p ≤ C.length,
          HasSupportSizeOne ((Circuit.matrix (C.take p)).1 * pauliPlusMatrix P *
            (Circuit.matrix (C.take p)).1ᴴ) :=
  Iff.rfl

/-- Adjoint of a placed gate (`U†[A]`). -/
noncomputable def placedGateAdjoint {n : ℕ} (g : PlacedGate n) : PlacedGate n where
  arity := g.arity
  gate := g.gate⁻¹
  wires := g.wires

/-- Left-to-right product `g₁ g₂ ⋯ g_p` of the first `p` gates of `C`. -/
noncomputable def prefixLeftProd {n : ℕ} (C : Circuit n) (p : ℕ) :
    unitaryGroup (Fin n → Bool) ℂ :=
  (C.take p).foldl (fun acc g => acc * g.matrix) 1

/-- Literal adjoint formulation of Definition 1 (`main.tex:160`): `U_p† P U_p` has support size 1,
where `U_p = g₁ ⋯ g_p` is the left-to-right product of the first `p` gates of `C`. -/
def IsAdjointPauliNetwork {n : ℕ} (C : Circuit n) (ps : List (PauliVec n)) : Prop :=
  IsCliffordCircuit C ∧
    ∀ P ∈ ps, ∃ p ≤ C.length,
      HasSupportSizeOne ((prefixLeftProd C p).1ᴴ * pauliPlusMatrix P * (prefixLeftProd C p).1)

private theorem placedGateAdjoint_matrix {n : ℕ} (g : PlacedGate n) :
    (placedGateAdjoint g).matrix = g.matrix⁻¹ := by
  change place g.wires g.gate⁻¹ = (place g.wires g.gate)⁻¹
  exact map_inv (place g.wires) g.gate

private theorem prefixLeftProd_map_adjoint {n : ℕ} (C : Circuit n) (p : ℕ) :
    prefixLeftProd (C.map placedGateAdjoint) p = (Circuit.matrix (C.take p))⁻¹ := by
  have hfold : ∀ (L : Circuit n) (acc : unitaryGroup (Fin n → Bool) ℂ),
      (L.map placedGateAdjoint).foldl (fun a g => a * g.matrix) acc =
        acc * (Circuit.matrix L)⁻¹ := by
    intro L
    induction L with
    | nil => intro acc; simp [Circuit.matrix]
    | cons g L ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, ih, Circuit.matrix_cons, _root_.mul_inv_rev,
        placedGateAdjoint_matrix, mul_assoc]
  rw [prefixLeftProd, ← List.map_take, hfold (C.take p) 1, one_mul]

/-- **Exact convention duality**: a circuit `C` is a forward Pauli network (`W_p P W_p†`) iff its
gatewise adjoint `C.map placedGateAdjoint` is a left-to-right adjoint Pauli network
(`U_p† P U_p`). -/
theorem isPauliNetwork_iff_adjoint {n : ℕ} (C : Circuit n) (ps : List (PauliVec n)) :
    IsPauliNetwork C ps ↔ IsAdjointPauliNetwork (C.map placedGateAdjoint) ps := by
  have hcliff : IsCliffordCircuit C ↔ IsCliffordCircuit (C.map placedGateAdjoint) := by
    constructor
    · intro h g hg
      obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
      rw [placedGateAdjoint_matrix]
      exact isClifford_inv (h g₀ hg₀)
    · intro h g hg
      have h1 := h (placedGateAdjoint g) (List.mem_map_of_mem hg)
      rw [placedGateAdjoint_matrix] at h1
      simpa using isClifford_inv h1
  constructor
  · rintro ⟨hC, hP⟩
    refine ⟨hcliff.mp hC, fun P hmem => ?_⟩
    obtain ⟨p, hp, hsupp⟩ := hP P hmem
    refine ⟨p, by simpa using hp, ?_⟩
    rw [prefixLeftProd_map_adjoint]
    have hinv_val : ((Circuit.matrix (C.take p))⁻¹ : unitaryGroup (Fin n → Bool) ℂ).1 =
        (Circuit.matrix (C.take p)).1ᴴ := rfl
    simpa [hinv_val, conjTranspose_conjTranspose] using hsupp
  · rintro ⟨hC, hP⟩
    refine ⟨hcliff.mpr hC, fun P hmem => ?_⟩
    obtain ⟨p, hp, hsupp⟩ := hP P hmem
    refine ⟨p, by simpa using hp, ?_⟩
    rw [prefixLeftProd_map_adjoint] at hsupp
    have hinv_val : ((Circuit.matrix (C.take p))⁻¹ : unitaryGroup (Fin n → Bool) ℂ).1 =
        (Circuit.matrix (C.take p)).1ᴴ := rfl
    simpa [hinv_val, conjTranspose_conjTranspose] using hsupp

/-- **Source-note witness for Definition 1 vs. Algorithm 1 conjugation direction**:
for the 2-qubit Pauli `P = Z ⊗ X` and the single-CNOT chunk `D = CNOT_{0,1} (I ⊗ S)`
(`C = [I ⊗ S, CNOT_{0,1}]`), forward conjugation `D · P · D†` has support size 1 (`I ⊗ Y`),
whereas `U_p† · P · U_p` has support size 2 for every prefix `p ≤ 2` of `C`. -/
theorem source_note_cnot_gateS_conj_asymmetry :
    let v : PauliVec 2 := ⟨![true, false], ![false, true]⟩
    let C : Circuit 2 :=
      [PlacedGate.mk 1 gateS (singleEmb 1), PlacedGate.mk 2 Gate.cnot (pairEmb 0 1 (by decide))]
    HasSupportSizeOne ((Circuit.matrix C).1 * pauliPlusMatrix v * (Circuit.matrix C).1ᴴ) ∧
      ∀ p ≤ C.length,
        ¬HasSupportSizeOne
          ((Circuit.matrix (C.take p)).1ᴴ * pauliPlusMatrix v * (Circuit.matrix (C.take p)).1) := by
  intro v C
  have hS := gateS_conj_pauliPlusMatrix (1 : Fin 2) v
  obtain ⟨s₁, hs₁, hS_eq⟩ := hS
  have hC := cnot_conj_pauliPlusMatrix (0 : Fin 2) (1 : Fin 2) (by decide) (conjS 1 v)
  obtain ⟨s₂, hs₂, hC_eq⟩ := hC
  have hmatC : (Circuit.matrix C).1 =
      (place (pairEmb 0 1 (by decide)) Gate.cnot).1 * (place (singleEmb 1) gateS).1 := by
    simp [C, Circuit.matrix, PlacedGate.matrix]
  constructor
  · refine ⟨conjCnot 0 1 (by decide) (conjS 1 v), s₁ * s₂,
      by rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp, ?_, by decide⟩
    rw [hmatC, conjTranspose_mul]
    calc ((place (pairEmb 0 1 (by decide)) Gate.cnot).1 * (place (singleEmb 1) gateS).1) *
          pauliPlusMatrix v *
          ((place (singleEmb 1) gateS).1ᴴ * (place (pairEmb 0 1 (by decide)) Gate.cnot).1ᴴ)
        = (place (pairEmb 0 1 (by decide)) Gate.cnot).1 *
            ((place (singleEmb 1) gateS).1 * pauliPlusMatrix v * (place (singleEmb 1) gateS).1ᴴ) *
            (place (pairEmb 0 1 (by decide)) Gate.cnot).1ᴴ := by simp only [mul_assoc]
      _ = (place (pairEmb 0 1 (by decide)) Gate.cnot).1 * (s₁ • pauliPlusMatrix (conjS 1 v)) *
            (place (pairEmb 0 1 (by decide)) Gate.cnot).1ᴴ := by rw [hS_eq]
      _ = (s₁ * s₂) • pauliPlusMatrix (conjCnot 0 1 (by decide) (conjS 1 v)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, hC_eq, smul_smul]
  · intro p hp
    have hv_supp : v.supportSize = 2 := by decide
    have hnot_supp_of_eq (w : PauliVec 2) (c : ℂ) (hc : c = 1 ∨ c = -1) (hw : w.supportSize = 2) :
        ¬HasSupportSizeOne (c • pauliPlusMatrix w) := by
      rintro ⟨u, s, hs, heq, hu⟩
      have hc_ne : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
      have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      have hsc : pauliPlusMatrix w = (c⁻¹ * s) • pauliPlusMatrix u := by
        calc pauliPlusMatrix w = c⁻¹ • (c • pauliPlusMatrix w) := by
              rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
          _ = c⁻¹ • (s • pauliPlusMatrix u) := by rw [heq]
          _ = (c⁻¹ * s) • pauliPlusMatrix u := by rw [smul_smul]
      have hwu := ((pauliPlusMatrix_eq_smul_iff (mul_ne_zero (inv_ne_zero hc_ne) hs_ne)).mp hsc).1
      rw [hwu, hu] at hw
      omega
    -- Check p = 0, 1, 2 directly.
    have hp_cases : p = 0 ∨ p = 1 ∨ p = 2 := by simp [C] at hp; omega
    have hS_inv_conj : ∃ t : ℂ, (t = 1 ∨ t = -1) ∧
        (place (singleEmb 1) gateS).1ᴴ * pauliPlusMatrix v * (place (singleEmb 1) gateS).1 =
          t • pauliPlusMatrix (conjS 1 v) := by
      obtain ⟨t, ht, hS2_eq⟩ := gateS_conj_pauliPlusMatrix (1 : Fin 2) (conjS 1 v)
      rw [conjS_involutive] at hS2_eq
      have hU' : (place (singleEmb (1 : Fin 2)) gateS).1ᴴ *
          (place (singleEmb (1 : Fin 2)) gateS).1 = 1 := by
        simpa [star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp (place (singleEmb (1 : Fin 2)) gateS).2
      have ht2 : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
      refine ⟨t, ht, ?_⟩
      calc (place (singleEmb (1 : Fin 2)) gateS).1ᴴ * pauliPlusMatrix v *
            (place (singleEmb (1 : Fin 2)) gateS).1
          = t • ((place (singleEmb (1 : Fin 2)) gateS).1ᴴ * (t • pauliPlusMatrix v) *
              (place (singleEmb (1 : Fin 2)) gateS).1) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ht2, one_smul]
        _ = t • ((place (singleEmb (1 : Fin 2)) gateS).1ᴴ *
              ((place (singleEmb (1 : Fin 2)) gateS).1 * pauliPlusMatrix (conjS 1 v) *
                (place (singleEmb (1 : Fin 2)) gateS).1ᴴ) *
              (place (singleEmb (1 : Fin 2)) gateS).1) := by rw [← hS2_eq]
        _ = t • (((place (singleEmb (1 : Fin 2)) gateS).1ᴴ *
              (place (singleEmb (1 : Fin 2)) gateS).1) *
              pauliPlusMatrix (conjS 1 v) *
              ((place (singleEmb (1 : Fin 2)) gateS).1ᴴ *
                (place (singleEmb (1 : Fin 2)) gateS).1)) := by
            simp only [mul_assoc]
        _ = t • pauliPlusMatrix (conjS 1 v) := by rw [hU', Matrix.one_mul, Matrix.mul_one]
    obtain ⟨tS, htS, hS_inv_eq⟩ := hS_inv_conj
    rcases hp_cases with rfl | rfl | rfl
    · simpa [C, Circuit.matrix] using hnot_supp_of_eq v 1 (Or.inl rfl) hv_supp
    · simp only [C, List.take_succ_cons, List.take_zero, Circuit.matrix_cons, Circuit.matrix_nil,
        one_mul, PlacedGate.matrix]
      rw [hS_inv_eq]
      exact hnot_supp_of_eq (conjS 1 v) tS htS (by decide)
    · have htake : C.take 2 = C := rfl
      rw [htake, hmatC, conjTranspose_mul]
      let gC : unitaryGroup (Fin 2 → Bool) ℂ :=
        place (pairEmb (0 : Fin 2) (1 : Fin 2) (by decide)) Gate.cnot
      have hcnot_H : gC.1ᴴ = gC.1 := by
        have hsq : Gate.cnot * Gate.cnot = 1 := by
          apply Subtype.ext
          change Gate.cnot.1 * Gate.cnot.1 = 1
          rw [Gate.cnot_eq_submatrix_cnotMatrix, submatrix_mul_equiv, Gate.cnotMatrix_mul_self,
            submatrix_one_equiv]
        have h2 : gC * gC = 1 := by
          dsimp only [gC]
          rw [← map_mul, hsq, map_one]
        have hU1 : gC.1ᴴ * gC.1 = 1 := by
          simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp gC.2
        have h2' : gC.1 * gC.1 = 1 := congrArg Subtype.val h2
        calc gC.1ᴴ = gC.1ᴴ * (gC.1 * gC.1) := by rw [h2', Matrix.mul_one]
          _ = (gC.1ᴴ * gC.1) * gC.1 := by simp only [mul_assoc]
          _ = gC.1 := by rw [hU1, Matrix.one_mul]
      obtain ⟨s₀, hs₀, h0⟩ := cnot_conj_pauliPlusMatrix (0 : Fin 2) (1 : Fin 2) (by decide) v
      have hfix : conjCnot 0 1 (by decide) v = v := by ext k <;> fin_cases k <;> decide
      rw [hfix] at h0
      have hprod : ((place (singleEmb (1 : Fin 2)) gateS).1ᴴ * gC.1ᴴ) * pauliPlusMatrix v *
            (gC.1 * (place (singleEmb (1 : Fin 2)) gateS).1) =
          (s₀ * tS) • pauliPlusMatrix (conjS 1 v) := by
        calc ((place (singleEmb (1 : Fin 2)) gateS).1ᴴ * gC.1ᴴ) * pauliPlusMatrix v *
                (gC.1 * (place (singleEmb (1 : Fin 2)) gateS).1)
            = (place (singleEmb (1 : Fin 2)) gateS).1ᴴ *
                (gC.1 * pauliPlusMatrix v * gC.1ᴴ) *
                (place (singleEmb (1 : Fin 2)) gateS).1 := by
              rw [hcnot_H]; simp only [mul_assoc]
          _ = (place (singleEmb (1 : Fin 2)) gateS).1ᴴ * (s₀ • pauliPlusMatrix v) *
                (place (singleEmb (1 : Fin 2)) gateS).1 := by rw [h0]
          _ = (s₀ * tS) • pauliPlusMatrix (conjS 1 v) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, hS_inv_eq, smul_smul]
      change HasSupportSizeOne (((place (singleEmb (1 : Fin 2)) gateS).1ᴴ * gC.1ᴴ) *
        pauliPlusMatrix v * (gC.1 * (place (singleEmb (1 : Fin 2)) gateS).1)) → False
      rw [hprod]
      exact hnot_supp_of_eq (conjS 1 v) (s₀ * tS)
        (by rcases hs₀ with rfl | rfl <;> rcases htS with rfl | rfl <;> simp) (by decide)

/-- **Definition 2 (Ordered Pauli network)** (`main.tex:164-166`): a Clifford circuit `C` is an
ordered Pauli network for a sequence `ps = (P₀, …, P_{m-1})` iff there exist prefix positions
`pos : Fin m → ℕ` (with `pos i ≤ C.length`) reducing each `P_i` to support size 1 such that
whenever `i < j` and `[P_i, P_j] ≠ 0` (`symplecticForm (ps.get i) (ps.get j) = true`),
`pos i ≤ pos j`. -/
def IsOrderedPauliNetwork {n : ℕ} (C : Circuit n) (ps : List (PauliVec n)) : Prop :=
  IsCliffordCircuit C ∧
    ∃ pos : Fin ps.length → ℕ,
      (∀ i : Fin ps.length, pos i ≤ C.length ∧
        HasSupportSizeOne ((Circuit.matrix (C.take (pos i))).1 *
          pauliPlusMatrix (ps.get i) * (Circuit.matrix (C.take (pos i))).1ᴴ)) ∧
      (∀ i j : Fin ps.length, i < j →
        PauliVec.symplecticForm (ps.get i) (ps.get j) = true → pos i ≤ pos j)

theorem isOrderedPauliNetwork_iff {n : ℕ} {C : Circuit n} {ps : List (PauliVec n)} :
    IsOrderedPauliNetwork C ps ↔
      IsCliffordCircuit C ∧
        ∃ pos : Fin ps.length → ℕ,
          (∀ i : Fin ps.length, pos i ≤ C.length ∧
            HasSupportSizeOne ((Circuit.matrix (C.take (pos i))).1 *
              pauliPlusMatrix (ps.get i) * (Circuit.matrix (C.take (pos i))).1ᴴ)) ∧
          (∀ i j : Fin ps.length, i < j →
            PauliVec.symplecticForm (ps.get i) (ps.get j) = true → pos i ≤ pos j) :=
  Iff.rfl

/-- Every ordered Pauli network is a Pauli network. -/
theorem IsOrderedPauliNetwork.isPauliNetwork {n : ℕ} {C : Circuit n} {ps : List (PauliVec n)}
    (h : IsOrderedPauliNetwork C ps) : IsPauliNetwork C ps := by
  obtain ⟨hC, pos, hpos, _⟩ := h
  refine ⟨hC, fun P hP => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hP
  exact ⟨pos i, (hpos i).1, (hpos i).2⟩

/-- **Diagonal coincidence** (`main.tex:174`): when restricted to diagonal Pauli operators
(`x = 0`), Pauli networks and ordered Pauli networks coincide. -/
theorem diagonal_isPauliNetwork_iff_ordered {n : ℕ} {C : Circuit n} {ps : List (PauliVec n)}
    (hdiag : ∀ P ∈ ps, P.IsDiagonal) :
    IsPauliNetwork C ps ↔ IsOrderedPauliNetwork C ps := by
  refine ⟨fun ⟨hC, hP⟩ => ?_, IsOrderedPauliNetwork.isPauliNetwork⟩
  classical
  have hex : ∀ i : Fin ps.length, ∃ p ≤ C.length,
      HasSupportSizeOne ((Circuit.matrix (C.take p)).1 *
        pauliPlusMatrix (ps.get i) * (Circuit.matrix (C.take p)).1ᴴ) :=
    fun i => hP (ps.get i) (List.get_mem ps i)
  refine ⟨hC, fun i => (hex i).choose, fun i => (hex i).choose_spec, fun i j _ hsymp => ?_⟩
  have hfalse := PauliVec.symplecticForm_of_isDiagonal
    (hdiag (ps.get i) (List.get_mem ps i)) (hdiag (ps.get j) (List.get_mem ps j))
  rw [hfalse] at hsymp
  exact absurd hsymp (by decide)

/-! ### Ordered rotation product and circuit synthesis from a Pauli network -/

/-- Ordered unitary product `R_{P_{m-1}}(θ_{m-1}) ⋯ R_{P_1}(θ_1) R_{P_0}(θ_0)` implementing a
sequence of Pauli rotations (with `P_0` applied first to input states). -/
noncomputable def pauliRotationListProd {n : ℕ} :
    List (PauliVec n × ℝ) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | [] => 1
  | (v, θ) :: rest => pauliRotationListProd rest * pauliRotation (pauliPlusMatrix v) θ

@[simp]
theorem pauliRotationListProd_nil (n : ℕ) :
    pauliRotationListProd ([] : List (PauliVec n × ℝ)) = 1 := by rfl

@[simp]
theorem pauliRotationListProd_cons {n : ℕ} (v : PauliVec n) (θ : ℝ) (rest : List (PauliVec n × ℝ)) :
    pauliRotationListProd ((v, θ) :: rest) =
      pauliRotationListProd rest * pauliRotation (pauliPlusMatrix v) θ := by rfl

theorem pauliRotationListProd_append {n : ℕ} (l₁ l₂ : List (PauliVec n × ℝ)) :
    pauliRotationListProd (l₁ ++ l₂) = pauliRotationListProd l₂ * pauliRotationListProd l₁ := by
  induction l₁ with
  | nil => simp
  | cons x l₁ ih =>
    rcases x with ⟨v, θ⟩
    simp [ih, mul_assoc]

/-- Ordered unitary product of Pauli rotations indexed by `Fin ps.length`. -/
noncomputable def pauliRotationProduct {n : ℕ} (ps : List (PauliVec n))
    (θ : Fin ps.length → ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliRotationListProd ((List.finRange ps.length).map fun i => (ps.get i, θ i))

/-- Interleave single-qubit rotation gates `(pos, gate)` into a Clifford circuit `C` at the
specified gate positions, assuming `rots` is sorted in non-decreasing order of `pos` and
shifted relative to the current prefix length `offset`. -/
def interleaveFrom {n : ℕ} : ℕ → Circuit n → List (ℕ × PlacedGate n) → Circuit n
  | _, C, [] => C
  | _, [], rots => rots.map Prod.snd
  | offset, g :: C, (p, rg) :: rots =>
    if p ≤ offset then
      rg :: interleaveFrom offset (g :: C) rots
    else
      g :: interleaveFrom (offset + 1) C ((p, rg) :: rots)
termination_by _ C rots => C.length + rots.length

/-- Interleave sorted single-qubit rotation gates into a Clifford circuit `C`. -/
def interleaveRotations {n : ℕ} (C : Circuit n) (rots : List (ℕ × PlacedGate n)) : Circuit n :=
  interleaveFrom 0 C rots

private theorem interleaveFrom_nil {n : ℕ} (offset : ℕ) (rots : List (ℕ × PlacedGate n)) :
    interleaveFrom offset ([] : Circuit n) rots = rots.map Prod.snd := by
  cases rots <;> simp [interleaveFrom]

/-- **Core interleaving synthesis lemma**: inserting single-qubit rotation gates `rg_k` (whose
unitary equals `R_{W_{p_k} P_k W_{p_k}†}(θ_k)`) at non-decreasing positions `p_0 ≤ ⋯ ≤ p_{m-1}`
into a Clifford circuit `C` produces a circuit whose unitary is exactly
`(Circuit.matrix C).1 * pauliRotationListProd [(P_0, θ_0), …]`. -/
theorem interleaveFrom_matrix {n : ℕ} (offset : ℕ) (W_pre : unitaryGroup (Fin n → Bool) ℂ)
    (C : Circuit n) (items : List (ℕ × PlacedGate n × PauliVec n × ℝ))
    (hsorted : items.Pairwise (fun a b => a.1 ≤ b.1))
    (hge : ∀ x ∈ items, offset ≤ x.1 ∧ x.1 ≤ offset + C.length)
    (hrot : ∀ x ∈ items,
      x.2.1.matrix.1 =
        pauliRotation
          (((Circuit.matrix (C.take (x.1 - offset))) * W_pre).1 * pauliPlusMatrix x.2.2.1 *
            ((Circuit.matrix (C.take (x.1 - offset))) * W_pre).1ᴴ) x.2.2.2) :
    (Circuit.matrix (interleaveFrom offset C (items.map fun x => (x.1, x.2.1)))).1 * W_pre.1 =
      (Circuit.matrix C * W_pre).1 *
        pauliRotationListProd (items.map fun x => (x.2.2.1, x.2.2.2)) := by
  induction hn : C.length + items.length using Nat.strong_induction_on
    generalizing offset W_pre C items with
  | ind m ih =>
  cases items with
  | nil =>
    simp [interleaveFrom]
  | cons x rest =>
    rcases x with ⟨p, rg, v, θ⟩
    cases C with
    | nil =>
      have hpo : p = offset := by
        have h1 := (hge (p, rg, v, θ) List.mem_cons_self)
        simp at h1; omega
      subst hpo
      have hrot_hd := hrot (p, rg, v, θ) List.mem_cons_self
      simp only [Nat.sub_self, List.take_zero, Circuit.matrix_nil, one_mul] at hrot_hd
      have hih := ih (0 + rest.length)
        (by simp only [List.length_nil, List.length_cons] at hn ⊢; omega)
        p W_pre [] rest (List.pairwise_cons.mp hsorted).2
        (fun y hy => hge y (List.mem_cons_of_mem _ hy))
        (fun y hy => hrot y (List.mem_cons_of_mem _ hy)) rfl
      simp only [List.map_cons, interleaveFrom_nil, List.map_map, Function.comp_def,
        Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Submonoid.coe_mul] at hih ⊢
      have hcomm := clifford_mul_pauliRotation W_pre (isPauliStar_pauliPlusMatrix v) θ
      calc ((Circuit.matrix (List.map (fun x => x.2.1) rest)).1 * rg.matrix.1) * W_pre.1
          = (Circuit.matrix (List.map (fun x => x.2.1) rest)).1 * (rg.matrix.1 * W_pre.1) := by
            simp only [mul_assoc]
        _ = (Circuit.matrix (List.map (fun x => x.2.1) rest)).1 *
              (W_pre.1 * pauliRotation (pauliPlusMatrix v) θ) := by rw [hrot_hd, ← hcomm]
        _ = ((Circuit.matrix (List.map (fun x => x.2.1) rest)).1 * W_pre.1) *
              pauliRotation (pauliPlusMatrix v) θ := by simp only [mul_assoc]
        _ = W_pre.1 * (pauliRotationListProd (List.map (fun x => (x.2.2.1, x.2.2.2)) rest) *
              pauliRotation (pauliPlusMatrix v) θ) := by rw [hih, mul_assoc]
    | cons g C' =>
      by_cases hle : p ≤ offset
      · have hpo : p = offset := by
          have h1 := (hge (p, rg, v, θ) List.mem_cons_self).1; omega
        subst hpo
        have hrot_hd := hrot (p, rg, v, θ) List.mem_cons_self
        simp only [Nat.sub_self, List.take_zero, Circuit.matrix_nil, one_mul] at hrot_hd
        have hih := ih ((g :: C').length + rest.length)
          (by simp only [List.length_cons] at hn ⊢; omega) p W_pre (g :: C')
          rest (List.pairwise_cons.mp hsorted).2
          (fun y hy => hge y (List.mem_cons_of_mem _ hy))
          (fun y hy => hrot y (List.mem_cons_of_mem _ hy)) rfl
        simp only [List.map_cons, interleaveFrom, hle, ↓reduceIte, Circuit.matrix_cons,
          Submonoid.coe_mul] at hih ⊢
        have hcomm := clifford_mul_pauliRotation W_pre (isPauliStar_pauliPlusMatrix v) θ
        calc ((Circuit.matrix (interleaveFrom p (g :: C')
                (List.map (fun x => (x.1, x.2.1)) rest))).1 * rg.matrix.1) * W_pre.1
            = (Circuit.matrix (interleaveFrom p (g :: C')
                (List.map (fun x => (x.1, x.2.1)) rest))).1 * (rg.matrix.1 * W_pre.1) := by
              simp only [mul_assoc]
          _ = (Circuit.matrix (interleaveFrom p (g :: C')
                (List.map (fun x => (x.1, x.2.1)) rest))).1 *
                (W_pre.1 * pauliRotation (pauliPlusMatrix v) θ) := by rw [hrot_hd, ← hcomm]
          _ = ((Circuit.matrix (interleaveFrom p (g :: C')
                (List.map (fun x => (x.1, x.2.1)) rest))).1 * W_pre.1) *
                pauliRotation (pauliPlusMatrix v) θ := by simp only [mul_assoc]
          _ = ((Circuit.matrix C').1 * g.matrix.1 * W_pre.1) *
                (pauliRotationListProd (List.map (fun x => (x.2.2.1, x.2.2.2)) rest) *
                  pauliRotation (pauliPlusMatrix v) θ) := by
              rw [hih, mul_assoc]
      · have hgt : offset < p := Nat.lt_of_not_ge hle
        have hge' : ∀ y ∈ (p, rg, v, θ) :: rest,
            offset + 1 ≤ y.1 ∧ y.1 ≤ offset + 1 + C'.length := by
          intro y hy
          have h0 := hge y hy
          simp only [List.length_cons] at h0
          rcases List.mem_cons.mp hy with rfl | hy'
          · omega
          · have hpy : p ≤ y.1 := (List.pairwise_cons.mp hsorted).1 y hy'
            omega
        have hrot' : ∀ y ∈ (p, rg, v, θ) :: rest,
            y.2.1.matrix.1 =
              pauliRotation
                (((Circuit.matrix (C'.take (y.1 - (offset + 1)))) * (g.matrix * W_pre)).1 *
                  pauliPlusMatrix y.2.2.1 *
                  ((Circuit.matrix (C'.take (y.1 - (offset + 1)))) * (g.matrix * W_pre)).1ᴴ)
                y.2.2.2 := by
          intro y hy
          have hy_ge := (hge' y hy).1
          have hsub : y.1 - offset = (y.1 - (offset + 1)) + 1 := by omega
          have htake : (g :: C').take (y.1 - offset) = g :: C'.take (y.1 - (offset + 1)) := by
            rw [hsub, List.take_succ_cons]
          have hUeq : Circuit.matrix ((g :: C').take (y.1 - offset)) * W_pre =
              Circuit.matrix (C'.take (y.1 - (offset + 1))) * (g.matrix * W_pre) := by
            rw [htake, Circuit.matrix_cons, mul_assoc]
          have h0 := hrot y hy
          rw [hUeq] at h0
          exact h0
        have hih := ih (C'.length + ((p, rg, v, θ) :: rest).length)
          (by simp only [List.length_cons] at hn ⊢; omega) (offset + 1) (g.matrix * W_pre) C'
          ((p, rg, v, θ) :: rest) hsorted hge' hrot' rfl
        simp only [List.map_cons, interleaveFrom, hle, ↓reduceIte, Circuit.matrix_cons,
          Submonoid.coe_mul] at hih ⊢
        calc ((Circuit.matrix (interleaveFrom (offset + 1) C'
                ((p, rg) :: List.map (fun x => (x.1, x.2.1)) rest))).1 * g.matrix.1) * W_pre.1
            = (Circuit.matrix (interleaveFrom (offset + 1) C'
                ((p, rg) :: List.map (fun x => (x.1, x.2.1)) rest))).1 *
                (g.matrix.1 * W_pre.1) := by simp only [mul_assoc]
          _ = ((Circuit.matrix C').1 * (g.matrix.1 * W_pre.1)) *
                (pauliRotationListProd (List.map (fun x => (x.2.2.1, x.2.2.2)) rest) *
                  pauliRotation (pauliPlusMatrix v) θ) := by simpa using hih
          _ = ((Circuit.matrix C').1 * g.matrix.1 * W_pre.1) *
                (pauliRotationListProd (List.map (fun x => (x.2.2.1, x.2.2.2)) rest) *
                  pauliRotation (pauliPlusMatrix v) θ) := by simp only [mul_assoc]

/-! ### Stable insertion sort preserving ordered Pauli rotation products -/

/-- Stable insertion by natural key `key : α → ℕ`. -/
def insertByKey {α : Type*} (key : α → ℕ) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertByKey key x ys

/-- Stable insertion sort by natural key `key : α → ℕ`. -/
def sortByKey {α : Type*} (key : α → ℕ) : List α → List α
  | [] => []
  | x :: xs => insertByKey key x (sortByKey key xs)

private theorem insertByKey_perm {α : Type*} (key : α → ℕ) (x : α) (l : List α) :
    (insertByKey key x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertByKey]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sortByKey_perm {α : Type*} (key : α → ℕ) (l : List α) :
    (sortByKey key l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (insertByKey_perm key x _).trans (List.Perm.cons x ih)

private theorem insertByKey_pairwise {α : Type*} (key : α → ℕ) (x : α) {l : List α}
    (hl : l.Pairwise (fun a b => key a ≤ key b)) :
    (insertByKey key x l).Pairwise (fun a b => key a ≤ key b) := by
  induction l with
  | nil => simp [insertByKey]
  | cons y ys ih =>
    simp only [insertByKey]
    split_ifs with hxy
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, hl⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxy
      · exact le_trans hxy ((List.pairwise_cons.mp hl).1 z hz')
    · rw [List.pairwise_cons] at hl ⊢
      refine ⟨fun z hz => ?_, ih hl.2⟩
      have hmem := (insertByKey_perm key x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hmem with rfl | hz'
      · omega
      · exact hl.1 z hz'

theorem sortByKey_pairwise {α : Type*} (key : α → ℕ) (l : List α) :
    (sortByKey key l).Pairwise (fun a b => key a ≤ key b) := by
  induction l with
  | nil => simp [sortByKey]
  | cons x xs ih => exact insertByKey_pairwise key x ih

private theorem insertByKey_pauliRotationListProd {n : ℕ} (ps : List (PauliVec n))
    (θ : Fin ps.length → ℝ) (pos : Fin ps.length → ℕ)
    (hord : ∀ i j : Fin ps.length, i < j →
      PauliVec.symplecticForm (ps.get i) (ps.get j) = true → pos i ≤ pos j)
    (x : Fin ps.length) (l : List (Fin ps.length)) (hxl : ∀ y ∈ l, x < y) :
    pauliRotationListProd ((insertByKey pos x l).map fun i => (ps.get i, θ i)) =
      pauliRotationListProd ((x :: l).map fun i => (ps.get i, θ i)) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertByKey]
    split_ifs with hle
    · rfl
    · have hxy : x < y := hxl y List.mem_cons_self
      have hsymp : PauliVec.symplecticForm (ps.get x) (ps.get y) = false := by
        cases hs : PauliVec.symplecticForm (ps.get x) (ps.get y)
        · rfl
        · exact absurd (hord x y hxy hs) hle
      have hcomm : Commute (pauliRotation (pauliPlusMatrix (ps.get x)) (θ x))
          (pauliRotation (pauliPlusMatrix (ps.get y)) (θ y)) :=
        pauliRotation_commute_of_commute (pauliPlusMatrix_mul_self _) (pauliPlusMatrix_mul_self _)
          ((commute_pauliPlusMatrix_iff _ _).mpr hsymp) (θ x) (θ y)
      simp only [List.map_cons, pauliRotationListProd_cons]
      rw [ih (fun z hz => hxl z (List.mem_cons_of_mem y hz))]
      simp only [List.map_cons, pauliRotationListProd_cons, mul_assoc]
      rw [hcomm.eq]

private theorem sortByKey_pauliRotationListProd {n : ℕ} (ps : List (PauliVec n))
    (θ : Fin ps.length → ℝ) (pos : Fin ps.length → ℕ)
    (hord : ∀ i j : Fin ps.length, i < j →
      PauliVec.symplecticForm (ps.get i) (ps.get j) = true → pos i ≤ pos j)
    (l : List (Fin ps.length)) (hinc : l.Pairwise (· < ·)) :
    pauliRotationListProd ((sortByKey pos l).map fun i => (ps.get i, θ i)) =
      pauliRotationListProd (l.map fun i => (ps.get i, θ i)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.pairwise_cons] at hinc
    simp only [sortByKey]
    have hxl : ∀ y ∈ sortByKey pos xs, x < y := fun y hy =>
      hinc.1 y ((sortByKey_perm pos xs).mem_iff.mp hy)
    rw [insertByKey_pauliRotationListProd ps θ pos hord x (sortByKey pos xs) hxl]
    simp only [List.map_cons, pauliRotationListProd_cons]
    rw [ih hinc.2]

/-- **Exact Hamiltonian / Pauli rotation synthesis from an ordered Pauli network**
(`main.tex:153-172, 850`): given any ordered Pauli network `C` for a sequence `ps` of Pauli
operators and arbitrary real rotation angles `θ`, inserting one single-qubit Pauli rotation gate
per element of `ps` into `C` produces a quantum circuit `C_synth` whose unitary matrix equals
`(Circuit.matrix C).1 * pauliRotationProduct ps θ` identically. -/
theorem orderedPauliNetwork_synthesizes_rotations {n : ℕ} {C : Circuit n} {ps : List (PauliVec n)}
    (hC : IsOrderedPauliNetwork C ps) (θ : Fin ps.length → ℝ) :
    ∃ (rots : List (ℕ × PlacedGate n)),
      rots.length = ps.length ∧
      (∀ r ∈ rots, r.2.arity = 1) ∧
      (Circuit.matrix (interleaveRotations C rots)).1 =
        (Circuit.matrix C).1 * pauliRotationProduct ps θ := by
  obtain ⟨_, pos, hpos, hord⟩ := hC
  classical
  have hgate : ∀ i : Fin ps.length, ∃ g : PlacedGate n, g.arity = 1 ∧
      g.matrix.1 = pauliRotation
        ((Circuit.matrix (C.take (pos i))).1 * pauliPlusMatrix (ps.get i) *
          (Circuit.matrix (C.take (pos i))).1ᴴ) (θ i) := by
    intro i
    obtain ⟨q, g1, hg1⟩ := (hpos i).2.exists_singleQubit_rotation (θ i)
    exact ⟨PlacedGate.mk 1 g1 (singleEmb q), rfl, hg1.symm⟩
  let idxSorted : List (Fin ps.length) := sortByKey pos (List.finRange ps.length)
  let items : List (ℕ × PlacedGate n × PauliVec n × ℝ) :=
    idxSorted.map fun i => (pos i, (hgate i).choose, ps.get i, θ i)
  refine ⟨items.map fun x => (x.1, x.2.1), ?_, ?_, ?_⟩
  · simp only [items, List.length_map, idxSorted]
    exact (sortByKey_perm pos (List.finRange ps.length)).length_eq.trans (List.length_finRange)
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact (hgate i).choose_spec.1
  · have hsorted : items.Pairwise (fun a b => a.1 ≤ b.1) := by
      rw [List.pairwise_map]
      exact sortByKey_pairwise pos (List.finRange ps.length)
    have hge : ∀ x ∈ items, 0 ≤ x.1 ∧ x.1 ≤ 0 + C.length := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact ⟨Nat.zero_le _, by simpa using (hpos i).1⟩
    have hrot : ∀ x ∈ items,
        x.2.1.matrix.1 =
          pauliRotation
            (((Circuit.matrix (C.take (x.1 - 0))) * (1 : unitaryGroup (Fin n → Bool) ℂ)).1 *
              pauliPlusMatrix x.2.2.1 *
              ((Circuit.matrix (C.take (x.1 - 0))) * (1 : unitaryGroup (Fin n → Bool) ℂ)).1ᴴ)
            x.2.2.2 := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      simpa using (hgate i).choose_spec.2
    have hmain := interleaveFrom_matrix 0 1 C items hsorted hge hrot
    simp only [Submonoid.coe_one, mul_one] at hmain
    rw [interleaveRotations, hmain]
    congr 1
    have hmap : items.map (fun x => (x.2.2.1, x.2.2.2)) =
        idxSorted.map (fun i => (ps.get i, θ i)) := by
      simp only [items, List.map_map]; rfl
    rw [hmap, pauliRotationProduct]
    have hfin_inc : (List.finRange ps.length).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simpa [List.getElem_finRange] using hij
    exact sortByKey_pauliRotationListProd ps θ pos hord (List.finRange ps.length) hfin_inc

/-- **Unordered synthesis from a Pauli network** (`main.tex:153-162`): given any Pauli network `C`
for `ps` and arbitrary real angles `θ`, inserting one single-qubit rotation gate per element of
`ps` into `C` produces a circuit implementing `(Circuit.matrix C).1` times the rotations in a
permuted order `idxSorted` (`idxSorted.Perm (List.finRange ps.length)`). -/
theorem pauliNetwork_synthesizes_permuted_rotations {n : ℕ} {C : Circuit n} {ps : List (PauliVec n)}
    (hC : IsPauliNetwork C ps) (θ : Fin ps.length → ℝ) :
    ∃ (rots : List (ℕ × PlacedGate n)) (ord : List (Fin ps.length)),
      ord.Perm (List.finRange ps.length) ∧
      rots.length = ps.length ∧
      (∀ r ∈ rots, r.2.arity = 1) ∧
      (Circuit.matrix (interleaveRotations C rots)).1 =
        (Circuit.matrix C).1 * pauliRotationListProd (ord.map fun i => (ps.get i, θ i)) := by
  obtain ⟨_, hP⟩ := hC
  classical
  have hpos_ex : ∀ i : Fin ps.length, ∃ p ≤ C.length,
      HasSupportSizeOne ((Circuit.matrix (C.take p)).1 * pauliPlusMatrix (ps.get i) *
        (Circuit.matrix (C.take p)).1ᴴ) :=
    fun i => hP (ps.get i) (List.get_mem ps i)
  let pos : Fin ps.length → ℕ := fun i => (hpos_ex i).choose
  have hgate : ∀ i : Fin ps.length, ∃ g : PlacedGate n, g.arity = 1 ∧
      g.matrix.1 = pauliRotation
        ((Circuit.matrix (C.take (pos i))).1 * pauliPlusMatrix (ps.get i) *
          (Circuit.matrix (C.take (pos i))).1ᴴ) (θ i) := by
    intro i
    obtain ⟨q, g1, hg1⟩ := (hpos_ex i).choose_spec.2.exists_singleQubit_rotation (θ i)
    exact ⟨PlacedGate.mk 1 g1 (singleEmb q), rfl, hg1.symm⟩
  let idxSorted : List (Fin ps.length) := sortByKey pos (List.finRange ps.length)
  let items : List (ℕ × PlacedGate n × PauliVec n × ℝ) :=
    idxSorted.map fun i => (pos i, (hgate i).choose, ps.get i, θ i)
  refine ⟨items.map fun x => (x.1, x.2.1), idxSorted, sortByKey_perm pos _, ?_, ?_, ?_⟩
  · simp only [items, List.length_map, idxSorted]
    exact (sortByKey_perm pos (List.finRange ps.length)).length_eq.trans (List.length_finRange)
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact (hgate i).choose_spec.1
  · have hsorted : items.Pairwise (fun a b => a.1 ≤ b.1) := by
      rw [List.pairwise_map]
      exact sortByKey_pairwise pos (List.finRange ps.length)
    have hge : ∀ x ∈ items, 0 ≤ x.1 ∧ x.1 ≤ 0 + C.length := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact ⟨Nat.zero_le _, by simpa using (hpos_ex i).choose_spec.1⟩
    have hrot : ∀ x ∈ items,
        x.2.1.matrix.1 =
          pauliRotation
            (((Circuit.matrix (C.take (x.1 - 0))) * (1 : unitaryGroup (Fin n → Bool) ℂ)).1 *
              pauliPlusMatrix x.2.2.1 *
              ((Circuit.matrix (C.take (x.1 - 0))) * (1 : unitaryGroup (Fin n → Bool) ℂ)).1ᴴ)
            x.2.2.2 := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      simpa using (hgate i).choose_spec.2
    have hmain := interleaveFrom_matrix 0 1 C items hsorted hge hrot
    simp only [Submonoid.coe_one, mul_one] at hmain
    rw [interleaveRotations, hmain]
    have hmap : items.map (fun x => (x.2.2.1, x.2.2.2)) =
        idxSorted.map (fun i => (ps.get i, θ i)) := by
      simp only [items, List.map_map]; rfl
    rw [hmap]

end Papers.arxiv_2404_03280
