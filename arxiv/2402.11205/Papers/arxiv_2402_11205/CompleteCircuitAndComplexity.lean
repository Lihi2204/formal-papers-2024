module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diyi Liu, Weijie Du, Lin Lin, James P.
   Vary, Chao Yang, "An Efficient Quantum Circuit for Block Encoding a Pairing Hamiltonian",
   arXiv:2402.11205 (v1), https://arxiv.org/abs/2402.11205. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11205.SparseAndSelectCircuit

/-!
# Controlled-Rotation Circuit, Complete Circuit, and Two-CNOT Swap (`arXiv:2402.11205v1`)

This module formalizes Sections 4.2 and 4.3 (`circuit.tex:365-587`), the two-CNOT controlled-swap
simplification of Section 4.4 (`circuit.tex:592`), and the direct $2n$-spin-orbital fermion-pair
circuit of Section 5.2 (`examples.tex:241-292`) of D. Liu, W. Du, L. Lin, J. P. Vary, and C. Yang,
*"An Efficient Quantum Circuit for Block Encoding a Pairing Hamiltonian"* (`arXiv:2402.11205v1`)
under standard Lean axioms:

1. **$O_{\mathcal{H}}$ Controlled-Rotation Circuit (`circuit.tex` Section 4.2, Figures 8–9)**:
   `ohTermGate`, unitarity, basis action, angle-factor comparison `rotYBool_arccos_zero_ne_givens`,
   Figure 8 check `ohTermGate_fig8_101`, commutativity `ohTermGate_comm`, permutation invariance
   `ohTermGate_list_prod_perm`, and sequential product `ohCircuit` (`ohCircuit_mulVec_zero`).
2. **Complete Circuit $U_{\mathcal{H}}$ (`circuit.tex` Section 4.3, Figure 10) and Direct
   $2n$-Fermion Circuit (`examples.tex` Section 5.2, Figure 14)**:
   `UHReg`, `uhDiffusion`, `uhOH`, `uhOC`, `uhCompleteCircuit`, state evolution via
   `validationBit`, post-selected matrix-element identity `uhCompleteCircuit_entry_zero`, two-pair
   diagonal counterexample `eq27_single_term_fails_on_two_pair_diagonal`,
   `uhCompleteCircuit_isExactQubitBlockEncoding`, and `fermionUHCircuit_isExactQubitBlockEncoding`.
3. **Two-CNOT Swap Simplification (`circuit.tex` Section 4.4)**:
   `cnotAToFock`, `two_cnotAToFock_eq_swap_of_ne`, `uBlockOffDiagTwoCNOT`, and
   `uhCompleteCircuitTwoCNOT_isExactQubitBlockEncoding` (elementary gate-count synthesis and
   $\mathcal{O}(\mathrm{poly}(n)\log n)$ scaling are proved in `GateComplexity.lean`).

## Main declarations

- `Papers.arxiv_2402_11205.ohTermGate`, `Papers.arxiv_2402_11205.ohCircuit`,
  `Papers.arxiv_2402_11205.ohTermGate_comm`, `Papers.arxiv_2402_11205.ohCircuit_mulVec_zero`.
- `Papers.arxiv_2402_11205.UHReg`, `Papers.arxiv_2402_11205.uhCompleteCircuit`,
  `Papers.arxiv_2402_11205.uhAncillaEquiv`,
  `Papers.arxiv_2402_11205.uhCompleteCircuit_entry_zero`,
  `Papers.arxiv_2402_11205.uhCompleteCircuit_isExactQubitBlockEncoding`,
  `Papers.arxiv_2402_11205.fermionUHCircuit_isExactQubitBlockEncoding`.
- `Papers.arxiv_2402_11205.cnotAToFock`, `Papers.arxiv_2402_11205.uBlockOffDiagTwoCNOT`,
  `Papers.arxiv_2402_11205.uhCompleteCircuitTwoCNOT_isExactQubitBlockEncoding`.

## Source correspondence

- `\label{sec:Oh}` (`circuit.tex:365-419`, `\label{fig:oa2}`, `\label{fig:oa1}`):
  `ohTermGate`, `ohTermGate_mem_unitaryGroup`, `ohTermGate_mulVec_single`,
  `ohTermGate_two_arccos_mulVec_zero`, `rotYBool_arccos_zero_ne_givens`, `ohTermGate_fig8_101`,
  `ohTermGate_comm`, `ohTermGate_list_prod_perm`, `ohCircuit`, `ohCircuit_eq_forward_prod`,
  `ohCircuit_mulVec_zero`.
- `circuit.tex:541-587` (Section 4.3, `\label{fig:completeU}`, `\label{equ:circa}`):
  `UHReg`, `uhDiffusion`, `uhOH`, `uhOC`, `uhCompleteCircuit`, `uhOH_uhDiffusion_mulVec_zero`,
  `uhOC_uhOH_uhDiffusion_mulVec_zero`, `uhCompleteCircuit_entry_zero`,
  `eq27_single_term_fails_on_two_pair_diagonal`, `uhCompleteCircuit_isExactQubitBlockEncoding`.
- `examples.tex:241-292` (Section 5.2, `\label{fig:u3}`): `fermionPqCond`, `fermionUBlock`,
  `fermionOCGateCircuit`, `fermionUHCircuit`, `fermionUHCircuit_isExactQubitBlockEncoding`.
- `\label{sec:GateComplexity}` (`circuit.tex:592`): `cnotAToFock`,
  `two_cnotAToFock_eq_swap_of_ne`, `uBlockOffDiagTwoCNOT`, `uBlockOffDiagTwoCNOT_mulVec_true_false`,
  `uhCompleteCircuitTwoCNOT_isExactQubitBlockEncoding`.

## Formalization notes

1. **Rotation-angle factor of $2$ in $O_{\mathcal{H}}^{(\ell)}$ (`circuit.tex:374`)**: under
   $R_y(\theta) = \exp(-i \frac{\theta}{2} Y)$, preparing $v_\ell |0\rangle +
   \sqrt{1 - v_\ell^2}|1\rangle$ from $|0\rangle$ requires $\theta_\ell = 2\arccos(v_\ell)$ rather
   than $\arccos(v_\ell)$ (`rotYBool_arccos_zero_ne_givens`).
2. **Post-selected matrix-element summation in `circuit.tex:584`**: when multiple diagonal terms
   $p = q$ satisfy `pqCond p q j` simultaneously on a multi-pair state, their amplitudes sum in
   $\langle 0, 0, 0, 0^m, i | U_{\mathcal{H}} | 0, 0, 0, 0^m, j \rangle = 2^{-m}
   (\mathcal{H}_{\mathrm{pair}})_{i,j}$ (`eq27_single_term_fails_on_two_pair_diagonal`).
-/

public section

open scoped Matrix Kronecker Matrix.Norms.L2Operator
open QuantumInformation Asymptotics

namespace Papers.arxiv_2402_11205

/-! ### 1. Section 4.2: The $O_{\mathcal{H}}$ Controlled-Rotation Circuit (`circuit.tex:365-419`) -/

/-- Controlled-rotation component $O_{\mathcal{H}}^{(\ell_0)}$ on `(r, (ℓ, j))` applying
`rotYBool θ` to `r` conditioned on `ℓ = ℓ₀` and identity on `j` (`circuit.tex:368-392`, Fig. 8). -/
noncomputable def ohTermGate (m n : ℕ) (ℓ₀ : Fin m → Bool) (θ : ℝ) :
    Matrix (Bool × ((Fin m → Bool) × (Fin n → Bool)))
      (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ :=
  (controlledGate (fun p : (Fin m → Bool) × (Fin n → Bool) ↦ p.1 = ℓ₀)
    (rotYBool θ)).reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)

lemma ohTermGate_def (m n : ℕ) (ℓ₀ : Fin m → Bool) (θ : ℝ) :
    ohTermGate m n ℓ₀ θ =
      (controlledGate (fun p : (Fin m → Bool) × (Fin n → Bool) ↦ p.1 = ℓ₀)
        (rotYBool θ)).reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by rfl

@[simp]
lemma ohTermGate_apply (m n : ℕ) (ℓ₀ : Fin m → Bool) (θ : ℝ)
    (r₁ r₂ : Bool) (ℓ₁ ℓ₂ : Fin m → Bool) (j₁ j₂ : Fin n → Bool) :
    ohTermGate m n ℓ₀ θ (r₁, (ℓ₁, j₁)) (r₂, (ℓ₂, j₂)) =
      if ℓ₁ = ℓ₂ ∧ j₁ = j₂ then
        if ℓ₁ = ℓ₀ then rotYBool θ r₁ r₂ else (1 : Matrix Bool Bool ℂ) r₁ r₂
      else 0 := by
  simp only [ohTermGate_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.swap_prod_mk, controlledGate_apply, Prod.mk.injEq]

/-- Every controlled-rotation gate `ohTermGate m n ℓ₀ θ` is unitary. -/
theorem ohTermGate_mem_unitaryGroup (m n : ℕ) (ℓ₀ : Fin m → Bool) (θ : ℝ) :
    ohTermGate m n ℓ₀ θ ∈
      Matrix.unitaryGroup (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ :=
  (reindex_mem_unitaryGroup_iff _ _).mpr
    (controlledGate_mem_unitaryGroup _ (rotYBool_mem_unitaryGroup θ))

private def blockDiagOH (m n : ℕ) (F : (Fin m → Bool) → Matrix Bool Bool ℂ) :
    Matrix (Bool × ((Fin m → Bool) × (Fin n → Bool)))
      (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ :=
  Matrix.of fun (r₁, (ℓ₁, j₁)) (r₂, (ℓ₂, j₂)) ↦
    if ℓ₁ = ℓ₂ ∧ j₁ = j₂ then F ℓ₁ r₁ r₂ else 0

private lemma blockDiagOH_one (m n : ℕ) : blockDiagOH m n (fun _ ↦ 1) = 1 := by
  ext ⟨r₁, ⟨ℓ₁, j₁⟩⟩ ⟨r₂, ⟨ℓ₂, j₂⟩⟩
  by_cases hℓ : ℓ₁ = ℓ₂ <;> by_cases hj : j₁ = j₂ <;> by_cases hr : r₁ = r₂ <;>
    simp [blockDiagOH, hℓ, hj, hr, Matrix.one_apply, Prod.ext_iff]

private lemma blockDiagOH_mul (m n : ℕ) (F G : (Fin m → Bool) → Matrix Bool Bool ℂ) :
    blockDiagOH m n F * blockDiagOH m n G = blockDiagOH m n (fun ℓ ↦ F ℓ * G ℓ) := by
  ext ⟨r₁, ⟨ℓ₁, j₁⟩⟩ ⟨r₂, ⟨ℓ₂, j₂⟩⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  simp only [blockDiagOH, Matrix.of_apply]
  have hinner : ∀ (r : Bool) (ℓ : Fin m → Bool),
      (∑ j : Fin n → Bool, (if ℓ₁ = ℓ ∧ j₁ = j then F ℓ₁ r₁ r else 0) *
        if ℓ = ℓ₂ ∧ j = j₂ then G ℓ r r₂ else 0) =
        if ℓ = ℓ₁ ∧ ℓ₁ = ℓ₂ ∧ j₁ = j₂ then F ℓ₁ r₁ r * G ℓ₁ r r₂ else 0 := fun r ℓ ↦ by
    rw [Finset.sum_eq_single j₁ (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
    by_cases h1 : ℓ = ℓ₁
    · subst h1; by_cases h2 : ℓ = ℓ₂ <;> by_cases hj : j₁ = j₂ <;> simp [h2, hj]
    · simp [h1, Ne.symm h1]
  have hmid : ∀ r : Bool,
      (∑ ℓ : Fin m → Bool, if ℓ = ℓ₁ ∧ ℓ₁ = ℓ₂ ∧ j₁ = j₂ then F ℓ₁ r₁ r * G ℓ₁ r r₂ else 0) =
        if ℓ₁ = ℓ₂ ∧ j₁ = j₂ then F ℓ₁ r₁ r * G ℓ₁ r r₂ else 0 := fun r ↦ by
    rw [Finset.sum_eq_single ℓ₁ (fun ℓ _ hℓ ↦ by simp [hℓ]) (by simp)]; simp
  simp_rw [hinner, hmid]
  by_cases h : ℓ₁ = ℓ₂ ∧ j₁ = j₂ <;> simp [h, Matrix.mul_apply]

private lemma blockDiagOH_mulVec_single (m n : ℕ) (F : (Fin m → Bool) → Matrix Bool Bool ℂ)
    (r : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    blockDiagOH m n F *ᵥ Pi.single (r, (ℓ, j)) 1 =
      F ℓ false r • Pi.single (false, (ℓ, j)) 1 + F ℓ true r • Pi.single (true, (ℓ, j)) 1 := by
  ext ⟨r', ⟨ℓ', j'⟩⟩; rw [Matrix.mulVec_single_one, Matrix.col_apply]
  simp only [blockDiagOH, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul]
  cases r' <;> by_cases hℓ : ℓ' = ℓ <;> by_cases hj : j' = j <;> simp [hℓ, hj, Prod.ext_iff]

private lemma ohTermGate_eq_blockDiagOH (m n : ℕ) (ℓ₀ : Fin m → Bool) (θ : ℝ) :
    ohTermGate m n ℓ₀ θ = blockDiagOH m n (fun ℓ ↦ if ℓ = ℓ₀ then rotYBool θ else 1) := by
  ext ⟨r₁, ⟨ℓ₁, j₁⟩⟩ ⟨r₂, ⟨ℓ₂, j₂⟩⟩; by_cases h : ℓ₁ = ℓ₀ <;> simp [blockDiagOH, h]

/-- Computational-basis action of `ohTermGate m n ℓ₀ θ` on `|r⟩|ℓ⟩|j⟩`. -/
theorem ohTermGate_mulVec_single (m n : ℕ) (ℓ₀ : Fin m → Bool) (θ : ℝ)
    (r : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    ohTermGate m n ℓ₀ θ *ᵥ Pi.single (r, (ℓ, j)) 1 =
      if ℓ = ℓ₀ then
        rotYBool θ false r • Pi.single (false, (ℓ, j)) 1 +
          rotYBool θ true r • Pi.single (true, (ℓ, j)) 1
      else Pi.single (r, (ℓ, j)) 1 := by
  rw [ohTermGate_eq_blockDiagOH, blockDiagOH_mulVec_single]
  by_cases hℓ : ℓ = ℓ₀
  · simp [hℓ]
  · cases r <;> simp [hℓ]

/-- Controlled coefficient-encoding rotation (`circuit.tex:368-371`): for `val ∈ [-1, 1]`,
`ohTermGate m n ℓ₀ (2 * Real.arccos val)` maps `|0⟩|ℓ₀⟩|j⟩` to
`(val |0⟩ + √(1 - val^2) |1⟩)|ℓ₀⟩|j⟩`. -/
theorem ohTermGate_two_arccos_mulVec_zero (m n : ℕ) (ℓ₀ : Fin m → Bool) {val : ℝ}
    (h₁ : -1 ≤ val) (h₂ : val ≤ 1) (j : Fin n → Bool) :
    ohTermGate m n ℓ₀ (2 * Real.arccos val) *ᵥ Pi.single (false, (ℓ₀, j)) 1 =
      (val : ℂ) • Pi.single (false, (ℓ₀, j)) 1 +
        (Real.sqrt (1 - val ^ 2) : ℂ) • Pi.single (true, (ℓ₀, j)) 1 := by
  rw [ohTermGate_mulVec_single]
  simp only [↓reduceIte, rotYBool_false_false, rotYBool_true_false,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cos_arccos h₁ h₂, Real.sin_arccos]

/-- Factor-of-$2$ rotation convention comparison (`circuit.tex:374`): at `val = 0`,
`rotYBool (Real.arccos 0)` has `(false, false)` entry `cos(π/4) = (√2)⁻¹ ≠ 0`, whereas
`rotYBool (2 * Real.arccos 0)` prepares `0 · |0⟩ + 1 · |1⟩`. -/
theorem rotYBool_arccos_zero_ne_givens :
    rotYBool (Real.arccos 0) false false = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧
      rotYBool (Real.arccos 0) false false ≠ 0 ∧
      rotYBool (2 * Real.arccos 0) false false = 0 := by
  have h0 : rotYBool (Real.arccos 0) false false = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [rotYBool_false_false, Real.arccos_zero, div_div, show (2 : ℝ) * 2 = 4 by norm_num,
      Real.cos_pi_div_four]
    have hsq : (Real.sqrt 2 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
      apply mul_right_cancel₀ (by positivity : Real.sqrt 2 ≠ 0)
      rw [div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num), inv_mul_cancel₀ (by positivity)]
      norm_num
    rw [hsq, Complex.ofReal_inv]
  refine ⟨h0, ?_, ?_⟩
  · rw [h0]; exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  · rw [rotYBool_false_false, mul_div_cancel_left₀ _ (by norm_num), Real.arccos_zero,
      Real.cos_pi_div_two, Complex.ofReal_zero]

/-- Concrete three-qubit selection verification for `ℓ₁₀₁ = ![true, false, true]` (`bitsToNat = 5`,
`circuit.tex:375-392`, Fig. 8): activates iff `ℓ 0 = true ∧ ℓ 1 = false ∧ ℓ 2 = true`. -/
theorem ohTermGate_fig8_101 (n : ℕ) {val : ℝ} (h₁ : -1 ≤ val) (h₂ : val ≤ 1)
    (ℓ : Fin 3 → Bool) (j : Fin n → Bool) :
    bitsToNat (![true, false, true] : Fin 3 → Bool) = 5 ∧
      ohTermGate 3 n ![true, false, true] (2 * Real.arccos val) *ᵥ Pi.single (false, (ℓ, j)) 1 =
        if ℓ 0 = true ∧ ℓ 1 = false ∧ ℓ 2 = true then
          (val : ℂ) • Pi.single (false, (ℓ, j)) 1 +
            (Real.sqrt (1 - val ^ 2) : ℂ) • Pi.single (true, (ℓ, j)) 1
        else Pi.single (false, (ℓ, j)) 1 := by
  have hbits : bitsToNat (![true, false, true] : Fin 3 → Bool) = 5 := by
    rw [bitsToNat_def, Fin.sum_univ_three]; decide
  have heq_iff : (ℓ = ![true, false, true]) ↔ (ℓ 0 = true ∧ ℓ 1 = false ∧ ℓ 2 = true) :=
    ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩,
     fun ⟨h0, h1', h2'⟩ ↦ by ext i; fin_cases i <;> simp_all⟩
  refine ⟨hbits, ?_⟩
  by_cases hcond : ℓ 0 = true ∧ ℓ 1 = false ∧ ℓ 2 = true
  · rcases heq_iff.mpr hcond with rfl
    simpa using ohTermGate_two_arccos_mulVec_zero 3 n ![true, false, true] h₁ h₂ j
  · rw [ohTermGate_mulVec_single]; simp [hcond, mt heq_iff.mp hcond]

/-- Pairwise commutativity of `ohTermGate` across distinct selection indices `ℓ₁ ≠ ℓ₂`
(`circuit.tex:399`). -/
theorem ohTermGate_comm (m n : ℕ) {ℓ₁ ℓ₂ : Fin m → Bool} (hℓ : ℓ₁ ≠ ℓ₂) (θ₁ θ₂ : ℝ) :
    ohTermGate m n ℓ₁ θ₁ * ohTermGate m n ℓ₂ θ₂ =
      ohTermGate m n ℓ₂ θ₂ * ohTermGate m n ℓ₁ θ₁ := by
  rw [ohTermGate_eq_blockDiagOH, ohTermGate_eq_blockDiagOH, blockDiagOH_mul, blockDiagOH_mul]
  congr 1; ext ℓ a b
  by_cases h1 : ℓ = ℓ₁
  · subst h1; simp [hℓ]
  · by_cases h2 : ℓ = ℓ₂
    · subst h2; simp [hℓ.symm]
    · simp [h1, h2]

private noncomputable def lookupRot {m : ℕ} :
    List ((Fin m → Bool) × ℝ) → (Fin m → Bool) → Matrix Bool Bool ℂ
  | [], _ => 1
  | (ℓ₀, θ₀) :: tl, ℓ => if ℓ = ℓ₀ then rotYBool θ₀ else lookupRot tl ℓ

private lemma lookupRot_eq_one_of_notMem {m : ℕ} {ℓ : Fin m → Bool} :
    ∀ {items : List ((Fin m → Bool) × ℝ)}, ℓ ∉ items.map Prod.fst → lookupRot items ℓ = 1
  | [], _ => rfl
  | (ℓ₀, θ₀) :: tl, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp [lookupRot, hnot.1, lookupRot_eq_one_of_notMem hnot.2]

private lemma lookupRot_eq_of_mem {m : ℕ} {ℓ : Fin m → Bool} {θ : ℝ} :
    ∀ {items : List ((Fin m → Bool) × ℝ)},
      (items.map Prod.fst).Nodup → (ℓ, θ) ∈ items → lookupRot items ℓ = rotYBool θ
  | [], _, hmem => nomatch hmem
  | (ℓ₀, θ₀) :: tl, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with heq | htl
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp [lookupRot]
    · have hne : ℓ ≠ ℓ₀ := fun h ↦ hnd.1 (h ▸ List.mem_map.mpr ⟨(ℓ, θ), htl, rfl⟩)
      simp [lookupRot, hne, lookupRot_eq_of_mem hnd.2 htl]

private lemma ohTermGate_list_prod_eq_blockDiagOH (m n : ℕ) :
    ∀ {items : List ((Fin m → Bool) × ℝ)}, (items.map Prod.fst).Nodup →
      (items.map fun p ↦ ohTermGate m n p.1 p.2).prod = blockDiagOH m n (lookupRot items)
  | [], _ => by simp [lookupRot, blockDiagOH_one]
  | (ℓ₀, θ₀) :: rest, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, ohTermGate_list_prod_eq_blockDiagOH m n hnd.2,
      ohTermGate_eq_blockDiagOH, blockDiagOH_mul]
    congr 1; ext ℓ a b
    by_cases h0 : ℓ = ℓ₀
    · subst h0; simp [lookupRot, lookupRot_eq_one_of_notMem hnd.1]
    · simp [lookupRot, h0]

/-- Order-independence of products of `ohTermGate` over any permutation of duplicate-free selection
labels (`circuit.tex:399`). -/
theorem ohTermGate_list_prod_perm (m n : ℕ) {items₁ items₂ : List ((Fin m → Bool) × ℝ)}
    (hnd : (items₁.map Prod.fst).Nodup) (hperm : items₁.Perm items₂) :
    (items₁.map fun p ↦ ohTermGate m n p.1 p.2).prod =
      (items₂.map fun p ↦ ohTermGate m n p.1 p.2).prod := by
  have hnd₂ : (items₂.map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.mp hnd
  rw [ohTermGate_list_prod_eq_blockDiagOH m n hnd, ohTermGate_list_prod_eq_blockDiagOH m n hnd₂]
  congr 1; ext ℓ a b
  by_cases hm : ℓ ∈ items₁.map Prod.fst
  · obtain ⟨⟨ℓ', θ⟩, hmem₁, rfl⟩ := List.mem_map.mp hm
    rw [lookupRot_eq_of_mem hnd hmem₁, lookupRot_eq_of_mem hnd₂ (hperm.mem_iff.mp hmem₁)]
  · have hm₂ : ℓ ∉ items₂.map Prod.fst := fun h ↦ hm ((hperm.map Prod.fst).mem_iff.mpr h)
    rw [lookupRot_eq_one_of_notMem hm, lookupRot_eq_one_of_notMem hm₂]

/-- Sequential controlled-rotation circuit $O_{\mathcal{H}} = O_{\mathcal{H}}^{(L-1)} \cdots
O_{\mathcal{H}}^{(0)}$ (`circuit.tex:395-418`, Figure 9). -/
noncomputable def ohCircuit {L : ℕ} (m n : ℕ) (v : Fin L → ℝ) :
    Matrix (Bool × ((Fin m → Bool) × (Fin n → Bool)))
      (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ :=
  (List.ofFn fun k : Fin L ↦
    ohTermGate m n (natToBits m k.1) (2 * Real.arccos (v k))).reverse.prod

lemma ohCircuit_def {L : ℕ} (m n : ℕ) (v : Fin L → ℝ) :
    ohCircuit m n v =
      (List.ofFn fun k : Fin L ↦
        ohTermGate m n (natToBits m k.1) (2 * Real.arccos (v k))).reverse.prod := by rfl

/-- `ohCircuit m n v` is unitary on `Bool × ((Fin m → Bool) × (Fin n → Bool))`. -/
theorem ohCircuit_mem_unitaryGroup {L : ℕ} (m n : ℕ) (v : Fin L → ℝ) :
    ohCircuit m n v ∈ Matrix.unitaryGroup (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ := by
  rw [ohCircuit_def]; refine Submonoid.list_prod_mem _ fun x hx ↦ ?_
  rw [List.mem_reverse, List.mem_ofFn] at hx; rcases hx with ⟨k, rfl⟩
  exact ohTermGate_mem_unitaryGroup m n _ _

private lemma natToBits_pairs_nodup {m L : ℕ} (hL : L ≤ 2 ^ m) (f : Fin L → ℝ) :
    ((List.ofFn fun k : Fin L ↦ (natToBits m k.1, f k)).map Prod.fst).Nodup := by
  rw [List.map_ofFn, List.nodup_ofFn]; intro k₁ k₂ heq; dsimp only [Function.comp_apply] at heq
  exact Fin.ext (by
    rw [← bitsToNat_natToBits (lt_of_lt_of_le k₁.2 hL),
      ← bitsToNat_natToBits (lt_of_lt_of_le k₂.2 hL), heq])

/-- Reversing instruction order in `ohCircuit` leaves the product unchanged (`L ≤ 2 ^ m`). -/
theorem ohCircuit_eq_forward_prod {L : ℕ} (m n : ℕ) (hL : L ≤ 2 ^ m) (v : Fin L → ℝ) :
    ohCircuit m n v =
      (List.ofFn fun k : Fin L ↦
        ohTermGate m n (natToBits m k.1) (2 * Real.arccos (v k))).prod := by
  let items := List.ofFn fun k : Fin L ↦ (natToBits m k.1, 2 * Real.arccos (v k))
  have hnd : (items.reverse.map Prod.fst).Nodup := by
    rw [List.map_reverse, List.nodup_reverse]; exact natToBits_pairs_nodup hL _
  have hmap_rev : (List.ofFn fun k : Fin L ↦
      ohTermGate m n (natToBits m k.1) (2 * Real.arccos (v k))).reverse =
      items.reverse.map fun p ↦ ohTermGate m n p.1 p.2 := by
    dsimp only [items]; rw [List.map_reverse, List.map_ofFn]; rfl
  have hmap_fwd : (List.ofFn fun k : Fin L ↦
      ohTermGate m n (natToBits m k.1) (2 * Real.arccos (v k))) =
      items.map fun p ↦ ohTermGate m n p.1 p.2 := by
    dsimp only [items]; rw [List.map_ofFn]; rfl
  rw [ohCircuit_def, hmap_rev, hmap_fwd]
  exact ohTermGate_list_prod_perm m n hnd (List.reverse_perm items)

/-- Action of `ohCircuit m n v` on `|0⟩|ℓ⟩|j⟩` for `L ≤ 2 ^ m` and `v k ∈ [-1, 1]`. -/
theorem ohCircuit_mulVec_zero {L : ℕ} (m n : ℕ) (hL : L ≤ 2 ^ m) (v : Fin L → ℝ)
    (hv : ∀ k : Fin L, -1 ≤ v k ∧ v k ≤ 1) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    ohCircuit m n v *ᵥ Pi.single (false, (ℓ, j)) 1 =
      if h : bitsToNat ℓ < L then
        (v ⟨bitsToNat ℓ, h⟩ : ℂ) • Pi.single (false, (ℓ, j)) 1 +
          (Real.sqrt (1 - v ⟨bitsToNat ℓ, h⟩ ^ 2) : ℂ) • Pi.single (true, (ℓ, j)) 1
      else Pi.single (false, (ℓ, j)) 1 := by
  let items := List.ofFn fun k : Fin L ↦ (natToBits m k.1, 2 * Real.arccos (v k))
  have hnd : (items.map Prod.fst).Nodup := natToBits_pairs_nodup hL _
  have hmap : (List.ofFn fun k : Fin L ↦
      ohTermGate m n (natToBits m k.1) (2 * Real.arccos (v k))) =
      items.map fun p ↦ ohTermGate m n p.1 p.2 := by
    dsimp only [items]; rw [List.map_ofFn]; rfl
  rw [ohCircuit_eq_forward_prod m n hL v, hmap,
    ohTermGate_list_prod_eq_blockDiagOH m n hnd, blockDiagOH_mulVec_single]
  by_cases h : bitsToNat ℓ < L
  · simp only [h, ↓reduceDIte]
    let k₀ : Fin L := ⟨bitsToNat ℓ, h⟩
    have hmem : (ℓ, 2 * Real.arccos (v k₀)) ∈ items :=
      List.mem_ofFn.mpr ⟨k₀, by simp [k₀, natToBits_bitsToNat]⟩
    rw [lookupRot_eq_of_mem hnd hmem, rotYBool_false_false, rotYBool_true_false,
      mul_div_cancel_left₀ _ (by norm_num), Real.cos_arccos (hv k₀).1 (hv k₀).2, Real.sin_arccos]
  · simp only [h, ↓reduceDIte]
    have hnot : ℓ ∉ items.map Prod.fst := by
      rw [List.mem_map]; rintro ⟨p, hp, rfl⟩; rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩
      exact h (by rw [bitsToNat_natToBits (lt_of_lt_of_le k.2 hL)]; exact k.2)
    rw [lookupRot_eq_one_of_notMem hnot]; simp

/-! ### 2. Section 4.3 & Section 5.2: Complete Circuit $U_{\mathcal{H}}$ and $2n$-Fermion Circuit -/

/-- Five-register workspace `(v, a, r, ℓ, j)` for the complete circuit $U_{\mathcal{H}}$
(`circuit.tex:543-560`, Fig. 10). -/
abbrev UHReg (m n : ℕ) : Type := Bool × Bool × Bool × (Fin m → Bool) × (Fin n → Bool)

/-- Scoped decidable equality on `UHReg m n` avoiding exponential `Prod` subsingleton synthesis. -/
scoped instance instDecidableEqUHReg (m n : ℕ) : DecidableEq (UHReg m n) :=
  @instDecidableEqProd Bool (OCReg m n) instDecidableEqBool inferInstance

/-- Register permutation `(r, (v, a, ℓ, j)) ↔ (v, a, r, ℓ, j)` embedding `OCReg m n` into
`UHReg m n` while leaving rotation qubit `r` untouched. -/
def uhOCEquiv (m n : ℕ) : Bool × OCReg m n ≃ UHReg m n where
  toFun := fun ⟨r, v, a, ℓ, j⟩ ↦ (v, a, r, ℓ, j)
  invFun := fun ⟨v, a, r, ℓ, j⟩ ↦ (r, (v, a, ℓ, j))
  left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl

@[simp]
lemma uhOCEquiv_apply (m n : ℕ) (r v a : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    uhOCEquiv m n (r, (v, a, ℓ, j)) = (v, a, r, ℓ, j) := by rfl

@[simp]
lemma uhOCEquiv_symm_apply (m n : ℕ) (v a r : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    (uhOCEquiv m n).symm (v, a, r, ℓ, j) = (r, (v, a, ℓ, j)) := by rfl

/-- Selection-register diffusion gate $I_2^{\otimes 3} \otimes D_s \otimes I_{2^n}$ on `UHReg m n`
(`circuit.tex:550`, Figure 10). -/
noncomputable def uhDiffusion (m n : ℕ) : Matrix (UHReg m n) (UHReg m n) ℂ :=
  (1 : Matrix Bool Bool ℂ) ⊗ₖ diffusionSel m n

lemma uhDiffusion_def (m n : ℕ) :
    uhDiffusion m n = (1 : Matrix Bool Bool ℂ) ⊗ₖ diffusionSel m n := by rfl

/-- Lift of `ohCircuit m n v` to `UHReg m n` (`circuit.tex:549`, Figure 10). -/
noncomputable def uhOH {L : ℕ} (m n : ℕ) (v : Fin L → ℝ) : Matrix (UHReg m n) (UHReg m n) ℂ :=
  (1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 : Matrix Bool Bool ℂ) ⊗ₖ ohCircuit m n v)

lemma uhOH_def {L : ℕ} (m n : ℕ) (v : Fin L → ℝ) :
    uhOH m n v = (1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 : Matrix Bool Bool ℂ) ⊗ₖ ohCircuit m n v) := by
  rfl

/-- Lift of `ocGateCircuit m n terms` to `UHReg m n` (`circuit.tex:548`, Figure 10). -/
def uhOC {L : ℕ} (m n : ℕ) (terms : Fin L → Fin n × Fin n) : Matrix (UHReg m n) (UHReg m n) ℂ :=
  ((1 : Matrix Bool Bool ℂ) ⊗ₖ ocGateCircuit m n terms).reindex (uhOCEquiv m n) (uhOCEquiv m n)

lemma uhOC_def {L : ℕ} (m n : ℕ) (terms : Fin L → Fin n × Fin n) :
    uhOC m n terms =
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ ocGateCircuit m n terms).reindex
        (uhOCEquiv m n) (uhOCEquiv m n) := by rfl

/-- Complete pairing-Hamiltonian block-encoding circuit
$U_{\mathcal{H}} = D_{\mathrm{sel}} O_C O_{\mathcal{H}} D_{\mathrm{sel}}$ (`circuit.tex:543-586`,
Figure 10). -/
noncomputable def uhCompleteCircuit {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) : Matrix (UHReg m n) (UHReg m n) ℂ :=
  uhDiffusion m n * uhOC m n terms * uhOH m n v * uhDiffusion m n

lemma uhCompleteCircuit_def {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) :
    uhCompleteCircuit m n terms v =
      uhDiffusion m n * uhOC m n terms * uhOH m n v * uhDiffusion m n := by rfl

/-- Ancilla register equivalence flattening `UHReg m n` onto
`(Fin (m + 3) → Bool) × (Fin n → Bool)`. -/
def uhAncillaEquiv (m n : ℕ) : UHReg m n ≃ (Fin (m + 3) → Bool) × (Fin n → Bool) :=
  (Equiv.prodCongr (Equiv.refl Bool)
    (Equiv.prodCongr (Equiv.refl Bool) (sparseAncillaEquiv m n))).trans
    ((Equiv.prodCongr (Equiv.refl Bool) (sparseAncillaEquiv (m + 1) n)).trans
      (sparseAncillaEquiv (m + 2) n))

@[simp]
lemma uhAncillaEquiv_apply (m n : ℕ) (v a r : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    uhAncillaEquiv m n (v, a, r, ℓ, j) = (Fin.cons v (Fin.cons a (Fin.cons r ℓ)), j) := by
  simp [uhAncillaEquiv]

@[simp]
lemma uhAncillaEquiv_symm_zero (m n : ℕ) (j : Fin n → Bool) :
    (uhAncillaEquiv m n).symm (fun _ : Fin (m + 3) ↦ false, j) =
      (false, false, false, fun _ : Fin m ↦ false, j) := by simp [uhAncillaEquiv]

private lemma kronecker_mem_unitary {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {U : Matrix α α ℂ} {V : Matrix β β ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) (hV : V ∈ Matrix.unitaryGroup β ℂ) :
    U ⊗ₖ V ∈ Matrix.unitaryGroup (α × β) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU hV ⊢
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV,
    Matrix.one_kronecker_one]

/-- `uhDiffusion m n` is Hermitian. -/
theorem uhDiffusion_isHermitian (m n : ℕ) : (uhDiffusion m n).IsHermitian := by
  rw [Matrix.IsHermitian, uhDiffusion_def, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, (diffusionSel_isHermitian m n).eq]

/-- `uhDiffusion m n` is unitary on `UHReg m n`. -/
theorem uhDiffusion_mem_unitaryGroup (m n : ℕ) :
    uhDiffusion m n ∈ Matrix.unitaryGroup (UHReg m n) ℂ :=
  kronecker_mem_unitary (OneMemClass.one_mem _) (diffusionSel_mem_unitaryGroup m n)

/-- `uhOH m n v` is unitary on `UHReg m n`. -/
theorem uhOH_mem_unitaryGroup {L : ℕ} (m n : ℕ) (v : Fin L → ℝ) :
    uhOH m n v ∈ Matrix.unitaryGroup (UHReg m n) ℂ :=
  kronecker_mem_unitary (OneMemClass.one_mem _)
    (kronecker_mem_unitary (OneMemClass.one_mem _) (ohCircuit_mem_unitaryGroup m n v))

/-- `uhOC m n terms` is unitary on `UHReg m n`. -/
theorem uhOC_mem_unitaryGroup {L : ℕ} (m n : ℕ) (terms : Fin L → Fin n × Fin n) :
    uhOC m n terms ∈ Matrix.unitaryGroup (UHReg m n) ℂ :=
  (reindex_mem_unitaryGroup_iff _ _).mpr
    (kronecker_mem_unitary (OneMemClass.one_mem _) (ocGateCircuit_mem_unitaryGroup m n terms))

/-- `uhCompleteCircuit m n terms v` is unitary on `UHReg m n`. -/
theorem uhCompleteCircuit_mem_unitaryGroup {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) :
    uhCompleteCircuit m n terms v ∈ Matrix.unitaryGroup (UHReg m n) ℂ :=
  mul_mem (mul_mem (mul_mem (uhDiffusion_mem_unitaryGroup m n) (uhOC_mem_unitaryGroup m n terms))
    (uhOH_mem_unitaryGroup m n v)) (uhDiffusion_mem_unitaryGroup m n)

/-- Initial selection-diffusion action on `|v⟩|a⟩|r⟩|0^m⟩|j⟩` (`circuit.tex:565`). -/
theorem uhDiffusion_mulVec_zero (m n : ℕ) (v a r : Bool) (j : Fin n → Bool) :
    uhDiffusion m n *ᵥ Pi.single (v, a, r, fun _ : Fin m ↦ false, j) 1 =
      ((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ • ∑ ℓ : Fin m → Bool, Pi.single (v, a, r, ℓ, j) 1 := by
  ext ⟨v', a', r', ℓ', j'⟩
  have hds := congrFun (diffusionSel_mulVec_zero m n a r j) (a', r', ℓ', j')
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at hds ⊢
  rw [uhDiffusion_def, Matrix.kronecker_apply, hds]
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ℓ' (fun x _ hx ↦ by simp [Prod.ext_iff, hx.symm]) (by simp),
    Finset.sum_eq_single ℓ' (fun x _ hx ↦ by simp [Prod.ext_iff, hx.symm]) (by simp)]
  by_cases hv : v' = v <;> by_cases ha : a' = a <;> by_cases hr : r' = r <;>
    by_cases hj : j' = j <;> simp [hv, ha, hr, hj, Matrix.one_apply, Prod.ext_iff]

private lemma uhOH_mulVec_zero_single {L : ℕ} (m n : ℕ) (hL : L ≤ 2 ^ m) (v : Fin L → ℝ)
    (hv : ∀ k : Fin L, -1 ≤ v k ∧ v k ≤ 1)
    (vBit aBit : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    uhOH m n v *ᵥ Pi.single (vBit, aBit, false, ℓ, j) 1 =
      if h : bitsToNat ℓ < L then
        (v ⟨bitsToNat ℓ, h⟩ : ℂ) • Pi.single (vBit, aBit, false, ℓ, j) 1 +
          (Real.sqrt (1 - v ⟨bitsToNat ℓ, h⟩ ^ 2) : ℂ) • Pi.single (vBit, aBit, true, ℓ, j) 1
      else Pi.single (vBit, aBit, false, ℓ, j) 1 := by
  ext ⟨sv, sa, sr, sℓ, sj⟩
  have hoh := congrFun (ohCircuit_mulVec_zero m n hL v hv ℓ j) (sr, (sℓ, sj))
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at hoh ⊢
  rw [uhOH_def, Matrix.kronecker_apply, Matrix.kronecker_apply, hoh]
  by_cases h : bitsToNat ℓ < L
  · simp only [h, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hsv : sv = vBit <;> by_cases hsa : sa = aBit <;> cases sr <;>
      by_cases hsℓ : sℓ = ℓ <;> by_cases hsj : sj = j <;>
      simp [hsv, hsa, hsℓ, hsj, Matrix.one_apply, Prod.ext_iff]
  · simp only [h, ↓reduceDIte, Pi.single_apply]
    by_cases hsv : sv = vBit <;> by_cases hsa : sa = aBit <;> cases sr <;>
      by_cases hsℓ : sℓ = ℓ <;> by_cases hsj : sj = j <;>
      simp [hsv, hsa, hsℓ, hsj, Matrix.one_apply, Prod.ext_iff]

private lemma liftSkipR_mulVec_single {m N : ℕ} (M : Matrix (OCReg m N) (OCReg m N) ℂ)
    (v a r : Bool) (ℓ : Fin m → Bool) (j : Fin N → Bool)
    {v' a' : Bool} {ℓ' : Fin m → Bool} {j' : Fin N → Bool}
    (hM : M *ᵥ Pi.single (v, a, ℓ, j) 1 = Pi.single (v', a', ℓ', j') 1) :
    (((1 : Matrix Bool Bool ℂ) ⊗ₖ M).reindex (uhOCEquiv m N) (uhOCEquiv m N)) *ᵥ
      Pi.single (v, a, r, ℓ, j) 1 = Pi.single (v', a', r, ℓ', j') 1 := by
  ext ⟨sv, sa, sr, sℓ, sj⟩
  have hs := congrFun hM (sv, sa, sℓ, sj)
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at hs ⊢
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, uhOCEquiv_symm_apply, uhOCEquiv_symm_apply,
    Matrix.kronecker_apply, hs]
  by_cases hr : sr = r <;> simp [hr, Matrix.one_apply, Pi.single_apply, Prod.ext_iff]

/-- Post-$O_{\mathcal{H}}$ state evolution (`circuit.tex:566`, Step 2 of `\label{equ:circa}`). -/
theorem uhOH_uhDiffusion_mulVec_zero {L : ℕ} (m n : ℕ) (hL : L ≤ 2 ^ m) (v : Fin L → ℝ)
    (hv : ∀ k : Fin L, -1 ≤ v k ∧ v k ≤ 1) (j : Fin n → Bool) :
    uhOH m n v *ᵥ (uhDiffusion m n *ᵥ Pi.single (false, false, false, fun _ ↦ false, j) 1) =
      ((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ • ∑ ℓ : Fin m → Bool,
        if h : bitsToNat ℓ < L then
          (v ⟨bitsToNat ℓ, h⟩ : ℂ) • Pi.single (false, false, false, ℓ, j) 1 +
            (Real.sqrt (1 - v ⟨bitsToNat ℓ, h⟩ ^ 2) : ℂ) • Pi.single (false, false, true, ℓ, j) 1
        else Pi.single (false, false, false, ℓ, j) 1 := by
  rw [uhDiffusion_mulVec_zero m n false false false j, Matrix.mulVec_smul, Matrix.mulVec_sum]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ _ ↦
    uhOH_mulVec_zero_single m n hL v hv false false ℓ j)

private theorem generalUH_state_entry_and_blockEncoding {L m N : ℕ} (hL : L ≤ 2 ^ m)
    (O_C : Matrix (OCReg m N) (OCReg m N) ℂ) (hOC_unit : O_C ∈ Matrix.unitaryGroup (OCReg m N) ℂ)
    (valid : Fin L → (Fin N → Bool) → Prop) [∀ k J, Decidable (valid k J)]
    (act : Fin L → (Fin N → Bool) → (Fin N → Bool))
    (hOC_zero : ∀ (ℓ : Fin m → Bool) (J : Fin N → Bool),
      O_C *ᵥ Pi.single (false, false, ℓ, J) 1 =
        if h : bitsToNat ℓ < L then
          if valid ⟨bitsToNat ℓ, h⟩ J then Pi.single (false, false, ℓ, act ⟨bitsToNat ℓ, h⟩ J) 1
          else Pi.single (true, false, ℓ, J) 1
        else Pi.single (true, false, ℓ, J) 1)
    (v : Fin L → ℝ) (hv : ∀ k : Fin L, -1 ≤ v k ∧ v k ≤ 1) :
    let liftOC := ((1 : Matrix Bool Bool ℂ) ⊗ₖ O_C).reindex (uhOCEquiv m N) (uhOCEquiv m N)
    let U := uhDiffusion m N * liftOC * uhOH m N v * uhDiffusion m N
    let H : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      Matrix.of fun I J ↦ ∑ k : Fin L, (v k : ℂ) * (if valid k J ∧ I = act k J then 1 else 0)
    (∀ J : Fin N → Bool,
      liftOC *ᵥ (uhOH m N v *ᵥ
          (uhDiffusion m N *ᵥ Pi.single (false, false, false, fun _ ↦ false, J) 1)) =
        ((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ • ∑ ℓ : Fin m → Bool,
          if h : bitsToNat ℓ < L then
            let k : Fin L := ⟨bitsToNat ℓ, h⟩
            let vOut : Bool := !decide (valid k J)
            let jOut : Fin N → Bool := if valid k J then act k J else J
            (v k : ℂ) • Pi.single (vOut, false, false, ℓ, jOut) 1 +
              (Real.sqrt (1 - v k ^ 2) : ℂ) • Pi.single (vOut, false, true, ℓ, jOut) 1
          else Pi.single (true, false, false, ℓ, J) 1) ∧
    (∀ I J : Fin N → Bool,
      U (false, false, false, fun _ ↦ false, I) (false, false, false, fun _ ↦ false, J) =
        (2 ^ m : ℂ)⁻¹ * H I J) ∧
    IsExactQubitBlockEncoding (m + 3) N (2 ^ m)
      (U.reindex (uhAncillaEquiv m N) (uhAncillaEquiv m N)) H := by
  intro liftOC U H
  have hoc_unified : ∀ (ℓ : Fin m → Bool) (J : Fin N → Bool) (r : Bool),
      liftOC *ᵥ Pi.single (false, false, r, ℓ, J) 1 =
        if h : bitsToNat ℓ < L then
          Pi.single (!decide (valid ⟨bitsToNat ℓ, h⟩ J), false, r, ℓ,
            if valid ⟨bitsToNat ℓ, h⟩ J then act ⟨bitsToNat ℓ, h⟩ J else J) 1
        else Pi.single (true, false, r, ℓ, J) 1 := fun ℓ J r ↦ by
    have hbase : O_C *ᵥ Pi.single (false, false, ℓ, J) 1 =
        Pi.single (if h : bitsToNat ℓ < L then !decide (valid ⟨bitsToNat ℓ, h⟩ J) else true,
          false, ℓ,
          if h : bitsToNat ℓ < L then
            if valid ⟨bitsToNat ℓ, h⟩ J then act ⟨bitsToNat ℓ, h⟩ J else J else J) 1 := by
      rw [hOC_zero ℓ J]
      by_cases h : bitsToNat ℓ < L
      · simp only [h, ↓reduceDIte]; by_cases hv' : valid ⟨bitsToNat ℓ, h⟩ J <;> simp [hv']
      · simp [h]
    rw [liftSkipR_mulVec_single O_C false false r ℓ J hbase]
    by_cases h : bitsToNat ℓ < L <;> simp [h]
  have hstate : ∀ J : Fin N → Bool,
      liftOC *ᵥ (uhOH m N v *ᵥ
          (uhDiffusion m N *ᵥ Pi.single (false, false, false, fun _ ↦ false, J) 1)) =
        ((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ • ∑ ℓ : Fin m → Bool,
          if h : bitsToNat ℓ < L then
            let k : Fin L := ⟨bitsToNat ℓ, h⟩
            let vOut : Bool := !decide (valid k J)
            let jOut : Fin N → Bool := if valid k J then act k J else J
            (v k : ℂ) • Pi.single (vOut, false, false, ℓ, jOut) 1 +
              (Real.sqrt (1 - v k ^ 2) : ℂ) • Pi.single (vOut, false, true, ℓ, jOut) 1
          else Pi.single (true, false, false, ℓ, J) 1 := fun J ↦ by
    rw [uhOH_uhDiffusion_mulVec_zero m N hL v hv J, Matrix.mulVec_smul, Matrix.mulVec_sum]
    congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    by_cases h : bitsToNat ℓ < L <;>
      simp only [h, ↓reduceDIte, Matrix.mulVec_add, Matrix.mulVec_smul, hoc_unified]
  have hentry : ∀ I J : Fin N → Bool,
      U (false, false, false, fun _ ↦ false, I) (false, false, false, fun _ ↦ false, J) =
        (2 ^ m : ℂ)⁻¹ * H I J := fun I J ↦ by
    have hsand : U (false, false, false, fun _ ↦ false, I)
        (false, false, false, fun _ ↦ false, J) =
        star (uhDiffusion m N *ᵥ Pi.single (false, false, false, fun _ ↦ false, I) 1) ⬝ᵥ
          (liftOC *ᵥ (uhOH m N v *ᵥ
            (uhDiffusion m N *ᵥ Pi.single (false, false, false, fun _ ↦ false, J) 1))) := by
      have hbra : star (uhDiffusion m N *ᵥ Pi.single (false, false, false, fun _ ↦ false, I) 1) =
          uhDiffusion m N (false, false, false, fun _ ↦ false, I) := by
        ext z; rw [Pi.star_apply, Matrix.mulVec_single_one, Matrix.col_apply,
          ← Matrix.conjTranspose_apply, (uhDiffusion_isHermitian m N).eq]
      dsimp only [U]
      rw [hbra, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.col_apply (uhDiffusion m N * _) (false, false, false, fun _ ↦ false, J),
        ← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]; rfl
    rw [hsand, hstate J, uhDiffusion_mulVec_zero m N false false false I, dotProduct_smul,
      star_smul, smul_dotProduct, dotProduct_sum]
    simp only [smul_eq_mul, Complex.star_def, star_inv₀, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ =
        (2 ^ m : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Nat.cast_pow,
        Nat.cast_ofNat, Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [← mul_assoc, hsq]; congr 1
    have hterm : ∀ ℓ : Fin m → Bool,
        star (∑ x : Fin m → Bool, Pi.single (false, false, false, x, I) (1 : ℂ)) ⬝ᵥ
          (if h : bitsToNat ℓ < L then
            (v ⟨bitsToNat ℓ, h⟩ : ℂ) •
                Pi.single (!decide (valid ⟨bitsToNat ℓ, h⟩ J), false, false, ℓ,
                  if valid ⟨bitsToNat ℓ, h⟩ J then act ⟨bitsToNat ℓ, h⟩ J else J) 1 +
              (Real.sqrt (1 - v ⟨bitsToNat ℓ, h⟩ ^ 2) : ℂ) •
                Pi.single (!decide (valid ⟨bitsToNat ℓ, h⟩ J), false, true, ℓ,
                  if valid ⟨bitsToNat ℓ, h⟩ J then act ⟨bitsToNat ℓ, h⟩ J else J) 1
          else Pi.single (true, false, false, ℓ, J) 1) =
        if h : bitsToNat ℓ < L then
          (v ⟨bitsToNat ℓ, h⟩ : ℂ) *
            (if valid ⟨bitsToNat ℓ, h⟩ J ∧ I = act ⟨bitsToNat ℓ, h⟩ J then 1 else 0)
        else 0 := fun ℓ ↦ by
      by_cases h : bitsToNat ℓ < L
      · simp only [h, ↓reduceDIte, dotProduct_add, dotProduct_smul, dotProduct_single_one,
          Pi.star_apply, Finset.sum_apply, Pi.single_apply, smul_eq_mul]
        have hr_true : ∀ (b : Bool) (J' : Fin N → Bool),
            star (∑ x : Fin m → Bool,
              if (b, false, true, ℓ, J') = (false, false, false, x, I) then (1 : ℂ) else 0) =
              0 := fun _ _ ↦ by simp
        rw [hr_true, mul_zero, add_zero]
        by_cases hval : valid ⟨bitsToNat ℓ, h⟩ J
        · simp only [hval, decide_true, Bool.not_true, ↓reduceIte, true_and]
          rw [Finset.sum_eq_single ℓ (fun x _ hx ↦ by simp [Prod.ext_iff, hx.symm]) (by simp)]
          by_cases hIJ : I = act ⟨bitsToNat ℓ, h⟩ J <;> simp [hIJ, eq_comm, Prod.ext_iff]
        · simp [hval]
      · simp [h, Finset.sum_apply]
    simp_rw [hterm]
    rw [← (bitsFinEquiv m).symm.sum_comp,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hL)))
        (fun x _ hnot ↦ by
          have hge : ¬bitsToNat ((bitsFinEquiv m).symm x) < L := by
            rw [bitsFinEquiv_symm_apply, bitsToNat_natToBits x.2]
            exact fun hlt ↦ hnot (Finset.mem_image.mpr ⟨⟨x.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [hge]),
      Finset.sum_image (fun k₁ _ k₂ _ heq ↦ Fin.castLE_injective hL heq)]
    dsimp only [H, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : bitsToNat ((bitsFinEquiv m).symm (Fin.castLE hL k)) = k.1 := by
      rw [bitsFinEquiv_symm_apply, Fin.val_castLE, bitsToNat_natToBits (lt_of_lt_of_le k.2 hL)]
    have h' : bitsToNat ((bitsFinEquiv m).symm (Fin.castLE hL k)) < L := hk.symm ▸ k.2
    simp only [h', ↓reduceDIte]
    have hfin : (⟨bitsToNat ((bitsFinEquiv m).symm (Fin.castLE hL k)), h'⟩ : Fin L) = k :=
      Fin.ext hk
    rw [hfin]
  have hU_unit : U.reindex (uhAncillaEquiv m N) (uhAncillaEquiv m N) ∈
      Matrix.unitaryGroup ((Fin (m + 3) → Bool) × (Fin N → Bool)) ℂ := by
    rw [reindex_mem_unitaryGroup_iff]
    have hlift_unit : liftOC ∈ Matrix.unitaryGroup (UHReg m N) ℂ :=
      (reindex_mem_unitaryGroup_iff _ _).mpr
        (kronecker_mem_unitary (OneMemClass.one_mem _) hOC_unit)
    exact mul_mem (mul_mem (mul_mem (uhDiffusion_mem_unitaryGroup m N) hlift_unit)
      (uhOH_mem_unitaryGroup m N v)) (uhDiffusion_mem_unitaryGroup m N)
  refine ⟨hstate, hentry, ?_⟩
  rw [isExactQubitBlockEncoding_iff, ← isExactBlockEncoding_iff]
  refine isExactBlockEncoding_of_entry_eq (pow_nonneg (by norm_num) m) hU_unit fun I J ↦ ?_
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, uhAncillaEquiv_symm_zero,
    uhAncillaEquiv_symm_zero, hentry I J]
  have hcast : (((2 : ℝ) ^ m : ℝ) : ℂ) = (2 : ℂ) ^ m := by
    rw [Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [hcast, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m two_ne_zero), one_mul]

/-- Post-$O_C$ state evolution (`circuit.tex:567-576`, Step 3 of `\label{equ:circa}`): on each
branch `bitsToNat ℓ < L`, the validation qubit stores `validationBit p q j`, the rotation qubit
holds `v_k |0⟩ + √(1 - v_k^2) |1⟩`, and the Fock register holds `j ∘ Equiv.swap p q` when
`pqCond p q j` holds and `j` otherwise. -/
theorem uhOC_uhOH_uhDiffusion_mulVec_zero {L : ℕ} (m n : ℕ) (hL : L ≤ 2 ^ m)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ)
    (hv : ∀ k : Fin L, -1 ≤ v k ∧ v k ≤ 1) (j : Fin n → Bool) :
    uhOC m n terms *ᵥ (uhOH m n v *ᵥ
        (uhDiffusion m n *ᵥ Pi.single (false, false, false, fun _ ↦ false, j) 1)) =
      ((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ • ∑ ℓ : Fin m → Bool,
        if h : bitsToNat ℓ < L then
          let p := (terms ⟨bitsToNat ℓ, h⟩).1
          let q := (terms ⟨bitsToNat ℓ, h⟩).2
          let vBit := validationBit p q j
          let jOut := if pqCond p q j then j ∘ Equiv.swap p q else j
          (v ⟨bitsToNat ℓ, h⟩ : ℂ) • Pi.single (vBit, false, false, ℓ, jOut) 1 +
            (Real.sqrt (1 - v ⟨bitsToNat ℓ, h⟩ ^ 2) : ℂ) •
              Pi.single (vBit, false, true, ℓ, jOut) 1
        else Pi.single (true, false, false, ℓ, j) 1 := by
  have hgen := (generalUH_state_entry_and_blockEncoding hL (ocGateCircuit m n terms)
    (ocGateCircuit_mem_unitaryGroup m n terms) (fun k j' ↦ pqCond (terms k).1 (terms k).2 j')
    (fun k j' ↦ j' ∘ Equiv.swap (terms k).1 (terms k).2)
    (ocGateCircuit_mulVec_zero m n hL terms) v hv).1 j
  simpa only [uhOC_def, validationBit_def] using hgen

/-- Post-selected `(0^{m+3})` matrix-element identity for `uhCompleteCircuit` (general multi-term
form of `circuit.tex:583-586`). -/
theorem uhCompleteCircuit_entry_zero {L : ℕ} (m n : ℕ) (hL : L ≤ 2 ^ m)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ)
    (hv : ∀ k : Fin L, -1 ≤ v k ∧ v k ≤ 1) (i j : Fin n → Bool) :
    uhCompleteCircuit m n terms v
        (false, false, false, fun _ : Fin m ↦ false, i)
        (false, false, false, fun _ : Fin m ↦ false, j) =
      (2 ^ m : ℂ)⁻¹ * quasiPairingHamiltonian terms v i j := by
  have hgen := (generalUH_state_entry_and_blockEncoding hL (ocGateCircuit m n terms)
    (ocGateCircuit_mem_unitaryGroup m n terms) (fun k j' ↦ pqCond (terms k).1 (terms k).2 j')
    (fun k j' ↦ j' ∘ Equiv.swap (terms k).1 (terms k).2)
    (ocGateCircuit_mulVec_zero m n hL terms) v hv).2.1 i j
  rw [quasiPairingHamiltonian_apply]; exact hgen

/-- Genuine-carrier counterexample to the un-summed single-term formula in `circuit.tex:584` on a
two-pair occupied state (`m = 1, n = 2, L = 2`, `terms = ![(0, 0), (1, 1)]`,
`v = ![1 / 2, 1 / 3]`, `j = ![true, true]`): both diagonal terms have `validationBit = false`, so
the `(j, j)` post-selected entry equals `5 / 12` rather than `(1/2) v_k` for either `k`, while
`2^1 * uhCompleteCircuit ...` matches `quasiPairingHamiltonian` (`5 / 6`) identically. -/
theorem eq27_single_term_fails_on_two_pair_diagonal :
    let terms : Fin 2 → Fin 2 × Fin 2 := ![(0, 0), (1, 1)]
    let v : Fin 2 → ℝ := ![1 / 2, 1 / 3]
    let j : Fin 2 → Bool := ![true, true]
    let entry := uhCompleteCircuit 1 2 terms v
      (false, false, false, fun _ : Fin 1 ↦ false, j)
      (false, false, false, fun _ : Fin 1 ↦ false, j)
    validationBit (terms 0).1 (terms 0).2 j = false ∧
      validationBit (terms 1).1 (terms 1).2 j = false ∧
      entry = (5 / 12 : ℂ) ∧ (∀ k : Fin 2, entry ≠ (1 / 2 : ℂ) * (v k : ℂ)) ∧
      (2 ^ 1 : ℂ) * entry = quasiPairingHamiltonian terms v j j ∧
      quasiPairingHamiltonian terms v j j = (5 / 6 : ℂ) := by
  intro terms v j entry
  have hv : ∀ k : Fin 2, -1 ≤ v k ∧ v k ≤ 1 := fun k ↦ by fin_cases k <;> simp [v] <;> norm_num
  have hv0 : validationBit (terms 0).1 (terms 0).2 j = false := by
    rw [validationBit_eq_false_iff]; simp [terms, j]
  have hv1 : validationBit (terms 1).1 (terms 1).2 j = false := by
    rw [validationBit_eq_false_iff]; simp [terms, j]
  have hH : quasiPairingHamiltonian terms v j j = (5 / 6 : ℂ) := by
    rw [quasiPairingHamiltonian_apply, Fin.sum_univ_two]; simp [terms, v, j]; norm_num
  have hentry : entry = (5 / 12 : ℂ) := by
    dsimp only [entry]
    rw [uhCompleteCircuit_entry_zero 1 2 (by norm_num) terms v hv j j, hH]; norm_num
  refine ⟨hv0, hv1, hentry, fun k ↦ ?_, by rw [hentry, hH]; norm_num, hH⟩
  rw [hentry]; fin_cases k <;> simp [v] <;> norm_num

/-- **Complete Block-Encoding Theorem (`circuit.tex` Section 4.3, Figure 10)**:
For `L ≤ 2 ^ m` and `v k ∈ [-1, 1]`, reindexing `uhCompleteCircuit m n terms v` by
`uhAncillaEquiv m n` gives an exact `(2 ^ m, m + 3)`-qubit block encoding of
`quasiPairingHamiltonian terms v` on `Fin n → Bool`. -/
theorem uhCompleteCircuit_isExactQubitBlockEncoding {L : ℕ} (m n : ℕ) (hL : L ≤ 2 ^ m)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) (hv : ∀ k : Fin L, -1 ≤ v k ∧ v k ≤ 1) :
    IsExactQubitBlockEncoding (m + 3) n (2 ^ m)
      ((uhCompleteCircuit m n terms v).reindex (uhAncillaEquiv m n) (uhAncillaEquiv m n))
      (quasiPairingHamiltonian terms v) := by
  have hgen := (generalUH_state_entry_and_blockEncoding hL (ocGateCircuit m n terms)
    (ocGateCircuit_mem_unitaryGroup m n terms) (fun k j' ↦ pqCond (terms k).1 (terms k).2 j')
    (fun k j' ↦ j' ∘ Equiv.swap (terms k).1 (terms k).2)
    (ocGateCircuit_mulVec_zero m n hL terms) v hv).2.2
  have hH : (Matrix.of fun i j : Fin n → Bool ↦
      ∑ k : Fin L, (v k : ℂ) *
        (if pqCond (terms k).1 (terms k).2 j ∧
          i = j ∘ Equiv.swap (terms k).1 (terms k).2 then 1 else 0)) =
      quasiPairingHamiltonian terms v := by ext i j; simp [quasiPairingHamiltonian_apply]
  simpa only [uhCompleteCircuit_def, uhOC_def, hH] using hgen

/-- Normalized scale-`1` block-encoding corollary of `uhCompleteCircuit_isExactQubitBlockEncoding`:
`uhCompleteCircuit` is an exact `(1, m + 3)`-qubit block encoding of
`2^{-m} • quasiPairingHamiltonian terms v`. -/
theorem uhCompleteCircuit_isExactQubitBlockEncoding_one {L : ℕ} (m n : ℕ) (hL : L ≤ 2 ^ m)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) (hv : ∀ k : Fin L, -1 ≤ v k ∧ v k ≤ 1) :
    IsExactQubitBlockEncoding (m + 3) n 1
      ((uhCompleteCircuit m n terms v).reindex (uhAncillaEquiv m n) (uhAncillaEquiv m n))
      ((((2 ^ m : ℝ)⁻¹ : ℝ) : ℂ) • quasiPairingHamiltonian terms v) := by
  have h := uhCompleteCircuit_isExactQubitBlockEncoding m n hL terms v hv
  rw [isExactQubitBlockEncoding_iff, ← isExactBlockEncoding_iff] at h ⊢
  exact h.inv_smul (pow_pos (by norm_num : (0 : ℝ) < 2) m)

/-! #### Direct $2n$-Spin-Orbital Fermion-Pair Circuit (`examples.tex` Section 5.2, Figure 14) -/

/-- Four-orbital pair-occupation validity condition on `Fin (2 * n) → Bool` (`examples.tex:252`). -/
@[expose]
def fermionPqCond {n : ℕ} (p q : Fin n) (J : Fin (2 * n) → Bool) : Prop :=
  (J (pairModeEven q) = true ∧ J (pairModeOdd q) = true) ∧
    (p = q ∨ (J (pairModeEven p) = false ∧ J (pairModeOdd p) = false))

lemma fermionPqCond_iff {n : ℕ} (p q : Fin n) (J : Fin (2 * n) → Bool) :
    fermionPqCond p q J ↔
      (J (pairModeEven q) = true ∧ J (pairModeOdd q) = true) ∧
        (p = q ∨ (J (pairModeEven p) = false ∧ J (pairModeOdd p) = false)) := by rfl

instance instDecidableFermionPqCond {n : ℕ} (p q : Fin n) (J : Fin (2 * n) → Bool) :
    Decidable (fermionPqCond p q J) := by unfold fermionPqCond; infer_instance

private lemma ocPermMatrix_mem_unitaryGroup {m N : ℕ} (σ : Equiv.Perm (OCReg m N)) :
    (Matrix.of fun x y : OCReg m N ↦ if x = σ y then (1 : ℂ) else 0) ∈
      Matrix.unitaryGroup (OCReg m N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm x)
    (fun z _ hz ↦ by
      have hxz : x ≠ σ z := fun h ↦ hz (σ.symm_apply_apply z ▸ congrArg σ.symm h.symm)
      simp [hxz]) (by simp)]
  by_cases hxy : x = y <;> simp [hxy, eq_comm]

private lemma ocPermMatrix_mulVec_single {m N : ℕ} (σ : Equiv.Perm (OCReg m N)) (y : OCReg m N) :
    (Matrix.of fun x z : OCReg m N ↦ if x = σ z then (1 : ℂ) else 0) *ᵥ Pi.single y 1 =
      Pi.single (σ y) 1 := by
  ext x; rw [Matrix.mulVec_single_one, Matrix.col_apply]; simp [Pi.single_apply]

private def fermionDiagPerm (m n : ℕ) (ℓ₀ : Fin m → Bool) (p : Fin n) :
    Equiv.Perm (OCReg m (2 * n)) :=
  Function.Involutive.toPerm
    (fun ⟨v, a, ℓ, J⟩ ↦
      (if ℓ = ℓ₀ ∧ J (pairModeEven p) = true ∧ J (pairModeOdd p) = true then !v else v, a, ℓ, J))
    (fun ⟨_, _, _, _⟩ ↦ by dsimp only; split_ifs <;> simp)

private def fermionOffGate1Perm (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    Equiv.Perm (OCReg m (2 * n)) :=
  Function.Involutive.toPerm
    (fun ⟨v, a, ℓ, J⟩ ↦
      (v,
       if v = true ∧ ℓ = ℓ₀ ∧ (J (pairModeEven p) = false ∧ J (pairModeOdd p) = false) ∧
         (J (pairModeEven q) = true ∧ J (pairModeOdd q) = true) then !a else a, ℓ, J))
    (fun ⟨_, _, _, _⟩ ↦ by dsimp only; split_ifs <;> simp)

/-- Direct $2n$-spin-orbital diagonal $U_\ell$ gate (`examples.tex:257-271`, Figure 14 left). -/
def fermionBlockDiag (m n : ℕ) (ℓ₀ : Fin m → Bool) (p : Fin n) :
    Matrix (OCReg m (2 * n)) (OCReg m (2 * n)) ℂ :=
  Matrix.of fun s₁ s₂ ↦ if s₁ = fermionDiagPerm m n ℓ₀ p s₂ then 1 else 0

/-- Slice 1 of direct $2n$-spin-orbital off-diagonal $U_\ell$ (`examples.tex:273-289`, Fig. 14). -/
def fermionOffGate1 (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    Matrix (OCReg m (2 * n)) (OCReg m (2 * n)) ℂ :=
  Matrix.of fun s₁ s₂ ↦ if s₁ = fermionOffGate1Perm m n ℓ₀ p q s₂ then 1 else 0

private lemma fermionBlockDiag_mulVec_single (m n : ℕ) (ℓ₀ : Fin m → Bool) (p : Fin n)
    (v a : Bool) (ℓ : Fin m → Bool) (J : Fin (2 * n) → Bool) :
    fermionBlockDiag m n ℓ₀ p *ᵥ Pi.single (v, a, ℓ, J) 1 =
      Pi.single
        (if ℓ = ℓ₀ ∧ J (pairModeEven p) = true ∧ J (pairModeOdd p) = true then !v else v,
         a, ℓ, J) 1 :=
  ocPermMatrix_mulVec_single (fermionDiagPerm m n ℓ₀ p) (v, a, ℓ, J)

private lemma fermionOffGate1_mulVec_single (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n)
    (v a : Bool) (ℓ : Fin m → Bool) (J : Fin (2 * n) → Bool) :
    fermionOffGate1 m n ℓ₀ p q *ᵥ Pi.single (v, a, ℓ, J) 1 =
      Pi.single
        (v,
         if v = true ∧ ℓ = ℓ₀ ∧ (J (pairModeEven p) = false ∧ J (pairModeOdd p) = false) ∧
           (J (pairModeEven q) = true ∧ J (pairModeOdd q) = true) then !a else a, ℓ, J) 1 :=
  ocPermMatrix_mulVec_single (fermionOffGate1Perm m n ℓ₀ p q) (v, a, ℓ, J)

/-- Direct $2n$-spin-orbital $U_\ell$ block (`examples.tex:255-292`, Figure 14). -/
def fermionUBlock (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    Matrix (OCReg m (2 * n)) (OCReg m (2 * n)) ℂ :=
  if p = q then fermionBlockDiag m n ℓ₀ p
  else uOffGate4 m (2 * n) ℓ₀ * uOffGate3 m (2 * n) *
    (uOffGate2 m (2 * n) (pairModeEven p) (pairModeEven q) *
      uOffGate2 m (2 * n) (pairModeOdd p) (pairModeOdd q)) * fermionOffGate1 m n ℓ₀ p q

lemma fermionUBlock_def (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    fermionUBlock m n ℓ₀ p q =
      if p = q then fermionBlockDiag m n ℓ₀ p
      else uOffGate4 m (2 * n) ℓ₀ * uOffGate3 m (2 * n) *
        (uOffGate2 m (2 * n) (pairModeEven p) (pairModeEven q) *
          uOffGate2 m (2 * n) (pairModeOdd p) (pairModeOdd q)) *
        fermionOffGate1 m n ℓ₀ p q := by rfl

/-- Direct $2n$-spin-orbital $O_C$ circuit (`examples.tex:241-292`). -/
def fermionOCGateCircuit {L : ℕ} (m n : ℕ) (terms : Fin L → Fin n × Fin n) :
    Matrix (OCReg m (2 * n)) (OCReg m (2 * n)) ℂ :=
  (List.ofFn fun k : Fin L ↦
    fermionUBlock m n (natToBits m k.1) (terms k).1 (terms k).2).reverse.prod *
    pauliXVal m (2 * n)

lemma fermionOCGateCircuit_def {L : ℕ} (m n : ℕ) (terms : Fin L → Fin n × Fin n) :
    fermionOCGateCircuit m n terms =
      (List.ofFn fun k : Fin L ↦
        fermionUBlock m n (natToBits m k.1) (terms k).1 (terms k).2).reverse.prod *
        pauliXVal m (2 * n) := by rfl

/-- Complete $2n$-spin-orbital circuit `fermionUHCircuit` on `UHReg m (2 * n)` encoding
`fermionPairingHamiltonian terms v` directly on the $2^{2n}$-dimensional Fock space. -/
noncomputable def fermionUHCircuit {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) :
    Matrix (UHReg m (2 * n)) (UHReg m (2 * n)) ℂ :=
  uhDiffusion m (2 * n) *
    (((1 : Matrix Bool Bool ℂ) ⊗ₖ fermionOCGateCircuit m n terms).reindex
      (uhOCEquiv m (2 * n)) (uhOCEquiv m (2 * n))) *
    uhOH m (2 * n) v * uhDiffusion m (2 * n)

lemma fermionUHCircuit_def {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) :
    fermionUHCircuit m n terms v =
      uhDiffusion m (2 * n) *
        (((1 : Matrix Bool Bool ℂ) ⊗ₖ fermionOCGateCircuit m n terms).reindex
          (uhOCEquiv m (2 * n)) (uhOCEquiv m (2 * n))) *
        uhOH m (2 * n) v * uhDiffusion m (2 * n) := by rfl

/-- `fermionUBlock m n ℓ₀ p q` is unitary on `OCReg m (2 * n)`. -/
theorem fermionUBlock_mem_unitaryGroup (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    fermionUBlock m n ℓ₀ p q ∈ Matrix.unitaryGroup (OCReg m (2 * n)) ℂ := by
  rw [fermionUBlock_def]; split_ifs
  · exact ocPermMatrix_mem_unitaryGroup (fermionDiagPerm m n ℓ₀ p)
  · exact mul_mem (mul_mem (mul_mem (uOffGate4_mem_unitaryGroup m (2 * n) ℓ₀)
      (uOffGate3_mem_unitaryGroup m (2 * n)))
      (mul_mem (uOffGate2_mem_unitaryGroup _ _ _ _) (uOffGate2_mem_unitaryGroup _ _ _ _)))
      (ocPermMatrix_mem_unitaryGroup (fermionOffGate1Perm m n ℓ₀ p q))

/-- `fermionOCGateCircuit m n terms` is unitary on `OCReg m (2 * n)`. -/
theorem fermionOCGateCircuit_mem_unitaryGroup {L : ℕ} (m n : ℕ) (terms : Fin L → Fin n × Fin n) :
    fermionOCGateCircuit m n terms ∈ Matrix.unitaryGroup (OCReg m (2 * n)) ℂ := by
  rw [fermionOCGateCircuit_def]
  refine mul_mem ?_ (pauliXVal_mem_unitaryGroup m (2 * n))
  refine Submonoid.list_prod_mem _ fun x hx ↦ ?_
  rw [List.mem_reverse, List.mem_ofFn] at hx; rcases hx with ⟨k, rfl⟩
  exact fermionUBlock_mem_unitaryGroup m n _ _ _

private lemma fermionUBlock_mulVec_true_false (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n)
    (ℓ : Fin m → Bool) (J : Fin (2 * n) → Bool) :
    fermionUBlock m n ℓ₀ p q *ᵥ Pi.single (true, false, ℓ, J) 1 =
      if ℓ = ℓ₀ ∧ fermionPqCond p q J then
        Pi.single (false, false, ℓ,
          J ∘ Equiv.swap (pairModeOdd p) (pairModeOdd q) ∘
            Equiv.swap (pairModeEven p) (pairModeEven q)) 1
      else Pi.single (true, false, ℓ, J) 1 := by
  rw [fermionUBlock_def]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, fermionBlockDiag_mulVec_single, fermionPqCond, true_or, and_true,
      Equiv.swap_self]
    split_ifs <;> rfl
  · simp only [hpq, ↓reduceIte, ← Matrix.mulVec_mulVec, fermionOffGate1_mulVec_single,
      uOffGate2_mulVec_single, uOffGate3_mulVec_single, uOffGate4_mulVec_single, fermionPqCond,
      false_or]
    by_cases hℓ : ℓ = ℓ₀
    · subst hℓ
      cases J (pairModeEven p) <;> cases J (pairModeOdd p) <;>
        cases J (pairModeEven q) <;> cases J (pairModeOdd q) <;> simp [Function.comp_assoc]
    · simp [hℓ]

private lemma fermionUBlock_mulVec_ne_false (m n : ℕ) {ℓ₀ ℓ : Fin m → Bool} (hne : ℓ ≠ ℓ₀)
    (p q : Fin n) (v : Bool) (J : Fin (2 * n) → Bool) :
    fermionUBlock m n ℓ₀ p q *ᵥ Pi.single (v, false, ℓ, J) 1 = Pi.single (v, false, ℓ, J) 1 := by
  rw [fermionUBlock_def]
  by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte, fermionBlockDiag_mulVec_single, hne, false_and]
  · simp only [hpq, ↓reduceIte, ← Matrix.mulVec_mulVec, fermionOffGate1_mulVec_single,
      uOffGate2_mulVec_single, uOffGate3_mulVec_single, uOffGate4_mulVec_single, hne, false_and,
      and_false, Bool.false_eq_true]

private lemma ocBlock_list_prod_mulVec_zero {m N L : ℕ} (hL : L ≤ 2 ^ m)
    (B : Fin L → Matrix (OCReg m N) (OCReg m N) ℂ)
    (valid : Fin L → (Fin N → Bool) → Prop) [∀ k J, Decidable (valid k J)]
    (act : Fin L → (Fin N → Bool) → (Fin N → Bool))
    (hact : ∀ (k : Fin L) (J : Fin N → Bool),
      B k *ᵥ Pi.single (true, false, natToBits m k.1, J) 1 =
        if valid k J then Pi.single (false, false, natToBits m k.1, act k J) 1
        else Pi.single (true, false, natToBits m k.1, J) 1)
    (hinact : ∀ (k : Fin L) (ℓ : Fin m → Bool) (v : Bool) (J : Fin N → Bool),
      ℓ ≠ natToBits m k.1 → B k *ᵥ Pi.single (v, false, ℓ, J) 1 = Pi.single (v, false, ℓ, J) 1)
    (ℓ : Fin m → Bool) (J : Fin N → Bool) :
    ((List.ofFn B).reverse.prod * pauliXVal m N) *ᵥ Pi.single (false, false, ℓ, J) 1 =
      if h : bitsToNat ℓ < L then
        if valid ⟨bitsToNat ℓ, h⟩ J then Pi.single (false, false, ℓ, act ⟨bitsToNat ℓ, h⟩ J) 1
        else Pi.single (true, false, ℓ, J) 1
      else Pi.single (true, false, ℓ, J) 1 := by
  rw [← Matrix.mulVec_mulVec, pauliXVal_mulVec_single, Bool.not_false]
  let idxs : List (Fin L) := (List.ofFn fun k : Fin L ↦ k).reverse
  have hnd : idxs.Nodup := List.nodup_reverse.mpr (List.nodup_ofFn.mpr fun _ _ h ↦ h)
  have hprod : (List.ofFn B).reverse = idxs.map B := by
    dsimp only [idxs]; rw [List.map_reverse, List.map_ofFn]; rfl
  rw [hprod]
  have hinact_list : ∀ (ks : List (Fin L)), (∀ k ∈ ks, ℓ ≠ natToBits m k.1) →
      ∀ (v : Bool) (J' : Fin N → Bool),
        (ks.map B).prod *ᵥ Pi.single (v, false, ℓ, J') 1 = Pi.single (v, false, ℓ, J') 1 := by
    intro ks; induction ks with
    | nil => intro _ _ _; rw [List.map_nil, List.prod_nil, Matrix.one_mulVec]
    | cons hd tl ih =>
      intro hall v J'
      rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec,
        ih (fun k hk ↦ hall k (List.mem_cons_of_mem hd hk)),
        hinact hd ℓ v J' (hall hd List.mem_cons_self)]
  have hmain : ∀ (ks : List (Fin L)), ks.Nodup →
      (ks.map B).prod *ᵥ Pi.single (true, false, ℓ, J) 1 =
        if h : bitsToNat ℓ < L then
          if ⟨bitsToNat ℓ, h⟩ ∈ ks then
            if valid ⟨bitsToNat ℓ, h⟩ J then Pi.single (false, false, ℓ, act ⟨bitsToNat ℓ, h⟩ J) 1
            else Pi.single (true, false, ℓ, J) 1
          else Pi.single (true, false, ℓ, J) 1
        else Pi.single (true, false, ℓ, J) 1 := by
    intro ks; induction ks with
    | nil =>
      intro _; rw [List.map_nil, List.prod_nil, Matrix.one_mulVec]
      by_cases h : bitsToNat ℓ < L <;> simp [h]
    | cons hd tl ih =>
      intro hnd_ks; rw [List.nodup_cons] at hnd_ks
      rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
      by_cases hℓ_hd : ℓ = natToBits m hd.1
      · have htl_ne : ∀ k ∈ tl, ℓ ≠ natToBits m k.1 := fun k hk heq ↦ hnd_ks.1 (by
          have hk_eq : k = hd := Fin.ext (by rw [← bitsToNat_natToBits (lt_of_lt_of_le k.2 hL),
            ← heq, hℓ_hd, bitsToNat_natToBits (lt_of_lt_of_le hd.2 hL)])
          exact hk_eq ▸ hk)
        rw [hinact_list tl htl_ne true J, hℓ_hd, hact hd J]
        have hbits : bitsToNat (natToBits m hd.1) = hd.1 :=
          bitsToNat_natToBits (lt_of_lt_of_le hd.2 hL)
        have hlt : bitsToNat (natToBits m hd.1) < L := hbits.symm ▸ hd.2
        simp only [hlt, ↓reduceDIte]
        have hfin : (⟨bitsToNat (natToBits m hd.1), hlt⟩ : Fin L) = hd := Fin.ext hbits
        simp [hfin]
      · rw [ih hnd_ks.2]
        by_cases h : bitsToNat ℓ < L
        · have hne_fin : (⟨bitsToNat ℓ, h⟩ : Fin L) ≠ hd := fun heq ↦
            hℓ_hd (by rw [← heq]; simp [natToBits_bitsToNat])
          simp only [h, ↓reduceDIte, List.mem_cons, hne_fin, false_or]
          split_ifs <;> exact hinact hd ℓ _ _ hℓ_hd
        · simp only [h, ↓reduceDIte]; exact hinact hd ℓ true J hℓ_hd
  rw [hmain idxs hnd]
  by_cases h : bitsToNat ℓ < L
  · simp [h, show (⟨bitsToNat ℓ, h⟩ : Fin L) ∈ idxs from
      List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨⟨bitsToNat ℓ, h⟩, rfl⟩)]
  · simp [h]

/-- **Full $2n$-Fermion Block-Encoding Theorem (`examples.tex` Section 5.2, Figure 14)**:
For `L ≤ 2 ^ m` and `v k ∈ [-1, 1]`, reindexing `fermionUHCircuit m n terms v` by
`uhAncillaEquiv m (2 * n)` yields an exact `(2 ^ m, m + 3)`-qubit block encoding of
`fermionPairingHamiltonian terms v` on `Fin (2 * n) → Bool`. -/
theorem fermionUHCircuit_isExactQubitBlockEncoding {L : ℕ} (m n : ℕ) (hL : L ≤ 2 ^ m)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) (hv : ∀ k : Fin L, -1 ≤ v k ∧ v k ≤ 1) :
    IsExactQubitBlockEncoding (m + 3) (2 * n) (2 ^ m)
      ((fermionUHCircuit m n terms v).reindex
        (uhAncillaEquiv m (2 * n)) (uhAncillaEquiv m (2 * n)))
      (fermionPairingHamiltonian terms v) := by
  have hOC_zero := ocBlock_list_prod_mulVec_zero hL
    (fun k ↦ fermionUBlock m n (natToBits m k.1) (terms k).1 (terms k).2)
    (fun k J ↦ fermionPqCond (terms k).1 (terms k).2 J)
    (fun k J ↦ J ∘ Equiv.swap (pairModeOdd (terms k).1) (pairModeOdd (terms k).2) ∘
      Equiv.swap (pairModeEven (terms k).1) (pairModeEven (terms k).2))
    (fun k J ↦ by rw [fermionUBlock_mulVec_true_false]; simp)
    (fun k ℓ vBit J hne ↦ fermionUBlock_mulVec_ne_false m n hne (terms k).1 (terms k).2 vBit J)
  have hgen := (generalUH_state_entry_and_blockEncoding hL (fermionOCGateCircuit m n terms)
    (fermionOCGateCircuit_mem_unitaryGroup m n terms)
    (fun k J ↦ fermionPqCond (terms k).1 (terms k).2 J)
    (fun k J ↦ J ∘ Equiv.swap (pairModeOdd (terms k).1) (pairModeOdd (terms k).2) ∘
      Equiv.swap (pairModeEven (terms k).1) (pairModeEven (terms k).2))
    (by simpa only [fermionOCGateCircuit_def] using hOC_zero) v hv).2.2
  have hH : (Matrix.of fun I J : Fin (2 * n) → Bool ↦ ∑ k : Fin L, (v k : ℂ) *
      (if fermionPqCond (terms k).1 (terms k).2 J ∧
        I = J ∘ Equiv.swap (pairModeOdd (terms k).1) (pairModeOdd (terms k).2) ∘
          Equiv.swap (pairModeEven (terms k).1) (pairModeEven (terms k).2) then 1 else 0)) =
      fermionPairingHamiltonian terms v := by
    ext I J; rw [Matrix.of_apply, fermionPairingHamiltonian_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [fermionPqCond, and_assoc]
  simpa only [fermionUHCircuit_def, hH] using hgen

/-! ### 3. Section 4.4: Two-CNOT Swap Simplification & Gate Complexity (`circuit.tex:588-595`) -/

private def cnotAToFockPerm (m n : ℕ) (r : Fin n) : Equiv.Perm (OCReg m n) :=
  Function.Involutive.toPerm
    (fun ⟨v, a, ℓ, j⟩ ↦ (v, a, ℓ, if a = true then Function.update j r (!j r) else j))
    (fun ⟨_, a, _, _⟩ ↦ by
      dsimp only; by_cases ha : a = true
      · simp only [ha, ↓reduceIte]; congr 3; ext s; by_cases hs : s = r <;> simp [hs]
      · simp [ha])

/-- Standard two-qubit CNOT gate on `OCReg m n` controlled on `a = true` targeting `j r`. -/
def cnotAToFock (m n : ℕ) (r : Fin n) : Matrix (OCReg m n) (OCReg m n) ℂ :=
  Matrix.of fun s₁ s₂ : OCReg m n ↦ if s₁ = cnotAToFockPerm m n r s₂ then 1 else 0

/-- `cnotAToFock m n r` is unitary on `OCReg m n`. -/
theorem cnotAToFock_mem_unitaryGroup (m n : ℕ) (r : Fin n) :
    cnotAToFock m n r ∈ Matrix.unitaryGroup (OCReg m n) ℂ :=
  ocPermMatrix_mem_unitaryGroup (cnotAToFockPerm m n r)

/-- Computational-basis action of `cnotAToFock m n r`. -/
theorem cnotAToFock_mulVec_single (m n : ℕ) (r : Fin n)
    (v a : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    cnotAToFock m n r *ᵥ Pi.single (v, a, ℓ, j) 1 =
      Pi.single (v, a, ℓ, if a = true then Function.update j r (!j r) else j) 1 :=
  ocPermMatrix_mulVec_single (cnotAToFockPerm m n r) (v, a, ℓ, j)

/-- Exact replacement of the Fredkin gate `uOffGate2` by two CNOTs `cnotAToFock m n q *
cnotAToFock m n p` on every opposite-occupation basis ket `j p ≠ j q` (`circuit.tex:592`). -/
theorem two_cnotAToFock_eq_swap_of_ne (m n : ℕ) {p q : Fin n} (hpq : p ≠ q)
    (v a : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool) (hocc : j p ≠ j q) :
    (cnotAToFock m n q * cnotAToFock m n p) *ᵥ Pi.single (v, a, ℓ, j) 1 =
      uOffGate2 m n p q *ᵥ Pi.single (v, a, ℓ, j) 1 := by
  rw [← Matrix.mulVec_mulVec, cnotAToFock_mulVec_single, cnotAToFock_mulVec_single,
    uOffGate2_mulVec_single]
  by_cases ha : a = true
  · simp only [ha, ↓reduceIte]
    suffices Function.update (Function.update j p (!j p)) q (!Function.update j p (!j p) q) =
        j ∘ Equiv.swap p q by rw [this]
    ext k; rw [Function.update_of_ne (β := fun _ ↦ Bool) hpq.symm]
    by_cases hkp : k = p
    · subst hkp; rw [Function.update_of_ne (β := fun _ ↦ Bool) hpq, Function.update_self,
        Function.comp_apply, Equiv.swap_apply_left]
      cases h1 : j k <;> cases h2 : j q <;> simp_all
    · by_cases hkq : k = q
      · subst hkq; rw [Function.update_self, Function.comp_apply, Equiv.swap_apply_right]
        cases h1 : j p <;> cases h2 : j k <;> simp_all
      · rw [Function.update_of_ne (β := fun _ ↦ Bool) hkq,
          Function.update_of_ne (β := fun _ ↦ Bool) hkp, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne hkp hkq]
  · simp [ha]

/-- Off-diagonal $U_\ell$ block with the Fredkin gate replaced by two CNOTs (`circuit.tex:592`). -/
def uBlockOffDiagTwoCNOT (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    Matrix (OCReg m n) (OCReg m n) ℂ :=
  uOffGate4 m n ℓ₀ * uOffGate3 m n * (cnotAToFock m n q * cnotAToFock m n p) * uOffGate1 m n ℓ₀ p q

lemma uBlockOffDiagTwoCNOT_def (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    uBlockOffDiagTwoCNOT m n ℓ₀ p q = uOffGate4 m n ℓ₀ * uOffGate3 m n *
      (cnotAToFock m n q * cnotAToFock m n p) * uOffGate1 m n ℓ₀ p q := by rfl

/-- Unified $U_\ell$ block using `uBlockOffDiagTwoCNOT` for `p ≠ q`. -/
def uBlockTwoCNOT (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    Matrix (OCReg m n) (OCReg m n) ℂ :=
  if p = q then uBlockDiag m n ℓ₀ p else uBlockOffDiagTwoCNOT m n ℓ₀ p q

lemma uBlockTwoCNOT_def (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    uBlockTwoCNOT m n ℓ₀ p q =
      if p = q then uBlockDiag m n ℓ₀ p else uBlockOffDiagTwoCNOT m n ℓ₀ p q := by rfl

/-- Gate-level $O_C$ circuit built with two-CNOT controlled swaps (`circuit.tex:592`). -/
def ocGateCircuitTwoCNOT {L : ℕ} (m n : ℕ) (terms : Fin L → Fin n × Fin n) :
    Matrix (OCReg m n) (OCReg m n) ℂ :=
  (List.ofFn fun k : Fin L ↦
    uBlockTwoCNOT m n (natToBits m k.1) (terms k).1 (terms k).2).reverse.prod * pauliXVal m n

lemma ocGateCircuitTwoCNOT_def {L : ℕ} (m n : ℕ) (terms : Fin L → Fin n × Fin n) :
    ocGateCircuitTwoCNOT m n terms = (List.ofFn fun k : Fin L ↦
      uBlockTwoCNOT m n (natToBits m k.1) (terms k).1 (terms k).2).reverse.prod *
      pauliXVal m n := by rfl

/-- Complete circuit $U_{\mathcal{H}}$ with two-CNOT controlled swaps (`circuit.tex:592`). -/
noncomputable def uhCompleteCircuitTwoCNOT {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) : Matrix (UHReg m n) (UHReg m n) ℂ :=
  uhDiffusion m n * (((1 : Matrix Bool Bool ℂ) ⊗ₖ ocGateCircuitTwoCNOT m n terms).reindex
    (uhOCEquiv m n) (uhOCEquiv m n)) * uhOH m n v * uhDiffusion m n

lemma uhCompleteCircuitTwoCNOT_def {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) :
    uhCompleteCircuitTwoCNOT m n terms v = uhDiffusion m n *
      (((1 : Matrix Bool Bool ℂ) ⊗ₖ ocGateCircuitTwoCNOT m n terms).reindex
        (uhOCEquiv m n) (uhOCEquiv m n)) * uhOH m n v * uhDiffusion m n := by rfl

/-- `uBlockOffDiagTwoCNOT m n ℓ₀ p q` is unitary on `OCReg m n`. -/
theorem uBlockOffDiagTwoCNOT_mem_unitaryGroup (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    uBlockOffDiagTwoCNOT m n ℓ₀ p q ∈ Matrix.unitaryGroup (OCReg m n) ℂ :=
  mul_mem (mul_mem (mul_mem (uOffGate4_mem_unitaryGroup m n ℓ₀) (uOffGate3_mem_unitaryGroup m n))
    (mul_mem (cnotAToFock_mem_unitaryGroup m n q) (cnotAToFock_mem_unitaryGroup m n p)))
    (uOffGate1_mem_unitaryGroup m n ℓ₀ p q)

/-- `ocGateCircuitTwoCNOT m n terms` is unitary on `OCReg m n`. -/
theorem ocGateCircuitTwoCNOT_mem_unitaryGroup {L : ℕ} (m n : ℕ) (terms : Fin L → Fin n × Fin n) :
    ocGateCircuitTwoCNOT m n terms ∈ Matrix.unitaryGroup (OCReg m n) ℂ := by
  rw [ocGateCircuitTwoCNOT_def]; refine mul_mem ?_ (pauliXVal_mem_unitaryGroup m n)
  refine Submonoid.list_prod_mem _ fun x hx ↦ ?_
  rw [List.mem_reverse, List.mem_ofFn] at hx; rcases hx with ⟨k, rfl⟩
  rw [uBlockTwoCNOT_def]; split_ifs
  exacts [uBlockDiag_mem_unitaryGroup m n _ _, uBlockOffDiagTwoCNOT_mem_unitaryGroup m n _ _ _]

/-- Exact agreement of `uBlockOffDiagTwoCNOT` with `uBlockOffDiag` on every post-$X$ computational
basis ket `|true⟩_v |false⟩_a |ℓ⟩ |j⟩` when `p ≠ q`. -/
theorem uBlockOffDiagTwoCNOT_mulVec_true_false (m n : ℕ) (ℓ₀ : Fin m → Bool) {p q : Fin n}
    (hpq : p ≠ q) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    uBlockOffDiagTwoCNOT m n ℓ₀ p q *ᵥ Pi.single (true, false, ℓ, j) 1 =
      uBlockOffDiag m n ℓ₀ p q *ᵥ Pi.single (true, false, ℓ, j) 1 := by
  have hlhs : uBlockOffDiagTwoCNOT m n ℓ₀ p q *ᵥ Pi.single (true, false, ℓ, j) 1 =
      (uOffGate4 m n ℓ₀ * uOffGate3 m n) *ᵥ ((cnotAToFock m n q * cnotAToFock m n p) *ᵥ
        (uOffGate1 m n ℓ₀ p q *ᵥ Pi.single (true, false, ℓ, j) 1)) := by
    rw [uBlockOffDiagTwoCNOT_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hrhs : uBlockOffDiag m n ℓ₀ p q *ᵥ Pi.single (true, false, ℓ, j) 1 =
      (uOffGate4 m n ℓ₀ * uOffGate3 m n) *ᵥ
        (uOffGate2 m n p q *ᵥ (uOffGate1 m n ℓ₀ p q *ᵥ Pi.single (true, false, ℓ, j) 1)) := by
    rw [uBlockOffDiag_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  by_cases hcond : ℓ = ℓ₀ ∧ j p = false ∧ j q = true
  · have hg1 : uOffGate1 m n ℓ₀ p q *ᵥ Pi.single (true, false, ℓ, j) 1 =
        Pi.single (true, true, ℓ, j) 1 := by rw [uOffGate1_mulVec_single]; simp [hcond]
    have hocc : j p ≠ j q := by rw [hcond.2.1, hcond.2.2]; decide
    rw [hlhs, hrhs, hg1, two_cnotAToFock_eq_swap_of_ne m n hpq true true ℓ j hocc]
  · have hg1 : uOffGate1 m n ℓ₀ p q *ᵥ Pi.single (true, false, ℓ, j) 1 =
        Pi.single (true, false, ℓ, j) 1 := by rw [uOffGate1_mulVec_single]; simp [hcond]
    rw [hlhs, hrhs, hg1, ← Matrix.mulVec_mulVec _ (cnotAToFock m n q) (cnotAToFock m n p),
      cnotAToFock_mulVec_single, cnotAToFock_mulVec_single, uOffGate2_mulVec_single]
    simp only [Bool.false_eq_true, ↓reduceIte]

/-- Inactive-branch preservation: for `ℓ ≠ ℓ₀`, `uBlockOffDiagTwoCNOT` fixes
`|v⟩_v |false⟩_a |ℓ⟩ |j⟩` for both `v = false` and `v = true`. -/
theorem uBlockOffDiagTwoCNOT_mulVec_ne_false (m n : ℕ) {ℓ₀ ℓ : Fin m → Bool} (hne : ℓ ≠ ℓ₀)
    (p q : Fin n) (v : Bool) (j : Fin n → Bool) :
    uBlockOffDiagTwoCNOT m n ℓ₀ p q *ᵥ Pi.single (v, false, ℓ, j) 1 =
      Pi.single (v, false, ℓ, j) 1 := by
  rw [uBlockOffDiagTwoCNOT_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, uOffGate1_mulVec_single,
    cnotAToFock_mulVec_single, cnotAToFock_mulVec_single, uOffGate3_mulVec_single,
    uOffGate4_mulVec_single]
  simp [hne]

/-- **Two-CNOT Swap Block-Encoding Theorem (`circuit.tex:592`)**:
Replacing every off-diagonal Fredkin gate in `uhCompleteCircuit` with two standard CNOTs yields an
exact `(2 ^ m, m + 3)`-qubit block encoding of `quasiPairingHamiltonian terms v`. -/
theorem uhCompleteCircuitTwoCNOT_isExactQubitBlockEncoding {L : ℕ} (m n : ℕ) (hL : L ≤ 2 ^ m)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) (hv : ∀ k : Fin L, -1 ≤ v k ∧ v k ≤ 1) :
    IsExactQubitBlockEncoding (m + 3) n (2 ^ m)
      ((uhCompleteCircuitTwoCNOT m n terms v).reindex (uhAncillaEquiv m n) (uhAncillaEquiv m n))
      (quasiPairingHamiltonian terms v) := by
  have hOC_zero := ocBlock_list_prod_mulVec_zero hL
    (fun k ↦ uBlockTwoCNOT m n (natToBits m k.1) (terms k).1 (terms k).2)
    (fun k j' ↦ pqCond (terms k).1 (terms k).2 j')
    (fun k j' ↦ j' ∘ Equiv.swap (terms k).1 (terms k).2)
    (fun k j' ↦ by
      have hu := uBlock_mulVec_true_false m n (natToBits m k.1) (terms k).1 (terms k).2
        (natToBits m k.1) j'
      rw [uBlockTwoCNOT_def]; rw [uBlock_def] at hu
      by_cases hpq : (terms k).1 = (terms k).2
      · simpa [hpq] using hu
      · simp only [hpq, ↓reduceIte, uBlockOffDiagTwoCNOT_mulVec_true_false m n _ hpq]
        simpa [hpq] using hu)
    (fun k ℓ vBit j' hne ↦ by
      have hu := uBlock_mulVec_ne_false m n hne (terms k).1 (terms k).2 vBit j'
      rw [uBlockTwoCNOT_def]; rw [uBlock_def] at hu
      by_cases hpq : (terms k).1 = (terms k).2
      · simpa [hpq] using hu
      · simp [hpq, uBlockOffDiagTwoCNOT_mulVec_ne_false m n hne])
  have hgen := (generalUH_state_entry_and_blockEncoding hL (ocGateCircuitTwoCNOT m n terms)
    (ocGateCircuitTwoCNOT_mem_unitaryGroup m n terms)
    (fun k j' ↦ pqCond (terms k).1 (terms k).2 j')
    (fun k j' ↦ j' ∘ Equiv.swap (terms k).1 (terms k).2)
    (by simpa only [ocGateCircuitTwoCNOT_def] using hOC_zero) v hv).2.2
  have hH : (Matrix.of fun i j : Fin n → Bool ↦
      ∑ k : Fin L, (v k : ℂ) *
        (if pqCond (terms k).1 (terms k).2 j ∧
          i = j ∘ Equiv.swap (terms k).1 (terms k).2 then 1 else 0)) =
      quasiPairingHamiltonian terms v := by ext i j; simp [quasiPairingHamiltonian_apply]
  simpa only [uhCompleteCircuitTwoCNOT_def, hH] using hgen

end Papers.arxiv_2402_11205
