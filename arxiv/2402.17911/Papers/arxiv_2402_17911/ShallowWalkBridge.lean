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

public import Papers.arxiv_2402_17911.ShallowCircuit

/-!
# Multi-Layer Pauli Transfer-Matrix Walks and Optimal-Depth Bridge

Formalizes the exact multi-layer Pauli transfer-matrix random-walk theorem for general noisy
shallow twirled circuits and the depolarizing-noise `PauliWalkEnsemble` bridge to
`OptimalDepth.shadowNormLog3Bound` and `OptimalDepth.shadowNormLog3PostBound` under standard Lean
axioms for `arXiv:2402.17911v2`.

## Main declarations
- `pauliLindbladDamping`, `IsPauliPermGate`, `twirlTransitionProb`,
  `shallowTwirledNoisyEnsemble_pauliWeight_zero`, `shallowTwirledNoisyEnsemble_pauliWeight_succ`.
- `shallowWalkPauliSeq`, `shallowWalkTrajProb`, `sum_shallowWalkTrajProb`,
  `shallowTwirledNoisyEnsemble_pauliWeight_eq_walk`,
  `shallowTwirledNoisyEnsemble_pauliWeight_eq_walk_nil_readout`,
  `shallowTwirledNoisyEnsemble_pauliWeight_pos`.
- `singleSitePauli`, `depolarizingNoiseTerms`, `pauliLindbladDamping_depolarizingNoiseTerms`,
  `shallowCircuitWalkEnsemble`, `shallowTwirled_noiselessPauliWeight_eq_walk`,
  `shallowTwirled_noisyPauliWeight_eq_walk`, `shallowTwirled_noisyPauliWeightPost_eq_walk`,
  `shadowNormLog3_inv_shallowTwirled_le`, `shadowNormLog3_sq_shallowTwirled_le`,
  `shadowNormLog3Post_inv_shallowTwirled_le`, `shadowNormLog3Post_sq_shallowTwirled_le`.

## Source correspondence
- Section 2 (`main.tex:203-206`) and Appendix A
  (`\label{app:local-scramble}`, `main.tex:424-433`):
  `shallowTwirledNoisyEnsemble_pauliWeight_eq_walk`, `shallowTwirledNoisyEnsemble_pauliWeight_pos`.
- Section 3.1 (`\label{thm:optimal}`, `main.tex:225-235`):
  `depolarizingNoiseTerms`, `pauliLindbladDamping_depolarizingNoiseTerms`,
  `shallowCircuitWalkEnsemble`, `shadowNormLog3_inv_shallowTwirled_le`,
  `shadowNormLog3_sq_shallowTwirled_le`, `shadowNormLog3Post_inv_shallowTwirled_le`,
  `shadowNormLog3Post_sq_shallowTwirled_le`.
- Section 3.2 (`\label{sec:noise}`, `main.tex:268-278`): `shallowWalkPauliSeq`,
  `shallowWalkTrajProb`, `shallowTwirledNoisyEnsemble_pauliWeight_eq_walk`.
- Appendix C.2 (`\label{app:tensor-network}`, `main.tex:702-723`): `pauliLindbladDamping`
  (`main.tex:718`), `twirlTransitionProb` (`main.tex:703-708`), `IsPauliPermGate`
  (`main.tex:711-715`), `shallowTwirledNoisyEnsemble_pauliWeight_eq_walk_nil_readout`
  (`main.tex:720-723`).
- Appendix D and D.1 (`\label{app:optimal-depth}`, `main.tex:767-776, 805-822`):
  `shallowTwirled_noiselessPauliWeight_eq_walk`,
  `shallowTwirled_noisyPauliWeight_eq_walk`, `shallowTwirled_noisyPauliWeightPost_eq_walk`
  (`main.tex:807`), `shadowNormLog3_inv_shallowTwirled_le`,
  `shadowNormLog3_sq_shallowTwirled_le`, `shadowNormLog3Post_inv_shallowTwirled_le`,
  `shadowNormLog3Post_sq_shallowTwirled_le`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2402_17911

open scoped BigOperators Kronecker Matrix Matrix.Norms.L2Operator

private abbrev QMat (N : ℕ) := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ

/-! ### 1. Multi-Layer Pauli Transfer-Matrix Theorem -/

/-- Exact exponential damping eigenvalue of `NormedSpace.exp (pauliLindblad terms)` on
`pauliStringOp P`. -/
noncomputable def pauliLindbladDamping {N : ℕ} (terms : List (ℝ × PauliString N))
    (P : PauliString N) : ℝ :=
  Real.exp (-2 * ∑ i : Fin terms.length,
    if ¬Commute (pauliStringOp terms[i].2) (pauliStringOp P) then terms[i].1 else 0)

theorem pauliLindbladDamping_def {N : ℕ} (terms : List (ℝ × PauliString N)) (P : PauliString N) :
    pauliLindbladDamping terms P = Real.exp (-2 * ∑ i : Fin terms.length,
      if ¬Commute (pauliStringOp terms[i].2) (pauliStringOp P) then terms[i].1 else 0) := by
  rfl

@[simp] theorem pauliLindbladDamping_nil {N : ℕ} (P : PauliString N) :
    pauliLindbladDamping ([] : List (ℝ × PauliString N)) P = 1 := by
  simp [pauliLindbladDamping_def]

theorem pauliLindbladDamping_pos {N : ℕ} (terms : List (ℝ × PauliString N)) (P : PauliString N) :
    0 < pauliLindbladDamping terms P :=
  Real.exp_pos _

private lemma sum_fin_list {α : Type*} (l : List α) (f : α → ℝ) :
    (∑ i : Fin l.length, f l[i]) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t _ => simp [Fin.sum_univ_succ]

theorem pauliLindbladDamping_append {N : ℕ} (t₁ t₂ : List (ℝ × PauliString N)) (P : PauliString N) :
    pauliLindbladDamping (t₁ ++ t₂) P =
      pauliLindbladDamping t₁ P * pauliLindbladDamping t₂ P := by
  let g : ℝ × PauliString N → ℝ :=
    fun t ↦ if ¬Commute (pauliStringOp t.2) (pauliStringOp P) then t.1 else 0
  simp only [pauliLindbladDamping_def]
  rw [sum_fin_list (t₁ ++ t₂) g, sum_fin_list t₁ g, sum_fin_list t₂ g, List.map_append,
    List.sum_append, mul_add, Real.exp_add]

theorem exp_pauliLindblad_eq_damping {N : ℕ} (terms : List (ℝ × PauliString N))
    (P : PauliString N) :
    NormedSpace.exp (pauliLindblad terms) (pauliStringOp P) =
      (pauliLindbladDamping terms P : ℂ) • pauliStringOp P :=
  exp_pauliLindblad_apply_pauliStringOp terms P

/-- Conjugation by a fixed unitary `U` induces a signed Pauli permutation `π`. -/
def IsPauliPermGate {N : ℕ} (U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
    (π : Equiv.Perm (PauliString N)) : Prop :=
  ∀ P : PauliString N, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    U * pauliStringOp P * Uᴴ = (ε : ℂ) • pauliStringOp (π P)

theorem isPauliPermGate_iff {N : ℕ} (U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
    (π : Equiv.Perm (PauliString N)) :
    IsPauliPermGate U π ↔ ∀ P : PauliString N, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      U * pauliStringOp P * Uᴴ = (ε : ℂ) • pauliStringOp (π P) :=
  Iff.rfl

/-- Product of single-qubit Clifford twirl transition probabilities `P ↦ Q`. -/
noncomputable def twirlTransitionProb {N : ℕ} (Q P : PauliString N) : ℝ :=
  ∏ j : Fin N, singleQubitTwirlTransfer (Q j) (P j)

theorem twirlTransitionProb_def {N : ℕ} (Q P : PauliString N) :
    twirlTransitionProb Q P = ∏ j : Fin N, singleQubitTwirlTransfer (Q j) (P j) := by rfl

theorem twirlTransitionProb_nonneg {N : ℕ} (Q P : PauliString N) :
    0 ≤ twirlTransitionProb Q P := by
  rw [twirlTransitionProb_def]; refine Finset.prod_nonneg fun j _ ↦ ?_
  rw [singleQubitTwirlTransfer_apply]; split_ifs <;> norm_num

private lemma sum_pauliOp' {M : Type*} [AddCommMonoid M] (f : PauliOp → M) :
    ∑ p : PauliOp, f p = f .I + f .X + f .Y + f .Z := by
  rw [show (Finset.univ : Finset PauliOp) = {.I, .X, .Y, .Z} by ext p; cases p <;> simp]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton]; abel

theorem sum_twirlTransitionProb {N : ℕ} (P : PauliString N) :
    ∑ Q : PauliString N, twirlTransitionProb Q P = 1 := by
  simp_rw [twirlTransitionProb_def]
  rw [← Fintype.prod_sum (fun (j : Fin N) (q : PauliOp) ↦ singleQubitTwirlTransfer q (P j))]
  exact Finset.prod_eq_one fun j _ ↦ by
    rw [sum_pauliOp']; cases P j <;> simp <;> norm_num

theorem pauliSupport_eq_of_twirlTransitionProb_ne_zero {N : ℕ} {Q P : PauliString N}
    (h : twirlTransitionProb Q P ≠ 0) : pauliSupport Q = pauliSupport P := by
  ext j; simp only [mem_pauliSupport]
  by_contra hiff
  have hj : singleQubitTwirlTransfer (Q j) (P j) = 0 := by
    rw [singleQubitTwirlTransfer_apply]; cases hQj : Q j <;> cases hPj : P j <;> simp_all
  exact h (Finset.prod_eq_zero (Finset.mem_univ j) hj)

theorem pauliWeightCount_eq_of_twirlTransitionProb_ne_zero {N : ℕ} {Q P : PauliString N}
    (h : twirlTransitionProb Q P ≠ 0) : pauliWeightCount Q = pauliWeightCount P := by
  rw [pauliWeightCount_def, pauliWeightCount_def, pauliSupport_eq_of_twirlTransitionProb_ne_zero h]

private lemma sum_cliffordStringOp_act : ∀ (N : ℕ) (P : PauliString N) (F : PauliString N → ℂ),
    ((24 : ℂ)⁻¹ ^ N) * ∑ c : Fin N → Clifford1, F (fun j ↦ clifford1Act (c j) (P j)) =
      ∑ Q : PauliString N, (twirlTransitionProb Q P : ℂ) * F Q
  | 0, P, F => by
    have hQ (Q : PauliString 0) : Q = P := Subsingleton.elim Q P
    simp [hQ, twirlTransitionProb_def]
  | N + 1, P, F => by
    let eC : Clifford1 × (Fin N → Clifford1) ≃ (Fin (N + 1) → Clifford1) :=
      { toFun p := Fin.cons p.1 p.2, invFun c := (c 0, Fin.tail c),
        left_inv p := by simp, right_inv c := Fin.cons_self_tail c }
    let eP : PauliOp × PauliString N ≃ PauliString (N + 1) :=
      { toFun p := Fin.cons p.1 p.2, invFun Q := (Q 0, Fin.tail Q),
        left_inv p := by simp, right_inv Q := Fin.cons_self_tail Q }
    rw [← Equiv.sum_comp eC, Fintype.sum_prod_type, pow_succ', mul_assoc, Finset.mul_sum]
    have hinner (c₀ : Clifford1) :
        (24 : ℂ)⁻¹ ^ N * ∑ c' : Fin N → Clifford1,
          F (fun j ↦ clifford1Act (eC (c₀, c') j) (P j)) =
        ∑ Q' : PauliString N, (twirlTransitionProb Q' (Fin.tail P) : ℂ) *
          F (Fin.cons (clifford1Act c₀ (P 0)) Q') := by
      have heq (c' : Fin N → Clifford1) : (fun j ↦ clifford1Act (eC (c₀, c') j) (P j)) =
          Fin.cons (clifford1Act c₀ (P 0)) (fun j ↦ clifford1Act (c' j) (Fin.tail P j)) := by
        ext j; refine Fin.cases rfl (fun k ↦ rfl) j
      simp_rw [heq]
      exact sum_cliffordStringOp_act N (Fin.tail P) fun Q' ↦ F (Fin.cons (clifford1Act c₀ (P 0)) Q')
    simp_rw [hinner]
    rw [sum_clifford1Act_single (fun q₀ ↦ ∑ Q' : PauliString N,
      (twirlTransitionProb Q' (Fin.tail P) : ℂ) * F (Fin.cons q₀ Q')) (P 0)]
    rw [← Equiv.sum_comp eP, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Q' _ ↦ ?_
    rw [← mul_assoc, ← Complex.ofReal_mul, twirlTransitionProb_def, twirlTransitionProb_def,
      Fin.prod_univ_succ]
    simp [eP, Fin.tail]

private lemma trace_zeroProj_pauliStringOp_sq {N : ℕ} (Q : PauliString N) :
    (basisProj (fun _ ↦ 0) * pauliStringOp Q).trace *
      (basisProj (fun _ ↦ 0) * pauliStringOp Q).trace =
      ∏ j : Fin N, if Q j = .I ∨ Q j = .Z then (1 : ℂ) else 0 := by
  rw [trace_basisProj_mul, pauliStringOp_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by cases Q j <;> simp

/-- Exact single-layer (`L = 0`) Pauli-weight formula for `shallowTwirledNoisyEnsemble`. -/
theorem shallowTwirledNoisyEnsemble_pauliWeight_zero {N : ℕ}
    (gate : Fin 0 → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (noise : Fin 1 → List (ℝ × PauliString N)) (P : PauliString N) :
    (shallowTwirledNoisyEnsemble N 0 gate noise).pauliWeight P =
      ∑ Q : PauliString N, (twirlTransitionProb Q P : ℂ) *
        ((pauliLindbladDamping (noise 0) Q : ℂ) *
          ∏ j : Fin N, if Q j = .I ∨ Q j = .Z then (1 : ℂ) else 0) := by
  rw [(shallowTwirledNoisyEnsemble N 0 gate noise).pauliWeight_eq_zero_ket
    (isBasisFlipInvariant_shallowTwirledNoisyEnsemble N 0 gate noise) P]
  simp only [shallowTwirledNoisyEnsemble_circuits, shallowTwirledNoisyEnsemble_weight,
    shallowTwirledNoisyEnsemble_postChannel, shallowTwirledNoisyEnsemble_physChannel,
    zero_add, one_mul, shallowTwirledPostUnitary_zero, shallowTwirledPhysMap_zero]
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin N → Clifford1)).symm]
  have hterm (c₀ : Fin N → Clifford1) :
      (((24 : ℝ)⁻¹ ^ N : ℝ) : ℂ) *
        ((basisProj (fun _ ↦ 0) * (cliffordStringOp c₀ * pauliStringOp P *
            (cliffordStringOp c₀)ᴴ)).trace *
          (basisProj (fun _ ↦ 0) * NormedSpace.exp (pauliLindblad (noise 0))
            (cliffordStringOp c₀ * pauliStringOp P * (cliffordStringOp c₀)ᴴ)).trace) =
      (24 : ℂ)⁻¹ ^ N * ((pauliLindbladDamping (noise 0) (fun j ↦ clifford1Act (c₀ j) (P j)) : ℂ) *
        ∏ j : Fin N, if clifford1Act (c₀ j) (P j) = .I ∨
          clifford1Act (c₀ j) (P j) = .Z then (1 : ℂ) else 0) := by
    obtain ⟨ε, hε, hconj⟩ := cliffordStringOp_conj_pauliStringOp_exists c₀ P
    have hε2 : (ε : ℂ) * (ε : ℂ) = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hsq := trace_zeroProj_pauliStringOp_sq (fun j ↦ clifford1Act (c₀ j) (P j))
    rw [hconj, map_smul, exp_pauliLindblad_eq_damping, smul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination (24 : ℂ)⁻¹ ^ N *
      (pauliLindbladDamping (noise 0) (fun j ↦ clifford1Act (c₀ j) (P j)) : ℂ) *
      ((basisProj (fun _ ↦ 0) * pauliStringOp (fun j ↦ clifford1Act (c₀ j) (P j))).trace *
        (basisProj (fun _ ↦ 0) * pauliStringOp (fun j ↦ clifford1Act (c₀ j) (P j))).trace) * hε2 +
      (24 : ℂ)⁻¹ ^ N *
      (pauliLindbladDamping (noise 0) (fun j ↦ clifford1Act (c₀ j) (P j)) : ℂ) * hsq
  simp_rw [show ∀ c₀ : Fin N → Clifford1,
      (Equiv.funUnique (Fin 1) (Fin N → Clifford1)).symm c₀ 0 = c₀ from fun _ ↦ rfl, hterm,
    ← Finset.mul_sum]
  exact sum_cliffordStringOp_act N P fun Q ↦
    (pauliLindbladDamping (noise 0) Q : ℂ) *
      ∏ j : Fin N, if Q j = .I ∨ Q j = .Z then (1 : ℂ) else 0

/-- Exact one-step transfer-matrix recursion (`L + 1`) for `shallowTwirledNoisyEnsemble`. -/
theorem shallowTwirledNoisyEnsemble_pauliWeight_succ {N L : ℕ}
    (gate : Fin (L + 1) → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (gatePerm0 : Equiv.Perm (PauliString N))
    (hperm0 : IsPauliPermGate (gate 0 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) gatePerm0)
    (noise : Fin (L + 2) → List (ℝ × PauliString N)) (P : PauliString N) :
    (shallowTwirledNoisyEnsemble N (L + 1) gate noise).pauliWeight P =
      ∑ Q : PauliString N, (twirlTransitionProb Q P : ℂ) *
        ((pauliLindbladDamping (noise 0) Q : ℂ) *
          (shallowTwirledNoisyEnsemble N L (fun l ↦ gate l.succ) (fun l ↦ noise l.succ)).pauliWeight
            (gatePerm0 Q)) := by
  let E := shallowTwirledNoisyEnsemble N (L + 1) gate noise
  let E' := shallowTwirledNoisyEnsemble N L (fun l ↦ gate l.succ) (fun l ↦ noise l.succ)
  have hEcirc : E.circuits = Finset.univ := shallowTwirledNoisyEnsemble_circuits _ _ _ _
  have hE'circ : E'.circuits = Finset.univ := shallowTwirledNoisyEnsemble_circuits _ _ _ _
  rw [E.pauliWeight_eq_zero_ket (isBasisFlipInvariant_shallowTwirledNoisyEnsemble _ _ _ _) P,
    hEcirc]
  let eL : (Fin N → Clifford1) × (Fin (L + 1) → Fin N → Clifford1) ≃
      (Fin (L + 2) → Fin N → Clifford1) :=
    { toFun p := Fin.cons p.1 p.2, invFun c := (c 0, fun l ↦ c l.succ),
      left_inv p := by simp, right_inv c := Fin.cons_self_tail c }
  rw [← Equiv.sum_comp eL, Fintype.sum_prod_type]
  have hinner (c₀ : Fin N → Clifford1) :
      ∑ c' : Fin (L + 1) → Fin N → Clifford1, (E.weight (eL (c₀, c')) : ℂ) *
        ((basisProj (fun _ ↦ 0) * E.postChannel (eL (c₀, c')) (pauliStringOp P)).trace *
          (basisProj (fun _ ↦ 0) * E.physChannel (eL (c₀, c')) (pauliStringOp P)).trace) =
      (24 : ℂ)⁻¹ ^ N * ((pauliLindbladDamping (noise 0) (fun j ↦ clifford1Act (c₀ j) (P j)) : ℂ) *
        E'.pauliWeight (gatePerm0 (fun j ↦ clifford1Act (c₀ j) (P j)))) := by
    let Q := fun j ↦ clifford1Act (c₀ j) (P j)
    obtain ⟨ε₁, hε₁, hc₀⟩ := cliffordStringOp_conj_pauliStringOp_exists c₀ P
    obtain ⟨ε₂, hε₂, hg₀⟩ := hperm0 Q
    have hε12 : ((ε₁ : ℂ) * (ε₂ : ℂ)) * ((ε₁ : ℂ) * (ε₂ : ℂ)) = 1 := by
      rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> norm_num
    rw [E'.pauliWeight_eq_zero_ket (isBasisFlipInvariant_shallowTwirledNoisyEnsemble _ _ _ _)
      (gatePerm0 Q), hE'circ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    have hc0 : eL (c₀, c') 0 = c₀ := rfl
    have hct : (fun l : Fin (L + 1) ↦ eL (c₀, c') l.succ) = c' := rfl
    dsimp [E, E']
    simp only [shallowTwirledNoisyEnsemble_weight, shallowTwirledNoisyEnsemble_postChannel,
      shallowTwirledNoisyEnsemble_physChannel, shallowTwirledPostUnitary_succ,
      shallowTwirledPhysMap_succ, hc0, hct, Matrix.conjTranspose_mul]
    rw [show (shallowTwirledPostUnitary (fun l ↦ gate l.succ) c' *
        (gate 0 : QMat N) * cliffordStringOp c₀) * pauliStringOp P *
        ((cliffordStringOp c₀)ᴴ * (((gate 0 : QMat N))ᴴ *
          (shallowTwirledPostUnitary (fun l ↦ gate l.succ) c')ᴴ)) =
      shallowTwirledPostUnitary (fun l ↦ gate l.succ) c' * ((gate 0 : QMat N) *
        (cliffordStringOp c₀ * pauliStringOp P * (cliffordStringOp c₀)ᴴ) * ((gate 0 : QMat N))ᴴ) *
        (shallowTwirledPostUnitary (fun l ↦ gate l.succ) c')ᴴ by simp only [Matrix.mul_assoc]]
    rw [hc₀, map_smul, exp_pauliLindblad_eq_damping]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [hg₀]
    simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, smul_smul, Matrix.trace_smul,
      smul_eq_mul]
    rw [show (L + 1 + 1) * N = N + (L + 1) * N by ring, pow_add]
    push_cast
    linear_combination (24 : ℂ)⁻¹ ^ N * (24 : ℂ)⁻¹ ^ ((L + 1) * N) *
      (pauliLindbladDamping (noise 0) Q : ℂ) *
      ((basisProj (fun _ ↦ 0) * (shallowTwirledPostUnitary (fun l ↦ gate l.succ) c' *
        pauliStringOp (gatePerm0 Q) *
        (shallowTwirledPostUnitary (fun l ↦ gate l.succ) c')ᴴ)).trace *
        (basisProj (fun _ ↦ 0) * shallowTwirledPhysMap (fun l ↦ gate l.succ) c'
          (fun l ↦ noise l.succ) (pauliStringOp (gatePerm0 Q))).trace) * hε12
  simp_rw [hinner, ← Finset.mul_sum]
  exact sum_cliffordStringOp_act N P fun Q ↦
    (pauliLindbladDamping (noise 0) Q : ℂ) * E'.pauliWeight (gatePerm0 Q)

/-- Deterministic sequence of Pauli strings `P_0, ..., P_L` along a walk trajectory
`ω : Fin L → PauliString N` given Clifford-twirl choices `ω l` and gate permutations `gatePerm`. -/
def shallowWalkPauliSeq {N L : ℕ} (P : PauliString N)
    (gatePerm : Fin L → Equiv.Perm (PauliString N)) (ω : Fin L → PauliString N) :
    Fin (L + 1) → PauliString N :=
  Fin.cases P fun i ↦ gatePerm i (ω i)

@[simp] lemma shallowWalkPauliSeq_zero {N L : ℕ} (P : PauliString N)
    (gatePerm : Fin L → Equiv.Perm (PauliString N)) (ω : Fin L → PauliString N) :
    shallowWalkPauliSeq P gatePerm ω 0 = P := by simp [shallowWalkPauliSeq]

@[simp] lemma shallowWalkPauliSeq_succ {N L : ℕ} (P : PauliString N)
    (gatePerm : Fin L → Equiv.Perm (PauliString N)) (ω : Fin L → PauliString N) (i : Fin L) :
    shallowWalkPauliSeq P gatePerm ω i.succ = gatePerm i (ω i) := by simp [shallowWalkPauliSeq]

private lemma shallowWalkPauliSeq_cons_succ {N L : ℕ} (P q₀ : PauliString N)
    (gatePerm : Fin (L + 1) → Equiv.Perm (PauliString N)) (ω' : Fin L → PauliString N)
    (m : Fin (L + 1)) :
    shallowWalkPauliSeq P gatePerm (Fin.cons q₀ ω') m.succ =
      shallowWalkPauliSeq (gatePerm 0 q₀) (fun l ↦ gatePerm l.succ) ω' m := by
  cases m using Fin.cases with
  | zero => rw [shallowWalkPauliSeq_succ, Fin.cons_zero, shallowWalkPauliSeq_zero]
  | succ k => rw [shallowWalkPauliSeq_succ, Fin.cons_succ, shallowWalkPauliSeq_succ]

/-- Markov trajectory probability `∏ i, twirlTransitionProb (ω i) P_i`. -/
noncomputable def shallowWalkTrajProb {N L : ℕ} (P : PauliString N)
    (gatePerm : Fin L → Equiv.Perm (PauliString N)) (ω : Fin L → PauliString N) : ℝ :=
  ∏ i : Fin L, twirlTransitionProb (ω i) (shallowWalkPauliSeq P gatePerm ω i.castSucc)

theorem shallowWalkTrajProb_def {N L : ℕ} (P : PauliString N)
    (gatePerm : Fin L → Equiv.Perm (PauliString N)) (ω : Fin L → PauliString N) :
    shallowWalkTrajProb P gatePerm ω =
      ∏ i : Fin L, twirlTransitionProb (ω i) (shallowWalkPauliSeq P gatePerm ω i.castSucc) := by rfl

theorem shallowWalkTrajProb_nonneg {N L : ℕ} (P : PauliString N)
    (gatePerm : Fin L → Equiv.Perm (PauliString N)) (ω : Fin L → PauliString N) :
    0 ≤ shallowWalkTrajProb P gatePerm ω :=
  Finset.prod_nonneg fun _ _ ↦ twirlTransitionProb_nonneg _ _

theorem sum_shallowWalkTrajProb : ∀ {N L : ℕ} (P : PauliString N)
    (gatePerm : Fin L → Equiv.Perm (PauliString N)),
    ∑ ω : Fin L → PauliString N, shallowWalkTrajProb P gatePerm ω = 1
  | _, 0, P, gatePerm => by simp [shallowWalkTrajProb]
  | N, L + 1, P, gatePerm => by
    let e : PauliString N × (Fin L → PauliString N) ≃ (Fin (L + 1) → PauliString N) :=
      { toFun p := Fin.cons p.1 p.2, invFun ω := (ω 0, Fin.tail ω),
        left_inv p := by simp, right_inv ω := Fin.cons_self_tail ω }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hstep (q₀ : PauliString N) (ω' : Fin L → PauliString N) :
        shallowWalkTrajProb P gatePerm (e (q₀, ω')) =
          twirlTransitionProb q₀ P *
            shallowWalkTrajProb (gatePerm 0 q₀) (fun l ↦ gatePerm l.succ) ω' := by
      simp only [shallowWalkTrajProb, Fin.prod_univ_succ, e, Equiv.coe_fn_mk, Fin.cons_zero,
        Fin.cons_succ, Fin.castSucc_zero, shallowWalkPauliSeq_zero]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Fin.succ_castSucc, shallowWalkPauliSeq_cons_succ]
    simp_rw [hstep, ← Finset.mul_sum, sum_shallowWalkTrajProb, mul_one, sum_twirlTransitionProb]

/-- **Exact multi-layer Pauli transfer-matrix theorem**: for any depth-`L` shallow twirled
circuit whose entangling layers `gate l` induce Pauli permutations `gatePerm l`, the exact
Pauli weight `ω(P)` expands as a Markov trajectory sum over `ω : Fin L → PauliString N`. -/
theorem shallowTwirledNoisyEnsemble_pauliWeight_eq_walk :
    ∀ {N L : ℕ} (gate : Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
      (gatePerm : Fin L → Equiv.Perm (PauliString N)),
      (∀ l : Fin L, IsPauliPermGate (gate l : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
        (gatePerm l)) →
      ∀ (noise : Fin (L + 1) → List (ℝ × PauliString N)) (P : PauliString N),
      (shallowTwirledNoisyEnsemble N L gate noise).pauliWeight P =
        ∑ ω : Fin L → PauliString N,
          (shallowWalkTrajProb P gatePerm ω : ℂ) *
            ((∏ i : Fin L, (pauliLindbladDamping (noise i.castSucc) (ω i) : ℂ)) *
              ∑ Q : PauliString N,
                (twirlTransitionProb Q (shallowWalkPauliSeq P gatePerm ω (Fin.last L)) : ℂ) *
                  ((pauliLindbladDamping (noise (Fin.last L)) Q : ℂ) *
                    ∏ j : Fin N, if Q j = .I ∨ Q j = .Z then (1 : ℂ) else 0))
  | N, 0, gate, gatePerm, _, noise, P => by
    rw [shallowTwirledNoisyEnsemble_pauliWeight_zero]
    simp [shallowWalkTrajProb, shallowWalkPauliSeq]
  | N, L + 1, gate, gatePerm, hperm, noise, P => by
    rw [shallowTwirledNoisyEnsemble_pauliWeight_succ gate (gatePerm 0) (hperm 0) noise P]
    simp_rw [shallowTwirledNoisyEnsemble_pauliWeight_eq_walk (fun l ↦ gate l.succ)
      (fun l ↦ gatePerm l.succ) (fun l ↦ hperm l.succ) (fun l ↦ noise l.succ)]
    let e : PauliString N × (Fin L → PauliString N) ≃ (Fin (L + 1) → PauliString N) :=
      { toFun p := Fin.cons p.1 p.2, invFun ω := (ω 0, Fin.tail ω),
        left_inv p := by simp, right_inv ω := Fin.cons_self_tail ω }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ ↦ ?_
    have hprob : shallowWalkTrajProb P gatePerm (e (q₀, ω')) =
        twirlTransitionProb q₀ P *
          shallowWalkTrajProb (gatePerm 0 q₀) (fun l ↦ gatePerm l.succ) ω' := by
      simp only [shallowWalkTrajProb, Fin.prod_univ_succ, e, Equiv.coe_fn_mk, Fin.cons_zero,
        Fin.cons_succ, Fin.castSucc_zero, shallowWalkPauliSeq_zero]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Fin.succ_castSucc, shallowWalkPauliSeq_cons_succ]
    have hlast : shallowWalkPauliSeq P gatePerm (e (q₀, ω')) (Fin.last (L + 1)) =
        shallowWalkPauliSeq (gatePerm 0 q₀) (fun l ↦ gatePerm l.succ) ω' (Fin.last L) := by
      rw [← Fin.succ_last]; exact shallowWalkPauliSeq_cons_succ P q₀ gatePerm ω' (Fin.last L)
    rw [hprob, hlast, Complex.ofReal_mul, Fin.prod_univ_succ]
    simp [e]; ring

private lemma sum_twirl_zeroProj {N : ℕ} (R : PauliString N) :
    ∑ Q : PauliString N, (twirlTransitionProb Q R : ℂ) *
      ∏ j : Fin N, (if Q j = .I ∨ Q j = .Z then (1 : ℂ) else 0) =
      (((1 / 3 : ℝ) ^ (pauliWeightCount R : ℝ) : ℝ) : ℂ) := by
  have hterm (Q : PauliString N) :
      (twirlTransitionProb Q R : ℂ) *
        ∏ j : Fin N, (if Q j = .I ∨ Q j = .Z then (1 : ℂ) else 0) =
      ∏ j : Fin N, (singleQubitTwirlTransfer (Q j) (R j) : ℂ) *
        (if Q j = .I ∨ Q j = .Z then (1 : ℂ) else 0) := by
    rw [twirlTransitionProb_def, Complex.ofReal_prod, Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (j : Fin N) (q : PauliOp) ↦
    (singleQubitTwirlTransfer q (R j) : ℂ) *
      (if q = .I ∨ q = .Z then (1 : ℂ) else 0))]
  have hsite (j : Fin N) :
      (∑ q : PauliOp, (singleQubitTwirlTransfer q (R j) : ℂ) *
        (if q = .I ∨ q = .Z then (1 : ℂ) else 0)) =
      if j ∈ pauliSupport R then (1 / 3 : ℂ) else 1 := by
    rw [sum_pauliOp']; cases hRj : R j <;> simp [hRj]
  simp_rw [hsite]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter, ← pauliWeightCount_def,
    Real.rpow_natCast]
  push_cast; rfl

/-- Exact multi-layer Pauli transfer-matrix theorem with noiseless final readout
(`noise (Fin.last L) = []`). -/
theorem shallowTwirledNoisyEnsemble_pauliWeight_eq_walk_nil_readout {N L : ℕ}
    (gate : Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
      (gatePerm l))
    (noise : Fin (L + 1) → List (ℝ × PauliString N)) (hlast : noise (Fin.last L) = [])
    (P : PauliString N) :
    (shallowTwirledNoisyEnsemble N L gate noise).pauliWeight P =
      ∑ ω : Fin L → PauliString N,
        (shallowWalkTrajProb P gatePerm ω : ℂ) *
          ((∏ i : Fin L, (pauliLindbladDamping (noise i.castSucc) (ω i) : ℂ)) *
            (((1 / 3 : ℝ) ^ (pauliWeightCount
              (shallowWalkPauliSeq P gatePerm ω (Fin.last L)) : ℝ) : ℝ) : ℂ)) := by
  rw [shallowTwirledNoisyEnsemble_pauliWeight_eq_walk gate gatePerm hperm noise P]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp_rw [hlast, pauliLindbladDamping_nil, Complex.ofReal_one, one_mul, sum_twirl_zeroProj]

/-! ### 2. Depolarizing Noise and `OptimalDepth` Sample-Complexity Bridge -/

/-- Single-qubit Pauli string supported on qubit `j` with operator `a`. -/
def singleSitePauli {N : ℕ} (j : Fin N) (a : PauliOp) : PauliString N :=
  fun i ↦ if i = j then a else .I

@[simp] lemma singleSitePauli_apply {N : ℕ} (j : Fin N) (a : PauliOp) (i : Fin N) :
    singleSitePauli j a i = if i = j then a else .I := by rfl

/-- Full $N$-qubit single-qubit depolarizing Pauli-Lindblad generator list of strength `lam`. -/
noncomputable def depolarizingNoiseTerms (N : ℕ) (lam : ℝ) : List (ℝ × PauliString N) :=
  (List.finRange N).flatMap fun j ↦
    [(lam / 4, singleSitePauli j .X), (lam / 4, singleSitePauli j .Y),
      (lam / 4, singleSitePauli j .Z)]

theorem depolarizingNoiseTerms_nonneg (N : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ t ∈ depolarizingNoiseTerms N lam, 0 ≤ t.1 := by
  intro t ht
  simp only [depolarizingNoiseTerms, List.mem_flatMap, List.mem_finRange, List.mem_cons,
    List.not_mem_nil, or_false, true_and] at ht
  rcases ht with ⟨_, rfl | rfl | rfl⟩ <;> dsimp <;> linarith

private lemma sum_map_flatMap_real {α β : Type*} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).sum = (l.map fun a ↦ ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

theorem pauliLindbladDamping_depolarizingNoiseTerms (N : ℕ) (lam : ℝ) (P : PauliString N) :
    pauliLindbladDamping (depolarizingNoiseTerms N lam) P =
      Real.exp (-lam * (pauliWeightCount P : ℝ)) := by
  rw [pauliLindbladDamping_def, sum_fin_list (depolarizingNoiseTerms N lam)
    (fun t ↦ if ¬Commute (pauliStringOp t.2) (pauliStringOp P) then t.1 else 0)]
  rw [depolarizingNoiseTerms, sum_map_flatMap_real]
  have hcomm (j : Fin N) (a : PauliOp) (ha : a ≠ .I) :
      Commute (pauliStringOp (singleSitePauli j a)) (pauliStringOp P) ↔ (P j = .I ∨ P j = a) := by
    rw [pauliStringOp_commute_iff_even]
    have hflt : (Finset.univ.filter fun k : Fin N ↦
        singleSitePauli j a k ≠ .I ∧ P k ≠ .I ∧ singleSitePauli j a k ≠ P k) =
        if P j ≠ .I ∧ P j ≠ a then {j} else ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, singleSitePauli_apply]
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte]
        split_ifs with hP
        · simp [ha, hP.1, hP.2.symm]
        · simp only [Finset.notMem_empty, iff_false]; push Not at hP ⊢
          intro _ hPk; exact (hP hPk).symm
      · simp only [hkj, ↓reduceIte, ne_eq, not_true_eq_false, false_and, false_iff]
        split_ifs <;> simp [hkj]
    rw [hflt]; split_ifs with hP
    · simp only [Finset.card_singleton, Nat.not_even_one, false_iff]
      push Not; exact hP
    · simp only [Finset.card_empty, Even.zero, true_iff]
      push Not at hP
      by_cases hPj : P j = .I
      · exact Or.inl hPj
      · exact Or.inr (hP hPj)
  have hsite (j : Fin N) :
      (([(lam / 4, singleSitePauli j .X), (lam / 4, singleSitePauli j .Y),
          (lam / 4, singleSitePauli j .Z)].map fun t ↦
          if ¬Commute (pauliStringOp t.2) (pauliStringOp P) then t.1 else 0).sum) =
        if j ∈ pauliSupport P then lam / 2 else 0 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hcomm j .X (by decide), hcomm j .Y (by decide), hcomm j .Z (by decide), mem_pauliSupport]
    cases hPj : P j <;> simp <;> ring
  rw [← List.ofFn_eq_map, Fin.sum_ofFn]
  simp_rw [hsite, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul, ← pauliWeightCount_def]
  congr 1; ring

/-- Canonical `PauliWalkEnsemble` induced by a depth-`L` shallow twirled circuit with Pauli-perm
entangling layers `gatePerm`. -/
noncomputable def shallowCircuitWalkEnsemble (N L : ℕ) (P : PauliString N)
    (gatePerm : Fin L → Equiv.Perm (PauliString N)) :
    PauliWalkEnsemble L (Fin L → PauliString N) where
  trajs := Finset.univ
  prob := shallowWalkTrajProb P gatePerm
  prob_nonneg _ _ := shallowWalkTrajProb_nonneg P gatePerm _
  prob_sum := sum_shallowWalkTrajProb P gatePerm
  stepWeight i ω := (pauliWeightCount (shallowWalkPauliSeq P gatePerm ω i) : ℝ)
  stepWeight_nonneg _ _ _ := Nat.cast_nonneg _

@[simp] lemma shallowCircuitWalkEnsemble_trajs (N L : ℕ) (P : PauliString N)
    (gatePerm : Fin L → Equiv.Perm (PauliString N)) :
    (shallowCircuitWalkEnsemble N L P gatePerm).trajs = Finset.univ := by rfl

@[simp] lemma shallowCircuitWalkEnsemble_prob (N L : ℕ) (P : PauliString N)
    (gatePerm : Fin L → Equiv.Perm (PauliString N)) (ω : Fin L → PauliString N) :
    (shallowCircuitWalkEnsemble N L P gatePerm).prob ω = shallowWalkTrajProb P gatePerm ω := by rfl

@[simp] lemma shallowCircuitWalkEnsemble_stepWeight (N L : ℕ) (P : PauliString N)
    (gatePerm : Fin L → Equiv.Perm (PauliString N)) (i : Fin (L + 1)) (ω : Fin L → PauliString N) :
    (shallowCircuitWalkEnsemble N L P gatePerm).stepWeight i ω =
      (pauliWeightCount (shallowWalkPauliSeq P gatePerm ω i) : ℝ) := by rfl

/-- Exact equality between `(shallowTwirledNoisyEnsemble N L gate (fun _ ↦ [])).pauliWeight P`
and `(shallowCircuitWalkEnsemble N L P gatePerm).noiselessPauliWeight`. -/
theorem shallowTwirled_noiselessPauliWeight_eq_walk {N L : ℕ}
    (gate : Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
      (gatePerm l))
    (P : PauliString N) :
    (shallowTwirledNoisyEnsemble N L gate (fun _ ↦ [])).pauliWeight P =
      ((shallowCircuitWalkEnsemble N L P gatePerm).noiselessPauliWeight : ℂ) := by
  rw [shallowTwirledNoisyEnsemble_pauliWeight_eq_walk_nil_readout gate gatePerm hperm _ rfl P,
    PauliWalkEnsemble.noiselessPauliWeight_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp [shallowCircuitWalkEnsemble]

/-- Exact equality between `shallowTwirledNoisyEnsemble` under pre-layer single-qubit depolarizing
noise `depNoise` and `(shallowCircuitWalkEnsemble N L P gatePerm).noisyPauliWeightPre lam`. -/
theorem shallowTwirled_noisyPauliWeight_eq_walk {N L : ℕ}
    (gate : Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
      (gatePerm l))
    (lam : ℝ) (P : PauliString N) :
    let depNoise : Fin (L + 1) → List (ℝ × PauliString N) :=
      fun l ↦ if (l : ℕ) < L then depolarizingNoiseTerms N lam else []
    (shallowTwirledNoisyEnsemble N L gate depNoise).pauliWeight P =
      ((shallowCircuitWalkEnsemble N L P gatePerm).noisyPauliWeightPre lam : ℂ) := by
  intro depNoise
  have hlast : depNoise (Fin.last L) = [] := by simp [depNoise]
  rw [shallowTwirledNoisyEnsemble_pauliWeight_eq_walk_nil_readout gate gatePerm hperm depNoise
    hlast P, PauliWalkEnsemble.noisyPauliWeightPre_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hprob : shallowWalkTrajProb P gatePerm ω = 0
  · simp [hprob, shallowCircuitWalkEnsemble]
  · have hi (i : Fin L) :
        pauliWeightCount (ω i) = pauliWeightCount (shallowWalkPauliSeq P gatePerm ω i.castSucc) :=
      pauliWeightCount_eq_of_twirlTransitionProb_ne_zero fun h0 ↦ hprob
        (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hdamp (i : Fin L) :
        pauliLindbladDamping (depNoise i.castSucc) (ω i) =
          Real.exp (-lam *
            (pauliWeightCount (shallowWalkPauliSeq P gatePerm ω i.castSucc) : ℝ)) := by
      simp [depNoise, i.isLt, pauliLindbladDamping_depolarizingNoiseTerms, hi i]
    simp_rw [hdamp, ← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.mul_sum]
    dsimp only [shallowCircuitWalkEnsemble]; push_cast; ring

/-- Unconditional positivity of noisy Pauli weights for any Pauli-permutation shallow twirled
circuit under arbitrary Pauli-Lindblad noise. -/
theorem shallowTwirledNoisyEnsemble_pauliWeight_pos {N L : ℕ}
    (gate : Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
      (gatePerm l))
    (noise : Fin (L + 1) → List (ℝ × PauliString N)) (P : PauliString N) :
    ((shallowTwirledNoisyEnsemble N L gate noise).pauliWeight P).im = 0 ∧
      0 < ((shallowTwirledNoisyEnsemble N L gate noise).pauliWeight P).re ∧
      (shallowTwirledNoisyEnsemble N L gate noise).pauliWeight P ≠ 0 := by
  let inner : PauliString N → ℝ := fun R ↦
    ∑ Q : PauliString N, twirlTransitionProb Q R *
      (pauliLindbladDamping (noise (Fin.last L)) Q *
        ∏ j : Fin N, if Q j = .I ∨ Q j = .Z then (1 : ℝ) else 0)
  have hinner_pos (R : PauliString N) : 0 < inner R := by
    let Q₀ : PauliString N := fun j ↦ if R j = .I then .I else .Z
    have hterm_pos : 0 < twirlTransitionProb Q₀ R *
        (pauliLindbladDamping (noise (Fin.last L)) Q₀ *
          ∏ j : Fin N, if Q₀ j = .I ∨ Q₀ j = .Z then (1 : ℝ) else 0) := by
      have htw : 0 < twirlTransitionProb Q₀ R := by
        rw [twirlTransitionProb_def]
        refine Finset.prod_pos fun j _ ↦ ?_
        cases hRj : R j <;> simp [Q₀, hRj, singleQubitTwirlTransfer_apply]
      have hiz : (∏ j : Fin N, if Q₀ j = .I ∨ Q₀ j = .Z then (1 : ℝ) else 0) = 1 := by
        refine Finset.prod_eq_one fun j _ ↦ ?_
        cases hRj : R j <;> simp [Q₀, hRj]
      rw [hiz, mul_one]
      exact mul_pos htw (pauliLindbladDamping_pos _ _)
    dsimp only [inner]
    refine lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun Q ↦ twirlTransitionProb Q R *
        (pauliLindbladDamping (noise (Fin.last L)) Q *
          ∏ j : Fin N, if Q j = .I ∨ Q j = .Z then (1 : ℝ) else 0))
        (fun Q _ ↦ ?_) (Finset.mem_univ Q₀))
    exact mul_nonneg (twirlTransitionProb_nonneg Q R)
      (mul_nonneg (le_of_lt (pauliLindbladDamping_pos _ _))
        (Finset.prod_nonneg fun j _ ↦ by split_ifs <;> norm_num))
  let term : (Fin L → PauliString N) → ℝ := fun ω ↦
    shallowWalkTrajProb P gatePerm ω *
      ((∏ i : Fin L, pauliLindbladDamping (noise i.castSucc) (ω i)) *
        inner (shallowWalkPauliSeq P gatePerm ω (Fin.last L)))
  have hpw : (shallowTwirledNoisyEnsemble N L gate noise).pauliWeight P =
      ((∑ ω : Fin L → PauliString N, term ω : ℝ) : ℂ) := by
    rw [shallowTwirledNoisyEnsemble_pauliWeight_eq_walk gate gatePerm hperm noise P,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [term, inner, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_sum]
    congr 2; refine Finset.sum_congr rfl fun Q _ ↦ ?_
    congr 2; refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  have hpos : 0 < ∑ ω : Fin L → PauliString N, term ω := by
    have hsum1 : ∑ ω : Fin L → PauliString N, shallowWalkTrajProb P gatePerm ω = 1 :=
      sum_shallowWalkTrajProb P gatePerm
    obtain ⟨ω₀, _, hω₀⟩ : ∃ ω₀ ∈ (Finset.univ : Finset (Fin L → PauliString N)),
        0 < shallowWalkTrajProb P gatePerm ω₀ := by
      by_contra h
      push Not at h
      have hle : ∑ ω : Fin L → PauliString N, shallowWalkTrajProb P gatePerm ω ≤ 0 :=
        Finset.sum_nonpos fun ω hω ↦ h ω hω
      linarith
    have hterm_nonneg (ω : Fin L → PauliString N) : 0 ≤ term ω :=
      mul_nonneg (shallowWalkTrajProb_nonneg P gatePerm ω)
        (mul_nonneg (Finset.prod_nonneg fun i _ ↦ le_of_lt (pauliLindbladDamping_pos _ _))
          (le_of_lt (hinner_pos _)))
    have hterm0 : 0 < term ω₀ :=
      mul_pos hω₀ (mul_pos (Finset.prod_pos fun i _ ↦ pauliLindbladDamping_pos _ _)
        (hinner_pos _))
    exact lt_of_lt_of_le hterm0
      (Finset.single_le_sum (fun ω _ ↦ hterm_nonneg ω) (Finset.mem_univ ω₀))
  rw [hpw, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, hpos, Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)⟩

/-- Exact equality between `shallowTwirledNoisyEnsemble` under post-layer single-qubit depolarizing
noise (`noise 0 = []`, `noise (l+1) = depolarizingNoiseTerms N lam`, corresponding to
$\rho' = e^{\mathcal{L}}[U \rho U^\dagger]$ at Section 3.2, `main.tex:268` and
Appendix D.1, `main.tex:807` $\sum_{i=1}^t l_i$) and
`(shallowCircuitWalkEnsemble N L P gatePerm).noisyPauliWeightPost lam`. -/
theorem shallowTwirled_noisyPauliWeightPost_eq_walk {N L : ℕ}
    (gate : Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
      (gatePerm l))
    (lam : ℝ) (P : PauliString N) :
    let depNoisePost : Fin (L + 1) → List (ℝ × PauliString N) :=
      fun l ↦ if (l : ℕ) = 0 then [] else depolarizingNoiseTerms N lam
    (shallowTwirledNoisyEnsemble N L gate depNoisePost).pauliWeight P =
      ((shallowCircuitWalkEnsemble N L P gatePerm).noisyPauliWeightPost lam : ℂ) := by
  intro depNoisePost
  rw [shallowTwirledNoisyEnsemble_pauliWeight_eq_walk gate gatePerm hperm depNoisePost P,
    PauliWalkEnsemble.noisyPauliWeightPost_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hprob : shallowWalkTrajProb P gatePerm ω = 0
  · simp [hprob, shallowCircuitWalkEnsemble]
  · cases L with
    | zero =>
      have hlast0 : depNoisePost (Fin.last 0) = [] := rfl
      simp only [hlast0, pauliLindbladDamping_nil, Complex.ofReal_one, one_mul,
        Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, mul_zero, Real.exp_zero,
        mul_one, shallowCircuitWalkEnsemble]
      rw [sum_twirl_zeroProj]; simp
    | succ L' =>
      have hi (i : Fin (L' + 1)) :
          pauliWeightCount (ω i) = pauliWeightCount (shallowWalkPauliSeq P gatePerm ω i.castSucc) :=
        pauliWeightCount_eq_of_twirlTransitionProb_ne_zero fun h0 ↦ hprob
          (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      have hlast : depNoisePost (Fin.last (L' + 1)) = depolarizingNoiseTerms N lam := by
        simp [depNoisePost]
      have hinner :
          ∑ Q : PauliString N,
            (twirlTransitionProb Q (shallowWalkPauliSeq P gatePerm ω (Fin.last (L' + 1))) : ℂ) *
              ((pauliLindbladDamping (depNoisePost (Fin.last (L' + 1))) Q : ℂ) *
                ∏ j : Fin N, if Q j = .I ∨ Q j = .Z then (1 : ℂ) else 0) =
          (Real.exp (-lam * (pauliWeightCount
              (shallowWalkPauliSeq P gatePerm ω (Fin.last (L' + 1))) : ℝ)) : ℂ) *
            (((1 / 3 : ℝ) ^ (pauliWeightCount
              (shallowWalkPauliSeq P gatePerm ω (Fin.last (L' + 1))) : ℝ) : ℝ) : ℂ) := by
        rw [hlast, ← sum_twirl_zeroProj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        by_cases hQ : twirlTransitionProb Q
            (shallowWalkPauliSeq P gatePerm ω (Fin.last (L' + 1))) = 0
        · simp [hQ]
        · have hwt := pauliWeightCount_eq_of_twirlTransitionProb_ne_zero hQ
          rw [pauliLindbladDamping_depolarizingNoiseTerms, hwt]; ring
      rw [hinner]
      have hprod :
          (∏ i : Fin (L' + 1), (pauliLindbladDamping (depNoisePost i.castSucc) (ω i) : ℂ)) *
            (Real.exp (-lam * (pauliWeightCount
              (shallowWalkPauliSeq P gatePerm ω (Fin.last (L' + 1))) : ℝ)) : ℂ) =
          (Real.exp (-lam * ∑ i : Fin (L' + 1),
            (pauliWeightCount (shallowWalkPauliSeq P gatePerm ω i.succ) : ℝ)) : ℂ) := by
        rw [Fin.prod_univ_succ]
        have h0 : depNoisePost (0 : Fin (L' + 1)).castSucc = [] := by simp [depNoisePost]
        rw [h0, pauliLindbladDamping_nil, Complex.ofReal_one, one_mul]
        have hstep (j : Fin L') :
            (pauliLindbladDamping (depNoisePost j.succ.castSucc) (ω j.succ) : ℂ) =
              (Real.exp (-lam * (pauliWeightCount
                (shallowWalkPauliSeq P gatePerm ω j.castSucc.succ) : ℝ)) : ℂ) := by
          have hne : (j.succ.castSucc : Fin (L' + 2)).val ≠ 0 := by simp
          simp only [depNoisePost, hne, ↓reduceIte, pauliLindbladDamping_depolarizingNoiseTerms,
            hi j.succ]
          rfl
        simp_rw [hstep]
        have hcast :
            (∏ j : Fin L', (Real.exp (-lam * (pauliWeightCount
                (shallowWalkPauliSeq P gatePerm ω j.castSucc.succ) : ℝ)) : ℂ)) *
              (Real.exp (-lam * (pauliWeightCount
                (shallowWalkPauliSeq P gatePerm ω (Fin.last (L' + 1))) : ℝ)) : ℂ) =
            ∏ i : Fin (L' + 1), (Real.exp (-lam * (pauliWeightCount
                (shallowWalkPauliSeq P gatePerm ω i.succ) : ℝ)) : ℂ) := by
          rw [Fin.prod_univ_castSucc]; rfl
        rw [hcast, ← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.mul_sum]
      dsimp only [shallowCircuitWalkEnsemble]
      calc (shallowWalkTrajProb P gatePerm ω : ℂ) *
            ((∏ i : Fin (L' + 1), (pauliLindbladDamping (depNoisePost i.castSucc) (ω i) : ℂ)) *
              ((Real.exp (-lam * (pauliWeightCount
                  (shallowWalkPauliSeq P gatePerm ω (Fin.last (L' + 1))) : ℝ)) : ℂ) *
                (((1 / 3 : ℝ) ^ (pauliWeightCount
                  (shallowWalkPauliSeq P gatePerm ω (Fin.last (L' + 1))) : ℝ) : ℝ) : ℂ)))
          = (shallowWalkTrajProb P gatePerm ω : ℂ) *
              (((∏ i : Fin (L' + 1), (pauliLindbladDamping (depNoisePost i.castSucc) (ω i) : ℂ)) *
                (Real.exp (-lam * (pauliWeightCount
                  (shallowWalkPauliSeq P gatePerm ω (Fin.last (L' + 1))) : ℝ)) : ℂ)) *
                (((1 / 3 : ℝ) ^ (pauliWeightCount
                  (shallowWalkPauliSeq P gatePerm ω (Fin.last (L' + 1))) : ℝ) : ℝ) : ℂ)) := by ring
        _ = _ := by rw [hprod]; push_cast; ring

/-- Direct sample-complexity upper bound $\log_3(\omega_\lambda(P)^{-1}) \le f_{|P|, \lambda}(L)$
(Section 3.1, `main.tex:231-235`; Appendix D.1,
`main.tex:811-822`) for a depth-`L` noisy shallow twirled circuit under single-qubit depolarizing
noise, requiring the light-cone growth bound only on positive-probability trajectories. -/
theorem shadowNormLog3_inv_shallowTwirled_le {N L : ℕ}
    (gate : Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
      (gatePerm l))
    {lam : ℝ} (hL : 1 ≤ L) (hlam : 0 ≤ lam) (P : PauliString N)
    (hcone : ∀ ω : Fin L → PauliString N, 0 < shallowWalkTrajProb P gatePerm ω →
      ∀ i : Fin L, (pauliWeightCount (shallowWalkPauliSeq P gatePerm ω i.castSucc) : ℝ) ≤
        (pauliWeightCount P : ℝ) + 2 * (i : ℝ))
    (hvB : (shallowCircuitWalkEnsemble N L P gatePerm).butterflyVelocity
      (pauliWeightCount P : ℝ) ≤ 1 / 2) :
    let depNoise : Fin (L + 1) → List (ℝ × PauliString N) :=
      fun l ↦ if (l : ℕ) < L then depolarizingNoiseTerms N lam else []
    Real.logb 3 ((shallowTwirledNoisyEnsemble N L gate depNoise).pauliWeight P).re⁻¹ ≤
      shadowNormLog3Bound (pauliWeightCount P : ℝ) lam (L : ℝ) := by
  intro depNoise
  rw [shallowTwirled_noisyPauliWeight_eq_walk gate gatePerm hperm lam P, Complex.ofReal_re]
  exact shadowNormLog3_inv_noisyPauliWeightPre_le (shallowCircuitWalkEnsemble N L P gatePerm)
    hL hlam (fun ω _ hpos i ↦ hcone ω hpos i) hvB

/-- Sharp squared shadow-norm bound
$\log_3(\omega_0(P) / \omega_\lambda(P)^2) \le f_{|P|, 2\lambda}(L)$
(Section 3.1, `main.tex:231-235`; Appendix D, `main.tex:767`) for a depth-`L` noisy
shallow twirled circuit under single-qubit depolarizing noise, requiring the light-cone growth
bound only on positive-probability trajectories. -/
theorem shadowNormLog3_sq_shallowTwirled_le {N L : ℕ}
    (gate : Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
      (gatePerm l))
    {lam : ℝ} (hL : 1 ≤ L) (hlam : 0 ≤ lam) (P : PauliString N)
    (hcone : ∀ ω : Fin L → PauliString N, 0 < shallowWalkTrajProb P gatePerm ω →
      ∀ i : Fin L, (pauliWeightCount (shallowWalkPauliSeq P gatePerm ω i.castSucc) : ℝ) ≤
        (pauliWeightCount P : ℝ) + 2 * (i : ℝ))
    (hvB : (shallowCircuitWalkEnsemble N L P gatePerm).butterflyVelocity
      (pauliWeightCount P : ℝ) ≤ 1 / 2) :
    let depNoise : Fin (L + 1) → List (ℝ × PauliString N) :=
      fun l ↦ if (l : ℕ) < L then depolarizingNoiseTerms N lam else []
    Real.logb 3 (((shallowTwirledNoisyEnsemble N L gate (fun _ ↦ [])).pauliWeight P).re /
        (((shallowTwirledNoisyEnsemble N L gate depNoise).pauliWeight P).re) ^ 2) ≤
      shadowNormLog3Bound (pauliWeightCount P : ℝ) (2 * lam) (L : ℝ) := by
  intro depNoise
  rw [shallowTwirled_noiselessPauliWeight_eq_walk gate gatePerm hperm P,
    shallowTwirled_noisyPauliWeight_eq_walk gate gatePerm hperm lam P,
    Complex.ofReal_re, Complex.ofReal_re]
  exact shadowNormLog3_sq_noisyPauliWeightPre_le (shallowCircuitWalkEnsemble N L P gatePerm)
    hL hlam (fun ω _ hpos i ↦ hcone ω hpos i) hvB

/-- Repaired post-layer sample-complexity upper bound
$\log_3(\omega_{\lambda,\mathrm{post}}(P)^{-1}) \le f_{|P|, \lambda}^{\mathrm{post}}(L)$
(`main.tex:807, 811, 819-820`) for a depth-`L` noisy shallow twirled circuit under post-layer
single-qubit depolarizing noise, requiring the light-cone growth bound only on
positive-probability trajectories. -/
theorem shadowNormLog3Post_inv_shallowTwirled_le {N L : ℕ}
    (gate : Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
      (gatePerm l))
    {lam : ℝ} (hL : 1 ≤ L) (hlam : 0 ≤ lam) (P : PauliString N)
    (hcone : ∀ ω : Fin L → PauliString N, 0 < shallowWalkTrajProb P gatePerm ω →
      ∀ i : Fin L, (pauliWeightCount (shallowWalkPauliSeq P gatePerm ω i.succ) : ℝ) ≤
        (pauliWeightCount P : ℝ) + 2 * ((i : ℝ) + 1))
    (hvB : (shallowCircuitWalkEnsemble N L P gatePerm).butterflyVelocity
      (pauliWeightCount P : ℝ) ≤ 1 / 2) :
    let depNoisePost : Fin (L + 1) → List (ℝ × PauliString N) :=
      fun l ↦ if (l : ℕ) = 0 then [] else depolarizingNoiseTerms N lam
    Real.logb 3 ((shallowTwirledNoisyEnsemble N L gate depNoisePost).pauliWeight P).re⁻¹ ≤
      shadowNormLog3PostBound (pauliWeightCount P : ℝ) lam (L : ℝ) := by
  intro depNoisePost
  rw [shallowTwirled_noisyPauliWeightPost_eq_walk gate gatePerm hperm lam P, Complex.ofReal_re]
  exact shadowNormLog3Post_inv_noisyPauliWeightPost_le (shallowCircuitWalkEnsemble N L P gatePerm)
    hL (Nat.cast_nonneg _) hlam (fun ω _ hpos i ↦ hcone ω hpos i) hvB

/-- Repaired post-layer squared shadow-norm bound
$\log_3(\omega_0(P) / \omega_{\lambda,\mathrm{post}}(P)^2) \le
f_{|P|, 2\lambda}^{\mathrm{post}}(L)$ (`main.tex:767, 807, 811, 819-820`) for a depth-`L` noisy
shallow twirled circuit under post-layer single-qubit depolarizing noise, requiring the light-cone
growth bound only on positive-probability trajectories. -/
theorem shadowNormLog3Post_sq_shallowTwirled_le {N L : ℕ}
    (gate : Fin L → Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
      (gatePerm l))
    {lam : ℝ} (hL : 1 ≤ L) (hlam : 0 ≤ lam) (P : PauliString N)
    (hcone : ∀ ω : Fin L → PauliString N, 0 < shallowWalkTrajProb P gatePerm ω →
      ∀ i : Fin L, (pauliWeightCount (shallowWalkPauliSeq P gatePerm ω i.succ) : ℝ) ≤
        (pauliWeightCount P : ℝ) + 2 * ((i : ℝ) + 1))
    (hvB : (shallowCircuitWalkEnsemble N L P gatePerm).butterflyVelocity
      (pauliWeightCount P : ℝ) ≤ 1 / 2) :
    let depNoisePost : Fin (L + 1) → List (ℝ × PauliString N) :=
      fun l ↦ if (l : ℕ) = 0 then [] else depolarizingNoiseTerms N lam
    Real.logb 3 (((shallowTwirledNoisyEnsemble N L gate (fun _ ↦ [])).pauliWeight P).re /
        (((shallowTwirledNoisyEnsemble N L gate depNoisePost).pauliWeight P).re) ^ 2) ≤
      shadowNormLog3PostBound (pauliWeightCount P : ℝ) (2 * lam) (L : ℝ) := by
  intro depNoisePost
  rw [shallowTwirled_noiselessPauliWeight_eq_walk gate gatePerm hperm P,
    shallowTwirled_noisyPauliWeightPost_eq_walk gate gatePerm hperm lam P,
    Complex.ofReal_re, Complex.ofReal_re]
  exact shadowNormLog3Post_sq_noisyPauliWeightPost_le (shallowCircuitWalkEnsemble N L P gatePerm)
    hL (Nat.cast_nonneg _) hlam (fun ω _ hpos i ↦ hcone ω hpos i) hvB

end Papers.arxiv_2402_17911
