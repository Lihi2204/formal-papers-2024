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

public import Papers.arxiv_2402_17911.ShallowWalkBridge

/-!
# Brickwork CNOT Layers as Pauli-Permutation Gates

Formalizes even/odd 1D brickwork CNOT layers (`evenBrickworkCNOT`, `oddBrickworkCNOT`) as
unitary Pauli-permutation gates (`isPauliPermGate_evenBrickworkCNOT`,
`isPauliPermGate_oddBrickworkCNOT`) for the 1D brickwork circuits of Section 1 / Section 4
(`main.tex:175, 179, 310`, Fig. 1) and the CNOT transfer matrix of Appendix C.2
(`main.tex:710-715`, Eq. (39)) under standard Lean axioms for `arXiv:2402.17911v2`.
-/

public section

namespace Papers.arxiv_2402_17911

open scoped BigOperators Kronecker Matrix

private abbrev QMat (N : ℕ) := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ

/-! ### 1. Brickwork CNOT Layers as Pauli-Permutation Gates -/

private def twoSplitEquiv (N : ℕ) : (Fin (N + 2) → Fin 2) ≃ (Fin 2 → Fin 2) × (Fin N → Fin 2) where
  toFun x := (![x 0, x 1], fun j ↦ x j.succ.succ)
  invFun p := Fin.cons (p.1 0) (Fin.cons (p.1 1) p.2)
  left_inv x := funext fun k ↦ by
    cases k using Fin.cases with | zero => rfl | succ k' => cases k' using Fin.cases <;> rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    refine Prod.ext (funext fun i ↦ ?_) rfl
    fin_cases i <;> rfl

private def oneSplitEquiv (N : ℕ) : (Fin (N + 1) → Fin 2) ≃ Fin 2 × (Fin N → Fin 2) where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := by rcases p with ⟨a, b⟩; simp

private noncomputable def joinTwoFront {N : ℕ}
    (A : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) (B : QMat N) : QMat (N + 2) :=
  (A ⊗ₖ B).submatrix (twoSplitEquiv N) (twoSplitEquiv N)

private noncomputable def consOneFront {N : ℕ}
    (A : Matrix (Fin 2) (Fin 2) ℂ) (B : QMat N) : QMat (N + 1) :=
  (A ⊗ₖ B).submatrix (oneSplitEquiv N) (oneSplitEquiv N)

private lemma joinTwoFront_mul {N : ℕ} (A₁ A₂ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)
    (B₁ B₂ : QMat N) :
    joinTwoFront A₁ B₁ * joinTwoFront A₂ B₂ = joinTwoFront (A₁ * A₂) (B₁ * B₂) := by
  rw [joinTwoFront, joinTwoFront, joinTwoFront, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul]

private lemma joinTwoFront_conjTranspose {N : ℕ}
    (A : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) (B : QMat N) :
    (joinTwoFront A B)ᴴ = joinTwoFront Aᴴ Bᴴ := by
  rw [joinTwoFront, joinTwoFront, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

private lemma joinTwoFront_one (N : ℕ) : joinTwoFront (1 : Matrix _ _ ℂ) (1 : QMat N) = 1 := by
  rw [joinTwoFront, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

private lemma consOneFront_mul {N : ℕ} (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ) (B₁ B₂ : QMat N) :
    consOneFront A₁ B₁ * consOneFront A₂ B₂ = consOneFront (A₁ * A₂) (B₁ * B₂) := by
  rw [consOneFront, consOneFront, consOneFront, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul]

private lemma consOneFront_conjTranspose {N : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (B : QMat N) :
    (consOneFront A B)ᴴ = consOneFront Aᴴ Bᴴ := by
  rw [consOneFront, consOneFront, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

private lemma consOneFront_one (N : ℕ) : consOneFront (1 : Matrix _ _ ℂ) (1 : QMat N) = 1 := by
  rw [consOneFront, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

private lemma pauliStringOp_joinTwo {N : ℕ} (P : PauliString (N + 2)) :
    pauliStringOp P =
      joinTwoFront (pauliStringOp ![P 0, P 1]) (pauliStringOp (fun j ↦ P j.succ.succ)) := by
  ext x y
  simp [joinTwoFront, pauliStringOp_apply, twoSplitEquiv, Fin.prod_univ_succ, mul_assoc]

private lemma pauliStringOp_consOne {N : ℕ} (P : PauliString (N + 1)) :
    pauliStringOp P = consOneFront (pauliMat (P 0)) (pauliStringOp (Fin.tail P)) := by
  ext x y; simp [consOneFront, pauliStringOp_apply, oneSplitEquiv, Fin.prod_univ_succ, Fin.tail]

/-- Even-layer 1D brickwork CNOT unitary acting on pairs `(0, 1), (2, 3), ...`. -/
noncomputable def evenBrickworkCNOT : ∀ (N : ℕ), Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ
  | 0 => 1
  | 1 => 1
  | N + 2 => joinTwoFront cnotMat (evenBrickworkCNOT N)

/-- Odd-layer 1D brickwork CNOT unitary acting on pairs `(1, 2), (3, 4), ...`. -/
noncomputable def oddBrickworkCNOT : ∀ (N : ℕ), Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ
  | 0 => 1
  | N + 1 => consOneFront 1 (evenBrickworkCNOT N)

theorem evenBrickworkCNOT_mem_unitaryGroup : ∀ (N : ℕ),
    evenBrickworkCNOT N ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ
  | 0 => Submonoid.one_mem _
  | 1 => Submonoid.one_mem _
  | N + 2 => by
    have ih := evenBrickworkCNOT_mem_unitaryGroup N
    have hU : (evenBrickworkCNOT N)ᴴ * evenBrickworkCNOT N = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp ih
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, evenBrickworkCNOT,
      joinTwoFront_conjTranspose, joinTwoFront_mul, cnotMat_properties.2.1,
      cnotMat_properties.1, hU, joinTwoFront_one]

theorem oddBrickworkCNOT_mem_unitaryGroup : ∀ (N : ℕ),
    oddBrickworkCNOT N ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ
  | 0 => Submonoid.one_mem _
  | N + 1 => by
    have hU : (evenBrickworkCNOT N)ᴴ * evenBrickworkCNOT N = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (evenBrickworkCNOT_mem_unitaryGroup N)
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, oddBrickworkCNOT,
      consOneFront_conjTranspose, consOneFront_mul, Matrix.conjTranspose_one, Matrix.one_mul, hU,
      consOneFront_one]

private def evenBrickworkPermFun : ∀ (N : ℕ), PauliString N → PauliString N
  | 0, P => P
  | 1, P => P
  | N + 2, P => Fin.cons (cnotPauliPerm ![P 0, P 1] 0)
      (Fin.cons (cnotPauliPerm ![P 0, P 1] 1) (evenBrickworkPermFun N (fun j ↦ P j.succ.succ)))

private lemma cnotPauliPerm_involutive (P : PauliString 2) :
    cnotPauliPerm (cnotPauliPerm P) = P := by
  obtain ⟨ε₁, _, h1⟩ := (cnotMat_kronecker_conj_pauliStringOp P).1
  obtain ⟨ε₂, _, h2⟩ := (cnotMat_kronecker_conj_pauliStringOp (cnotPauliPerm P)).1
  have h3 : pauliStringOp P =
      ((ε₁ : ℂ) * (ε₂ : ℂ)) • pauliStringOp (cnotPauliPerm (cnotPauliPerm P)) := by
    have hc := cnotMat_properties.1
    calc pauliStringOp P = (cnotMat * cnotMat) * pauliStringOp P * (cnotMat * cnotMat) := by
          rw [hc, Matrix.one_mul, Matrix.mul_one]
      _ = cnotMat * (cnotMat * pauliStringOp P * cnotMat) * cnotMat := by
          simp only [Matrix.mul_assoc]
      _ = (ε₁ : ℂ) • (cnotMat * pauliStringOp (cnotPauliPerm P) * cnotMat) := by
          rw [h1, Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by rw [h2, smul_smul]
  by_contra hne
  have htr := congrArg (fun M ↦ (pauliStringOp P * M).trace) h3
  simp only [Matrix.mul_smul, Matrix.trace_smul, trace_pauliStringOp_mul, ↓reduceIte,
    Ne.symm hne, smul_zero] at htr
  norm_num at htr

private lemma evenBrickworkPermFun_inv : ∀ (N : ℕ) (P : PauliString N),
    evenBrickworkPermFun N (evenBrickworkPermFun N P) = P
  | 0, _ => rfl
  | 1, _ => rfl
  | N + 2, P => by
    have hc : ![cnotPauliPerm ![P 0, P 1] 0, cnotPauliPerm ![P 0, P 1] 1] =
        cnotPauliPerm ![P 0, P 1] := by ext i; fin_cases i <;> rfl
    have hc2 : cnotPauliPerm (cnotPauliPerm ![P 0, P 1]) = ![P 0, P 1] :=
      cnotPauliPerm_involutive _
    ext k; cases k using Fin.cases with
    | zero => simp [evenBrickworkPermFun, hc, hc2]
    | succ k' => cases k' using Fin.cases with
      | zero => simp [evenBrickworkPermFun, hc, hc2]
      | succ k'' => simp [evenBrickworkPermFun, evenBrickworkPermFun_inv N]

/-- Involutory Pauli permutation induced by `evenBrickworkCNOT N`. -/
def evenBrickworkPauliPerm (N : ℕ) : Equiv.Perm (PauliString N) :=
  ⟨evenBrickworkPermFun N, evenBrickworkPermFun N,
    evenBrickworkPermFun_inv N, evenBrickworkPermFun_inv N⟩

@[simp] theorem evenBrickworkPauliPerm_zero (P : PauliString 0) :
    evenBrickworkPauliPerm 0 P = P := by rfl

@[simp] theorem evenBrickworkPauliPerm_one (P : PauliString 1) :
    evenBrickworkPauliPerm 1 P = P := by rfl

theorem evenBrickworkPauliPerm_succ_succ (N : ℕ) (P : PauliString (N + 2)) :
    evenBrickworkPauliPerm (N + 2) P =
      Fin.cons (cnotPauliPerm ![P 0, P 1] 0)
        (Fin.cons (cnotPauliPerm ![P 0, P 1] 1)
          (evenBrickworkPauliPerm N (fun j ↦ P j.succ.succ))) := by rfl

/-- Involutory Pauli permutation induced by `oddBrickworkCNOT N`. -/
def oddBrickworkPauliPerm : ∀ (N : ℕ), Equiv.Perm (PauliString N)
  | 0 => Equiv.refl _
  | N + 1 =>
    { toFun P := Fin.cons (P 0) (evenBrickworkPauliPerm N (Fin.tail P))
      invFun P := Fin.cons (P 0) ((evenBrickworkPauliPerm N).symm (Fin.tail P))
      left_inv P := by ext k; cases k using Fin.cases <;> simp [Fin.tail]
      right_inv P := by ext k; cases k using Fin.cases <;> simp [Fin.tail] }

@[simp] theorem oddBrickworkPauliPerm_zero (P : PauliString 0) :
    oddBrickworkPauliPerm 0 P = P := by rfl

theorem oddBrickworkPauliPerm_succ (N : ℕ) (P : PauliString (N + 1)) :
    oddBrickworkPauliPerm (N + 1) P =
      Fin.cons (P 0) (evenBrickworkPauliPerm N (Fin.tail P)) := by rfl

theorem isPauliPermGate_evenBrickworkCNOT : ∀ (N : ℕ),
    IsPauliPermGate (evenBrickworkCNOT N) (evenBrickworkPauliPerm N)
  | 0 => (isPauliPermGate_iff _ _).mpr fun P ↦ ⟨1, Or.inl rfl, by
      simp [evenBrickworkCNOT, evenBrickworkPauliPerm, evenBrickworkPermFun]⟩
  | 1 => (isPauliPermGate_iff _ _).mpr fun P ↦ ⟨1, Or.inl rfl, by
      simp [evenBrickworkCNOT, evenBrickworkPauliPerm, evenBrickworkPermFun]⟩
  | N + 2 => (isPauliPermGate_iff _ _).mpr fun P ↦ by
    obtain ⟨ε₁, hε₁, hc₁⟩ := (cnotMat_kronecker_conj_pauliStringOp ![P 0, P 1]).1
    obtain ⟨ε₂, hε₂, hc₂⟩ :=
      (isPauliPermGate_iff _ _).mp (isPauliPermGate_evenBrickworkCNOT N) (fun j ↦ P j.succ.succ)
    refine ⟨ε₁ * ε₂, by rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> simp, ?_⟩
    rw [evenBrickworkCNOT, joinTwoFront_conjTranspose, cnotMat_properties.2.1,
      pauliStringOp_joinTwo P, joinTwoFront_mul, joinTwoFront_mul, hc₁, hc₂]
    have hp : evenBrickworkPauliPerm (N + 2) P =
        Fin.cons (cnotPauliPerm ![P 0, P 1] 0)
          (Fin.cons (cnotPauliPerm ![P 0, P 1] 1)
            (evenBrickworkPauliPerm N (fun j ↦ P j.succ.succ))) := rfl
    rw [pauliStringOp_joinTwo (evenBrickworkPauliPerm (N + 2) P)]
    have hfront : ![evenBrickworkPauliPerm (N + 2) P 0, evenBrickworkPauliPerm (N + 2) P 1] =
        cnotPauliPerm ![P 0, P 1] := by ext i; fin_cases i <;> simp [hp]
    have hback : (fun j : Fin N ↦ evenBrickworkPauliPerm (N + 2) P j.succ.succ) =
        evenBrickworkPauliPerm N (fun j ↦ P j.succ.succ) := by ext j; simp [hp]
    rw [hfront, hback]
    ext x y
    simp only [joinTwoFront, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, smul_eq_mul, Int.cast_mul]; ring

theorem isPauliPermGate_oddBrickworkCNOT : ∀ (N : ℕ),
    IsPauliPermGate (oddBrickworkCNOT N) (oddBrickworkPauliPerm N)
  | 0 => (isPauliPermGate_iff _ _).mpr fun P ↦ ⟨1, Or.inl rfl, by
      simp [oddBrickworkCNOT, oddBrickworkPauliPerm]⟩
  | N + 1 => (isPauliPermGate_iff _ _).mpr fun P ↦ by
    obtain ⟨ε, hε, hconj⟩ :=
      (isPauliPermGate_iff _ _).mp (isPauliPermGate_evenBrickworkCNOT N) (Fin.tail P)
    refine ⟨ε, hε, ?_⟩
    rw [oddBrickworkCNOT, consOneFront_conjTranspose, Matrix.conjTranspose_one,
      pauliStringOp_consOne P, consOneFront_mul, consOneFront_mul, Matrix.one_mul, Matrix.mul_one,
      hconj, pauliStringOp_consOne (oddBrickworkPauliPerm (N + 1) P)]
    simp only [oddBrickworkPauliPerm, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons]
    ext x y; simp only [consOneFront, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, smul_eq_mul]; ring

end Papers.arxiv_2402_17911
