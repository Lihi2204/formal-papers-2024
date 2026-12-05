module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rasmussen Lolck, Laura Mančinska,
   Manaswi Paraashar, "Quantum Advantage with Faulty Oracle", arXiv:2411.04931,
   https://arxiv.org/abs/2411.04931. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04931.BooleanOracle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Bit Robust Oracles `F_f^t` and `G_f^t`

This module formalizes Section 5 (`sec:multi-bit-functions`) of David Rasmussen Lolck,
Laura Mančinska, and Manaswi Paraashar, *Quantum Advantage with Faulty Oracle*
(`arXiv:2411.04931`):

- Parallel `m`-qubit tensor products `tensorQubitsUnitary` (`⊗_{i=1}^m U_i`) and
  `tensorPairsUnitary` (`⊗_{i=1}^m V_i`).
- Multi-bit circuits `F_f^t` (`alg:robust-0-oracle-multi`, `robustMultiZeroOracleUnitary`)
  and `G_f^t` (`alg:robust-full-oracle-multi`, `robustMultiFullOracleUnitary`) built directly
  from `O_{f, 1/2}`, `⊗_i R_θ`, `⊗_i X`, and bitwise `CNOT_{S → B}`.
- Exact coordinate-wise factorization of `G_f^t` into `m` parallel correlated copies of
  `twoQubitRobustBlock` and inductive telescoping error bound (`norm_tensorPairs_sub_le`).
- Theorem 5.1 (`thm:bound-non-bool-function`, `prob_norm_robustMultiFullOracle_sub_le`),
  plus its workspace-register extension (`norm_robustMultiFullOracle_aux_sub_le_of_good`)
  used in Section 6.
-/

public section

namespace Papers.arxiv_2411_04931

open Cslib.Quantum Matrix
open scoped Kronecker

/-! ### Parallel tensor products of single-qubit and two-qubit unitaries -/

/-- Matrix of the `m`-fold tensor product `⊗_{i=1}^m A_i` acting on `Fin m → Bool`. -/
def tensorQubitsMatrix {m : ℕ} (A : Fin m → Matrix Bool Bool ℂ) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  Matrix.of fun y x => ∏ i : Fin m, A i (y i) (x i)

theorem tensorQubitsMatrix_apply {m : ℕ} (A : Fin m → Matrix Bool Bool ℂ)
    (y x : Fin m → Bool) :
    tensorQubitsMatrix A y x = ∏ i : Fin m, A i (y i) (x i) := by rfl

theorem tensorQubitsMatrix_conjTranspose {m : ℕ} (A : Fin m → Matrix Bool Bool ℂ) :
    (tensorQubitsMatrix A)ᴴ = tensorQubitsMatrix (fun i => (A i)ᴴ) := by
  ext y x
  simp only [conjTranspose_apply, tensorQubitsMatrix_apply, star_prod]

theorem tensorQubitsMatrix_mul {m : ℕ} (A B : Fin m → Matrix Bool Bool ℂ) :
    tensorQubitsMatrix A * tensorQubitsMatrix B = tensorQubitsMatrix (fun i => A i * B i) := by
  ext y x
  rw [Matrix.mul_apply, tensorQubitsMatrix_apply]
  simp only [tensorQubitsMatrix_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun (i : Fin m) (b : Bool) => A i (y i) b * B i b (x i)).symm

theorem tensorQubitsMatrix_one (m : ℕ) :
    tensorQubitsMatrix (fun _ : Fin m => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext y x
  rw [tensorQubitsMatrix_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h
    simp
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin m, y i ≠ x i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Parallel `m`-qubit tensor product `⊗_{i=1}^m U_i` as an element of `unitaryGroup`. -/
def tensorQubitsUnitary {m : ℕ} (U : Fin m → unitaryGroup Bool ℂ) :
    unitaryGroup (Fin m → Bool) ℂ :=
  ⟨tensorQubitsMatrix (fun i => (U i : Matrix Bool Bool ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, tensorQubitsMatrix_conjTranspose,
      tensorQubitsMatrix_mul]
    have h1 : (fun i : Fin m => (U i : Matrix Bool Bool ℂ) * (U i : Matrix Bool Bool ℂ)ᴴ) =
        fun _ => (1 : Matrix Bool Bool ℂ) := by
      funext i
      exact Matrix.mem_unitaryGroup_iff.mp (U i).2
    rw [h1, tensorQubitsMatrix_one]⟩

theorem coe_tensorQubitsUnitary {m : ℕ} (U : Fin m → unitaryGroup Bool ℂ) :
    (tensorQubitsUnitary U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) =
      tensorQubitsMatrix (fun i => (U i : Matrix Bool Bool ℂ)) := by rfl

theorem tensorQubitsUnitary_mul {m : ℕ} (U V : Fin m → unitaryGroup Bool ℂ) :
    tensorQubitsUnitary U * tensorQubitsUnitary V = tensorQubitsUnitary (fun i => U i * V i) := by
  apply Subtype.ext
  exact tensorQubitsMatrix_mul _ _

/-- Matrix of `m` parallel two-qubit operators `⊗_{i=1}^m V_i` acting on `(B × S)` where
`B = Fin m → Bool` and `S = Fin m → Bool`. -/
def tensorPairsMatrix {m : ℕ} (V : Fin m → Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    Matrix ((Fin m → Bool) × (Fin m → Bool)) ((Fin m → Bool) × (Fin m → Bool)) ℂ :=
  Matrix.of fun p q => ∏ i : Fin m, V i (p.1 i, p.2 i) (q.1 i, q.2 i)

theorem tensorPairsMatrix_apply {m : ℕ} (V : Fin m → Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (p q : (Fin m → Bool) × (Fin m → Bool)) :
    tensorPairsMatrix V p q = ∏ i : Fin m, V i (p.1 i, p.2 i) (q.1 i, q.2 i) := by rfl

theorem tensorPairsMatrix_conjTranspose {m : ℕ}
    (V : Fin m → Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    (tensorPairsMatrix V)ᴴ = tensorPairsMatrix (fun i => (V i)ᴴ) := by
  ext p q
  simp only [conjTranspose_apply, tensorPairsMatrix_apply, star_prod]

theorem tensorPairsMatrix_mul {m : ℕ} (A B : Fin m → Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    tensorPairsMatrix A * tensorPairsMatrix B = tensorPairsMatrix (fun i => A i * B i) := by
  ext ⟨b₁, s₁⟩ ⟨b₂, s₂⟩
  rw [Matrix.mul_apply, tensorPairsMatrix_apply]
  simp only [tensorPairsMatrix_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  let ePair : ((Fin m → Bool) × (Fin m → Bool)) ≃ (Fin m → Bool × Bool) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun k => (fun i => (k i).1, fun i => (k i).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have heq : ∑ k : (Fin m → Bool) × (Fin m → Bool),
      ∏ i : Fin m, A i (b₁ i, s₁ i) (k.1 i, k.2 i) * B i (k.1 i, k.2 i) (b₂ i, s₂ i) =
      ∑ k : Fin m → Bool × Bool,
      ∏ i : Fin m, A i (b₁ i, s₁ i) (k i) * B i (k i) (b₂ i, s₂ i) :=
    Fintype.sum_equiv ePair _ _ fun _ => rfl
  rw [heq]
  exact (Fintype.prod_sum fun (i : Fin m) (x : Bool × Bool) =>
    A i (b₁ i, s₁ i) x * B i x (b₂ i, s₂ i)).symm

theorem tensorPairsMatrix_one (m : ℕ) :
    tensorPairsMatrix (fun _ : Fin m => (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) = 1 := by
  ext ⟨b₁, s₁⟩ ⟨b₂, s₂⟩
  rw [tensorPairsMatrix_apply, Matrix.one_apply]
  by_cases h : (b₁, s₁) = (b₂, s₂)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin m, (b₁ i, s₁ i) ≠ (b₂ i, s₂ i) := by
      by_contra hall
      push Not at hall
      apply h
      ext i
      · exact (Prod.mk.inj (hall i)).1
      · exact (Prod.mk.inj (hall i)).2
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Parallel `m`-pair two-qubit tensor product `⊗_{i=1}^m V_i` in `unitaryGroup`. -/
def tensorPairsUnitary {m : ℕ} (V : Fin m → unitaryGroup (Bool × Bool) ℂ) :
    unitaryGroup ((Fin m → Bool) × (Fin m → Bool)) ℂ :=
  ⟨tensorPairsMatrix (fun i => (V i : Matrix (Bool × Bool) (Bool × Bool) ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, tensorPairsMatrix_conjTranspose,
      tensorPairsMatrix_mul]
    have h1 : (fun i : Fin m => (V i : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
        (V i : Matrix (Bool × Bool) (Bool × Bool) ℂ)ᴴ) =
        fun _ => (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) := by
      funext i
      exact Matrix.mem_unitaryGroup_iff.mp (V i).2
    rw [h1, tensorPairsMatrix_one]⟩

theorem coe_tensorPairsUnitary {m : ℕ} (V : Fin m → unitaryGroup (Bool × Bool) ℂ) :
    (tensorPairsUnitary V : Matrix ((Fin m → Bool) × (Fin m → Bool))
        ((Fin m → Bool) × (Fin m → Bool)) ℂ) =
      tensorPairsMatrix (fun i => (V i : Matrix (Bool × Bool) (Bool × Bool) ℂ)) := by rfl

theorem tensorPairsUnitary_mul {m : ℕ} (U V : Fin m → unitaryGroup (Bool × Bool) ℂ) :
    tensorPairsUnitary U * tensorPairsUnitary V = tensorPairsUnitary (fun i => U i * V i) := by
  apply Subtype.ext
  exact tensorPairsMatrix_mul _ _

/-- `I_B ⊗ (⊗_i U_i)` equals `tensorPairsUnitary (fun i => liftRightUnitary Bool (U i))`. -/
theorem one_kronecker_tensorQubits {m : ℕ} (U : Fin m → unitaryGroup Bool ℂ) :
    (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ⊗ₖ
        (tensorQubitsUnitary U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) =
      (tensorPairsUnitary (fun i => liftRightUnitary Bool (U i)) :
        Matrix ((Fin m → Bool) × (Fin m → Bool)) ((Fin m → Bool) × (Fin m → Bool)) ℂ) := by
  ext ⟨b₁, s₁⟩ ⟨b₂, s₂⟩
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply, coe_tensorQubitsUnitary,
    tensorQubitsMatrix_apply, coe_tensorPairsUnitary, tensorPairsMatrix_apply]
  by_cases hb : b₁ = b₂
  · subst hb
    simp [coe_liftRightUnitary]
  · rw [ite_eq_right hb, zero_mul]
    have hex : ∃ i : Fin m, b₁ i ≠ b₂ i := by
      by_contra hall
      push Not at hall
      exact hb (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [coe_liftRightUnitary, hi₀])

/-- Parallel multi-bit rotation `⊗_{i=1}^m R_θ` (`main.tex:933`). -/
noncomputable def multiRotUnitary (m : ℕ) (θ : ℝ) : unitaryGroup (Fin m → Bool) ℂ :=
  tensorQubitsUnitary (fun _ : Fin m => rotUnitary θ)

/-- Parallel multi-bit Pauli-X `⊗_{i=1}^m X` (`main.tex:947`). -/
def multiPauliXUnitary (m : ℕ) : unitaryGroup (Fin m → Bool) ℂ :=
  tensorQubitsUnitary (fun _ : Fin m => pauliXUnitary)

/-- Bitwise CNOT on `m`-qubit registers `(B × S)` controlled by `S` targeting `B`
(`main.tex:947-948`). -/
def multiCnotUnitary (m : ℕ) : unitaryGroup ((Fin m → Bool) × (Fin m → Bool)) ℂ :=
  tensorPairsUnitary (fun _ : Fin m => cnotBSUnitary)

/-! ### Multi-bit circuits `F_f^t` (`alg:robust-0-oracle-multi`) and `G_f^t`
(`alg:robust-full-oracle-multi`) -/

/-- Lift a unitary `U` on `κ` to `I_ι ⊗ U` on `ι × κ`. -/
def liftRightGeneralUnitary (ι : Type*) [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (U : unitaryGroup κ ℂ) :
    unitaryGroup (ι × κ) ℂ :=
  ⟨(1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix κ κ ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    have hU : (U : Matrix κ κ ℂ) * (U : Matrix κ κ ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    rw [hU, one_kronecker_one]⟩

theorem coe_liftRightGeneralUnitary (ι : Type*) [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (U : unitaryGroup κ ℂ) :
    (liftRightGeneralUnitary ι U : Matrix (ι × κ) (ι × κ) ℂ) =
      (1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix κ κ ℂ) := by rfl

/-- The `r`-step multi-bit loop `∏_{k=r-1}^0 ((I_Z ⊗ ⊗_i R_θ) · O_f^{c_k})` (`main.tex:931-933`). -/
noncomputable def multiCoinsUnitaryWithAngle {n m : ℕ}
    (f : (Fin n → Bool) → (Fin m → Bool)) (θ : ℝ) :
    {r : ℕ} → (Fin r → Bool) → unitaryGroup ((Fin n → Bool) × (Fin m → Bool)) ℂ
  | 0, _ => 1
  | _ + 1, c =>
    liftRightGeneralUnitary (Fin n → Bool) (multiRotUnitary m θ) *
      faultyMultiOracleUnitary f (c (Fin.last _)) *
      multiCoinsUnitaryWithAngle f θ (fun i => c i.castSucc)

theorem multiCoinsUnitaryWithAngle_zero {n m : ℕ}
    (f : (Fin n → Bool) → (Fin m → Bool)) (θ : ℝ) (c : Fin 0 → Bool) :
    multiCoinsUnitaryWithAngle f θ c = 1 := by rfl

theorem multiCoinsUnitaryWithAngle_succ {n m : ℕ}
    (f : (Fin n → Bool) → (Fin m → Bool)) (θ : ℝ) {r : ℕ} (c : Fin (r + 1) → Bool) :
    multiCoinsUnitaryWithAngle f θ c =
      liftRightGeneralUnitary (Fin n → Bool) (multiRotUnitary m θ) *
        faultyMultiOracleUnitary f (c (Fin.last r)) *
        multiCoinsUnitaryWithAngle f θ (fun i => c i.castSucc) := by rfl

/-- **Multi-bit circuit `F_f^t` (`alg:robust-0-oracle-multi`, `main.tex:924-937`)**:
`F_f^t(c) = (I_Z ⊗ ⊗_i R_{-π/4}) · (∏ ((I_Z ⊗ ⊗_i R_{π/(2t)}) O_f^{c_k})) ·
  (I_Z ⊗ ⊗_i R_{-π/4})`. -/
noncomputable def robustMultiZeroOracleUnitary {n m : ℕ}
    (f : (Fin n → Bool) → (Fin m → Bool)) (t : ℕ) (c : Fin t → Bool) :
    unitaryGroup ((Fin n → Bool) × (Fin m → Bool)) ℂ :=
  liftRightGeneralUnitary (Fin n → Bool) (multiRotUnitary m (-(Real.pi / 4))) *
    multiCoinsUnitaryWithAngle f (Real.pi / (2 * (t : ℝ))) c *
    liftRightGeneralUnitary (Fin n → Bool) (multiRotUnitary m (-(Real.pi / 4)))

theorem robustMultiZeroOracleUnitary_eq {n m : ℕ}
    (f : (Fin n → Bool) → (Fin m → Bool)) (t : ℕ) (c : Fin t → Bool) :
    robustMultiZeroOracleUnitary f t c =
      liftRightGeneralUnitary (Fin n → Bool) (multiRotUnitary m (-(Real.pi / 4))) *
        multiCoinsUnitaryWithAngle f (Real.pi / (2 * (t : ℝ))) c *
        liftRightGeneralUnitary (Fin n → Bool) (multiRotUnitary m (-(Real.pi / 4))) := by rfl

/-- Reindex a unitary on `(Z × S)` to act on `(Z, S)` and as identity on `B`, in `((Z × B) × S)`. -/
def embedZSUnitary {n m : ℕ} (U : unitaryGroup ((Fin n → Bool) × (Fin m → Bool)) ℂ) :
    unitaryGroup (((Fin n → Bool) × (Fin m → Bool)) × (Fin m → Bool)) ℂ :=
  ⟨Matrix.of fun p q =>
      if p.1.2 = q.1.2 then (U : Matrix _ _ ℂ) (p.1.1, p.2) (q.1.1, q.2) else 0, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext ⟨⟨z₁, b₁⟩, s₁⟩ ⟨⟨z₂, b₂⟩, s₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext s
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single b₁]
    · by_cases hb : b₁ = b₂
      · subst hb
        have hU : (U : Matrix ((Fin n → Bool) × (Fin m → Bool))
              ((Fin n → Bool) × (Fin m → Bool)) ℂ) *
            (U : Matrix ((Fin n → Bool) × (Fin m → Bool))
              ((Fin n → Bool) × (Fin m → Bool)) ℂ)ᴴ = 1 :=
          Matrix.mem_unitaryGroup_iff.mp U.2
        have hentry := congrFun (congrFun hU (z₁, s₁)) (z₂, s₂)
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
          Prod.mk.injEq] at hentry
        rw [Finset.sum_comm]
        simpa only [conjTranspose_apply, ↓reduceIte, and_true, true_and] using hentry
      · have hb' : b₂ ≠ b₁ := Ne.symm hb
        simp [hb, hb']
    · intro b _ hne
      have hne' : b₁ ≠ b := Ne.symm hne
      simp [hne']
    · intro h
      exact absurd (Finset.mem_univ b₁) h⟩

/-- Reindex a unitary on `(B × S)` to act as identity on `Z` in `((Z × B) × S)`. -/
def embedBSUnitary (n : ℕ) {m : ℕ}
    (U : unitaryGroup ((Fin m → Bool) × (Fin m → Bool)) ℂ) :
    unitaryGroup (((Fin n → Bool) × (Fin m → Bool)) × (Fin m → Bool)) ℂ :=
  ⟨Matrix.of fun p q =>
      if p.1.1 = q.1.1 then (U : Matrix _ _ ℂ) (p.1.2, p.2) (q.1.2, q.2) else 0, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext ⟨⟨z₁, b₁⟩, s₁⟩ ⟨⟨z₂, b₂⟩, s₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext s
      rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single z₁]
    · by_cases hz : z₁ = z₂
      · subst hz
        have hU : (U : Matrix ((Fin m → Bool) × (Fin m → Bool))
              ((Fin m → Bool) × (Fin m → Bool)) ℂ) *
            (U : Matrix ((Fin m → Bool) × (Fin m → Bool))
              ((Fin m → Bool) × (Fin m → Bool)) ℂ)ᴴ = 1 :=
          Matrix.mem_unitaryGroup_iff.mp U.2
        have hentry := congrFun (congrFun hU (b₁, s₁)) (b₂, s₂)
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
          Prod.mk.injEq] at hentry
        rw [Finset.sum_comm]
        simpa only [conjTranspose_apply, ↓reduceIte, true_and] using hentry
      · have hz' : z₂ ≠ z₁ := Ne.symm hz
        simp [hz, hz']
    · intro z _ hne
      have hne' : z₁ ≠ z := Ne.symm hne
      simp [hne']
    · intro h
      exact absurd (Finset.mem_univ z₁) h⟩

/-- **Multi-bit circuit `G_f^t` (`alg:robust-full-oracle-multi`, `main.tex:939-954`)**:
constructed directly from two calls to `F_f^t`, bitwise `CNOT_{S → B}`, and `⊗_{i=1}^m X` on `S`:
`G_f^t(c₁, c₂) = (I_{ZB} ⊗ X_S) · ((F_f^t(c₂))_{ZS} ⊗ I_B) · (I_{ZB} ⊗ X_S) ·
  (I_Z ⊗ CNOT_{S → B}) · ((F_f^t(c₁))_{ZS} ⊗ I_B)`. -/
noncomputable def robustMultiFullOracleUnitary {n m : ℕ}
    (f : (Fin n → Bool) → (Fin m → Bool)) (t : ℕ) (c₁ c₂ : Fin t → Bool) :
    unitaryGroup (((Fin n → Bool) × (Fin m → Bool)) × (Fin m → Bool)) ℂ :=
  let xS := liftRightGeneralUnitary ((Fin n → Bool) × (Fin m → Bool)) (multiPauliXUnitary m)
  xS *
    embedZSUnitary (robustMultiZeroOracleUnitary f t c₂) *
    xS *
    embedBSUnitary n (multiCnotUnitary m) *
    embedZSUnitary (robustMultiZeroOracleUnitary f t c₁)

/-- Circuit `G_f^t(c₁, c₂)` as a linear isometry equivalence on `((Z × B) × S)`. -/
noncomputable def robustMultiFullOracleOp {n m : ℕ}
    (f : (Fin n → Bool) → (Fin m → Bool)) (t : ℕ) (c₁ c₂ : Fin t → Bool) :
    EuclideanSpace ℂ (((Fin n → Bool) × (Fin m → Bool)) × (Fin m → Bool)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (((Fin n → Bool) × (Fin m → Bool)) × (Fin m → Bool)) :=
  unitaryEquiv (robustMultiFullOracleUnitary f t c₁ c₂)

/-! ### Exact coordinate-wise factorization of `F_f^t` and `G_f^t` -/

private theorem multiOracleMatrix_eq_zBlock {n m : ℕ}
    (f : (Fin n → Bool) → (Fin m → Bool)) (z₁ z₂ : Fin n → Bool) (s₁ s₂ : Fin m → Bool) :
    (multiOracleUnitary f : Matrix _ _ ℂ) (z₁, s₁) (z₂, s₂) =
      if z₁ = z₂ then
        (tensorQubitsUnitary (fun i : Fin m => if f z₁ i then pauliXUnitary else 1) :
          Matrix _ _ ℂ) s₁ s₂
      else 0 := by
  rw [multiOracleUnitary_apply]
  by_cases hz : z₁ = z₂
  · subst hz
    rw [ite_eq_left rfl, coe_tensorQubitsUnitary, tensorQubitsMatrix_apply]
    have hX : ∀ a b : Bool,
        (pauliXUnitary : Matrix Bool Bool ℂ) a b = if a = !b then 1 else 0 := by
      intro a b
      have h1 : (pauliXOp (ket b)).ofLp a = (pauliXUnitary : Matrix Bool Bool ℂ) a b := by
        rw [pauliXOp_eq_unitaryEquiv, unitaryEquiv_apply, mulVec, dotProduct,
          Finset.sum_eq_single b]
        · simp [ket_apply]
        · intro x _ hx; simp [ket_apply, hx]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [← h1, pauliXOp_ket, ket_apply]
    have hbit : ∀ i : Fin m,
        ((if f z₁ i then pauliXUnitary else 1 : unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ)
          (s₁ i) (s₂ i) = if s₁ i = xor (s₂ i) (f z₁ i) then 1 else 0 := fun i => by
      cases f z₁ i
      · simp [Matrix.one_apply]
      · simp [hX]
    simp only [hbit]
    by_cases hs : s₁ = bitXor s₂ (f z₁)
    · simp only [hs, and_self, ↓reduceIte]
      symm
      exact Finset.prod_eq_one fun i _ => by simp [bitXor_apply]
    · rw [ite_eq_right (fun h => hs h.2)]
      have hex : ∃ i : Fin m, s₁ i ≠ xor (s₂ i) (f z₁ i) := by
        by_contra hall
        push Not at hall
        exact hs (funext fun i => by rw [bitXor_apply]; exact hall i)
      obtain ⟨i₀, hi₀⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  · rw [ite_eq_right hz, ite_eq_right (fun h => hz h.1)]

private theorem multiCoinsUnitaryWithAngle_entry {n m : ℕ}
    (f : (Fin n → Bool) → (Fin m → Bool)) (θ : ℝ) {r : ℕ} (c : Fin r → Bool)
    (z₁ z₂ : Fin n → Bool) (s₁ s₂ : Fin m → Bool) :
    (multiCoinsUnitaryWithAngle f θ c : Matrix _ _ ℂ) (z₁, s₁) (z₂, s₂) =
      if z₁ = z₂ then
        (tensorQubitsUnitary (fun i : Fin m =>
          if f z₁ i then oneQubitCoinsUnitaryWithAngle θ c
          else rotUnitary ((r : ℝ) * θ)) : Matrix _ _ ℂ) s₁ s₂
      else 0 := by
  induction r generalizing z₁ z₂ s₁ s₂ with
  | zero =>
    simp only [multiCoinsUnitaryWithAngle, oneQubitCoinsUnitaryWithAngle_zero, Nat.cast_zero,
      zero_mul, rotUnitary_zero, ite_self, coe_tensorQubitsUnitary]
    change (1 : Matrix ((Fin n → Bool) × (Fin m → Bool))
      ((Fin n → Bool) × (Fin m → Bool)) ℂ) (z₁, s₁) (z₂, s₂) = _
    have h1 : tensorQubitsMatrix
        (fun _ : Fin m => ((1 : unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ)) = 1 :=
      tensorQubitsMatrix_one m
    rw [h1]
    by_cases hz : z₁ = z₂ <;> simp [Matrix.one_apply, hz]
  | succ r ih =>
    simp only [multiCoinsUnitaryWithAngle]
    let M₁ : Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ :=
      liftRightGeneralUnitary (Fin n → Bool) (multiRotUnitary m θ)
    let M₂ : Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ :=
      faultyMultiOracleUnitary f (c (Fin.last r))
    let M₃ : Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ :=
      multiCoinsUnitaryWithAngle f θ (fun i => c i.castSucc)
    change (M₁ * M₂ * M₃) (z₁, s₁) (z₂, s₂) = _
    -- Step 1: compute the matrix entry of `M₁ * M₂`.
    have hstep : ∀ (a b : Fin n → Bool) (u v : Fin m → Bool),
        (M₁ * M₂) (a, u) (b, v) =
        if a = b then
          (tensorQubitsUnitary (fun i : Fin m =>
            rotUnitary θ * (if c (Fin.last r) && f a i then pauliXUnitary else 1)) :
            Matrix _ _ ℂ) u v
        else 0 := by
      intro a b u v
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · have hrot : ∀ w : Fin m → Bool,
            M₁ (a, u) (a, w) = (multiRotUnitary m θ : Matrix _ _ ℂ) u w := fun w => by
          dsimp only [M₁]
          rw [coe_liftRightGeneralUnitary, Matrix.kroneckerMap_apply, Matrix.one_apply,
            ite_eq_left rfl, one_mul]
        simp only [hrot]
        cases hc : c (Fin.last r)
        · have hfo : ∀ w : Fin m → Bool,
              M₂ (a, w) (b, v) = if a = b ∧ w = v then 1 else 0 := fun w => by
            dsimp only [M₂]
            rw [hc, faultyMultiOracleUnitary_false]
            change (1 : Matrix ((Fin n → Bool) × (Fin m → Bool))
              ((Fin n → Bool) × (Fin m → Bool)) ℂ) (a, w) (b, v) = _
            simp only [Matrix.one_apply, Prod.mk.injEq]
          simp only [hfo, Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_one]
          by_cases hab : a = b
          · subst hab
            rw [ite_eq_left rfl, Finset.sum_eq_single v]
            · simp [multiRotUnitary]
            · intro w _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ v) h
          · simp [hab]
        · have hfo : ∀ w : Fin m → Bool,
              M₂ (a, w) (b, v) =
                if a = b then
                  (tensorQubitsUnitary (fun i : Fin m =>
                    if f a i then pauliXUnitary else 1) : Matrix _ _ ℂ) w v
                else 0 := fun w => by
            dsimp only [M₂]
            rw [hc, faultyMultiOracleUnitary_true]
            exact multiOracleMatrix_eq_zBlock f a b w v
          simp only [hfo, Bool.true_and]
          by_cases hab : a = b
          · subst hab
            simp only [↓reduceIte]
            rw [← Matrix.mul_apply, multiRotUnitary, coe_tensorQubitsUnitary,
              coe_tensorQubitsUnitary, tensorQubitsMatrix_mul, coe_tensorQubitsUnitary]
            rfl
          · simp [hab]
      · intro z' _ hne
        have hne' : a ≠ z' := Ne.symm hne
        dsimp only [M₁]
        simp [coe_liftRightGeneralUnitary, Matrix.kroneckerMap_apply, hne']
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hM₃ : ∀ (a b : Fin n → Bool) (u v : Fin m → Bool), M₃ (a, u) (b, v) =
        if a = b then
          (tensorQubitsUnitary (fun i : Fin m =>
            if f a i then oneQubitCoinsUnitaryWithAngle θ (fun j => c j.castSucc)
            else rotUnitary ((r : ℝ) * θ)) : Matrix _ _ ℂ) u v
        else 0 := fun a b u v => ih (fun j => c j.castSucc) a b u v
    simp only [hstep, hM₃]
    rw [Finset.sum_eq_single z₁]
    · by_cases hz : z₁ = z₂
      · subst hz
        simp only [↓reduceIte]
        rw [← Matrix.mul_apply, coe_tensorQubitsUnitary, coe_tensorQubitsUnitary,
          tensorQubitsMatrix_mul, coe_tensorQubitsUnitary]
        congr 1
        funext i
        cases hfi : f z₁ i
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_one]
          have hmul : (rotUnitary θ : Matrix Bool Bool ℂ) *
              (rotUnitary ((r : ℝ) * θ) : Matrix Bool Bool ℂ) =
              ((rotUnitary θ * rotUnitary ((r : ℝ) * θ) : unitaryGroup Bool ℂ) :
                Matrix Bool Bool ℂ) := rfl
          rw [hmul, rotUnitary_mul]
          congr 2
          push_cast
          ring
        · simp only [Bool.and_true, ↓reduceIte]
          rw [oneQubitCoinsUnitaryWithAngle_succ]
          rfl
      · simp [hz]
    · intro z' _ hne
      have hne' : z₁ ≠ z' := Ne.symm hne
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ z₁) h

private theorem robustMultiZeroOracleUnitary_entry {n m : ℕ}
    (f : (Fin n → Bool) → (Fin m → Bool)) (t : ℕ) (c : Fin t → Bool)
    (z₁ z₂ : Fin n → Bool) (s₁ s₂ : Fin m → Bool) :
    (robustMultiZeroOracleUnitary f t c : Matrix _ _ ℂ) (z₁, s₁) (z₂, s₂) =
      if z₁ = z₂ then
        (tensorQubitsUnitary (fun i : Fin m =>
          robustZeroBlock (fun z => f z i) t c z₁) : Matrix _ _ ℂ) s₁ s₂
      else 0 := by
  unfold robustMultiZeroOracleUnitary
  let L : Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ :=
    liftRightGeneralUnitary (Fin n → Bool) (multiRotUnitary m (-(Real.pi / 4)))
  let C : Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ :=
    multiCoinsUnitaryWithAngle f (Real.pi / (2 * (t : ℝ))) c
  change (L * C * L) (z₁, s₁) (z₂, s₂) = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  -- Simplify left product first
  have hleft : ∀ (a b : Fin n → Bool) (u v : Fin m → Bool),
      (L * C) (a, u) (b, v) =
      if a = b then
        (tensorQubitsUnitary (fun i : Fin m =>
          rotUnitary (-(Real.pi / 4)) *
            (if f a i then oneQubitCoinsUnitaryWithAngle (Real.pi / (2 * (t : ℝ))) c
            else rotUnitary ((t : ℝ) * (Real.pi / (2 * (t : ℝ)))))) : Matrix _ _ ℂ) u v
      else 0 := by
    intro a b u v
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · dsimp only [L, C]
      simp only [coe_liftRightGeneralUnitary, Matrix.kroneckerMap_apply, Matrix.one_apply,
        ↓reduceIte, one_mul, multiCoinsUnitaryWithAngle_entry]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        rw [← Matrix.mul_apply, multiRotUnitary, coe_tensorQubitsUnitary,
          coe_tensorQubitsUnitary, tensorQubitsMatrix_mul, coe_tensorQubitsUnitary]
        rfl
      · simp [hab]
    · intro z' _ hne
      have hne' : a ≠ z' := Ne.symm hne
      dsimp only [L]
      simp [coe_liftRightGeneralUnitary, Matrix.kroneckerMap_apply, hne']
    · intro h; exact absurd (Finset.mem_univ a) h
  simp only [hleft]
  rw [Finset.sum_eq_single z₁]
  · dsimp only [L]
    simp only [↓reduceIte, coe_liftRightGeneralUnitary, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    by_cases hz : z₁ = z₂
    · subst hz
      simp only [↓reduceIte, one_mul]
      rw [← Matrix.mul_apply, multiRotUnitary, coe_tensorQubitsUnitary,
        coe_tensorQubitsUnitary, tensorQubitsMatrix_mul, coe_tensorQubitsUnitary]
      congr 1
      funext i
      cases hfi : f z₁ i
      · rw [robustZeroBlock_eq_false (fun z => f z i) t c hfi]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rfl
      · rw [robustZeroBlock_eq_true (fun z => f z i) t c hfi]
        simp only [↓reduceIte]
        rfl
    · simp [hz]
  · intro z' _ hne
    have hne' : z₁ ≠ z' := Ne.symm hne
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ z₁) h

/-- **Exact block factorization of `G_f^t` (`main.tex:961`)**:
On each input basis state `|z⟩_Z`, the multi-bit circuit `G_f^t(c₁, c₂)` acts on `(B × S)` as
the parallel tensor product `⊗_{i=1}^m twoQubitRobustBlock t c₁ c₂ (f z i)`. -/
theorem robustMultiFullOracleUnitary_entry {n m : ℕ}
    (f : (Fin n → Bool) → (Fin m → Bool)) (t : ℕ) (c₁ c₂ : Fin t → Bool)
    (z₁ z₂ : Fin n → Bool) (b₁ b₂ s₁ s₂ : Fin m → Bool) :
    (robustMultiFullOracleUnitary f t c₁ c₂ : Matrix _ _ ℂ) ((z₁, b₁), s₁) ((z₂, b₂), s₂) =
      if z₁ = z₂ then
        (tensorPairsUnitary (fun i : Fin m => twoQubitRobustBlock t c₁ c₂ (f z₁ i)) :
          Matrix _ _ ℂ) (b₁, s₁) (b₂, s₂)
      else 0 := by
  -- Express every factor in `robustMultiFullOracleUnitary` as a z-block matrix on `(B × S)`.
  let BS := (Fin m → Bool) × (Fin m → Bool)
  let ZBS := ((Fin n → Bool) × (Fin m → Bool)) × (Fin m → Bool)
  have hmul_zblock : ∀ (A B : (Fin n → Bool) → unitaryGroup BS ℂ)
      (U V : unitaryGroup ZBS ℂ),
      (∀ (a b : Fin n → Bool) (u₁ u₂ v₁ v₂ : Fin m → Bool),
        (U : Matrix ZBS ZBS ℂ) ((a, u₁), v₁) ((b, u₂), v₂) =
          if a = b then (A a : Matrix BS BS ℂ) (u₁, v₁) (u₂, v₂) else 0) →
      (∀ (a b : Fin n → Bool) (u₁ u₂ v₁ v₂ : Fin m → Bool),
        (V : Matrix ZBS ZBS ℂ) ((a, u₁), v₁) ((b, u₂), v₂) =
          if a = b then (B a : Matrix BS BS ℂ) (u₁, v₁) (u₂, v₂) else 0) →
      ∀ (a b : Fin n → Bool) (u₁ u₂ v₁ v₂ : Fin m → Bool),
        ((U * V : unitaryGroup ZBS ℂ) : Matrix ZBS ZBS ℂ) ((a, u₁), v₁) ((b, u₂), v₂) =
        if a = b then
          ((A a * B a : unitaryGroup BS ℂ) : Matrix BS BS ℂ) (u₁, v₁) (u₂, v₂)
        else 0 := by
    intro A B U V hU hV a b u₁ u₂ v₁ v₂
    change ((U : Matrix ZBS ZBS ℂ) * (V : Matrix ZBS ZBS ℂ)) ((a, u₁), v₁) ((b, u₂), v₂) = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext s'
      rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [hU, hV]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        rw [Finset.sum_comm]
        symm
        change ((A a : Matrix BS BS ℂ) * (B a : Matrix BS BS ℂ)) (u₁, v₁) (u₂, v₂) = _
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
      · simp [hab]
    · intro z' _ hne
      have hne' : a ≠ z' := Ne.symm hne
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ a) h
  have hxS : ∀ (a b : Fin n → Bool) (u₁ u₂ v₁ v₂ : Fin m → Bool),
      (liftRightGeneralUnitary ((Fin n → Bool) × (Fin m → Bool)) (multiPauliXUnitary m) :
        Matrix ZBS ZBS ℂ) ((a, u₁), v₁) ((b, u₂), v₂) =
      if a = b then
        (tensorPairsUnitary (fun _ : Fin m => liftRightUnitary Bool pauliXUnitary) :
          Matrix BS BS ℂ) (u₁, v₁) (u₂, v₂)
      else 0 := by
    intro a b u₁ u₂ v₁ v₂
    simp only [coe_liftRightGeneralUnitary, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Prod.mk.injEq, multiPauliXUnitary, ← one_kronecker_tensorQubits]
    by_cases hab : a = b <;> by_cases hu : u₁ = u₂ <;> simp [hab, hu]
  have hF : ∀ (c : Fin t → Bool) (a b : Fin n → Bool) (u₁ u₂ v₁ v₂ : Fin m → Bool),
      (embedZSUnitary (robustMultiZeroOracleUnitary f t c) : Matrix ZBS ZBS ℂ)
        ((a, u₁), v₁) ((b, u₂), v₂) =
      if a = b then
        (tensorPairsUnitary (fun i : Fin m =>
          liftRightUnitary Bool (robustZeroBlock (fun z => f z i) t c a)) :
          Matrix BS BS ℂ) (u₁, v₁) (u₂, v₂)
      else 0 := by
    intro c a b u₁ u₂ v₁ v₂
    change (if u₁ = u₂ then
        (robustMultiZeroOracleUnitary f t c : Matrix _ _ ℂ) (a, v₁) (b, v₂) else 0) = _
    rw [robustMultiZeroOracleUnitary_entry, ← one_kronecker_tensorQubits,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hab : a = b <;> by_cases hu : u₁ = u₂ <;> simp [hab, hu]
  have hCNOT : ∀ (a b : Fin n → Bool) (u₁ u₂ v₁ v₂ : Fin m → Bool),
      (embedBSUnitary n (multiCnotUnitary m) : Matrix ZBS ZBS ℂ) ((a, u₁), v₁) ((b, u₂), v₂) =
      if a = b then (tensorPairsUnitary (fun _ : Fin m => cnotBSUnitary) :
        Matrix BS BS ℂ) (u₁, v₁) (u₂, v₂)
      else 0 := fun _ _ _ _ _ _ => rfl
  unfold robustMultiFullOracleUnitary
  dsimp only
  have h1 := hmul_zblock _ _ _ _ hxS (hF c₂)
  have h2 := hmul_zblock _ _ _ _ h1 hxS
  have h3 := hmul_zblock _ _ _ _ h2 hCNOT
  have h4 := hmul_zblock _ _ _ _ h3 (hF c₁)
  rw [h4]
  by_cases hz : z₁ = z₂
  · subst hz
    simp only [↓reduceIte]
    have hUeq : ((((tensorPairsUnitary (fun _ : Fin m => liftRightUnitary Bool pauliXUnitary) *
          tensorPairsUnitary (fun i : Fin m =>
            liftRightUnitary Bool (robustZeroBlock (fun z => f z i) t c₂ z₁))) *
          tensorPairsUnitary (fun _ : Fin m => liftRightUnitary Bool pauliXUnitary)) *
          tensorPairsUnitary (fun _ : Fin m => cnotBSUnitary)) *
          tensorPairsUnitary (fun i : Fin m =>
            liftRightUnitary Bool (robustZeroBlock (fun z => f z i) t c₁ z₁))) =
        tensorPairsUnitary (fun i : Fin m => twoQubitRobustBlock t c₁ c₂ (f z₁ i)) := by
      simp only [tensorPairsUnitary_mul]
      congr 1
      funext i
      cases hfi : f z₁ i
      · rw [twoQubitRobustBlock_false_eq,
          robustZeroBlock_eq_false (fun z => f z i) t c₁ hfi,
          robustZeroBlock_eq_false (fun z => f z i) t c₂ hfi]
      · rw [twoQubitRobustBlock_true, twoQubitRobustTrueUnitary_eq,
          robustZeroBlock_eq_oneQubitRobustZero (fun z => f z i) t c₁ hfi,
          robustZeroBlock_eq_oneQubitRobustZero (fun z => f z i) t c₂ hfi]
    exact congrFun (congrFun (congrArg Subtype.val hUeq) (b₁, s₁)) (b₂, s₂)
  · simp [hz]

theorem robustMultiFullOracleOp_apply {n m : ℕ}
    (f : (Fin n → Bool) → (Fin m → Bool)) (t : ℕ) (c₁ c₂ : Fin t → Bool)
    (Ψ : EuclideanSpace ℂ (((Fin n → Bool) × (Fin m → Bool)) × (Fin m → Bool)))
    (z : Fin n → Bool) (b s : Fin m → Bool) :
    (robustMultiFullOracleOp f t c₁ c₂ Ψ).ofLp ((z, b), s) =
      (unitaryEquiv (tensorPairsUnitary (fun i : Fin m => twoQubitRobustBlock t c₁ c₂ (f z i)))
        (WithLp.toLp 2 fun bs => Ψ.ofLp ((z, bs.1), bs.2))).ofLp (b, s) := by
  rw [robustMultiFullOracleOp, unitaryEquiv_apply, unitaryEquiv_apply]
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext s'
    rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [robustMultiFullOracleUnitary_entry]
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_comm]
    simp only [↓reduceIte, mulVec, dotProduct, Fintype.sum_prod_type]
  · intro z' _ hne
    have hne' : z ≠ z' := Ne.symm hne
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ z) h

/-! ### Inductive telescoping bound on `tensorPairsUnitary` and Theorem 5.1 -/

/-- Unified single-qubit-pair error bound for `twoQubitRobustBlock t c₁ c₂ bit` covering both
`bit = false` (error `0`) and `bit = true` (error `≤ ε * ‖ψ‖`). -/
theorem norm_twoQubitRobustBlock_sub_le {t : ℕ} (ht : 0 < t) {ε : ℝ} (hε : 0 ≤ ε)
    {c₁ c₂ : Fin t → Bool} (hc₁ : GoodCoins t (ε / 2) c₁) (hc₂ : GoodCoins t (ε / 2) c₂)
    (bit : Bool) (ψ : EuclideanSpace ℂ Bool) :
    ‖unitaryEquiv (twoQubitRobustBlock t c₁ c₂ bit) (prodState ψ (ket false)) -
      prodState (unitaryEquiv (if bit then pauliXUnitary else 1) ψ) (ket false)‖ ≤ ε * ‖ψ‖ := by
  cases bit
  · rw [twoQubitRobustBlock_false ht c₁ c₂, ite_eq_right Bool.false_ne_true, unitaryEquiv_one]
    have hzero : unitaryEquiv cnotBSUnitary (prodState ψ (ket false)) =
        prodState ψ (ket false) := by
      ext ⟨b, s⟩
      rw [unitaryEquiv_cnotBSUnitary_apply, prodState_apply, prodState_apply]
      cases s <;> simp [ket_apply]
    rw [hzero, sub_self, norm_zero]
    exact mul_nonneg hε (norm_nonneg ψ)
  · rw [twoQubitRobustBlock_true, ite_eq_left rfl, ← pauliXOp_eq_unitaryEquiv]
    exact norm_twoQubitRobustTrue_sub_le ht hc₁ hc₂ ψ

/-- Key inductive telescoping lemma: if `m` two-qubit unitaries `A_i` each approximate `B_i ⊗ I`
on `|·⟩ ⊗ |0⟩` with operator error at most `ε`, then `⊗_i A_i` approximates `(⊗_i B_i) ⊗ I` on
`|φ⟩ ⊗ |0^m⟩` with error at most `m * ε * ‖φ‖`. -/
theorem norm_tensorPairs_sub_le : ∀ {m : ℕ} (A : Fin m → unitaryGroup (Bool × Bool) ℂ)
    (B : Fin m → unitaryGroup Bool ℂ) {ε : ℝ} (_hε : 0 ≤ ε)
    (_hA : ∀ (i : Fin m) (ψ : EuclideanSpace ℂ Bool),
      ‖unitaryEquiv (A i) (prodState ψ (ket false)) -
        prodState (unitaryEquiv (B i) ψ) (ket false)‖ ≤ ε * ‖ψ‖)
    (φ : EuclideanSpace ℂ (Fin m → Bool)),
    ‖unitaryEquiv (tensorPairsUnitary A) (prodState φ (ket (zeroBits m))) -
      prodState (unitaryEquiv (tensorQubitsUnitary B) φ) (ket (zeroBits m))‖ ≤
      (m : ℝ) * ε * ‖φ‖
  | 0, A, B, ε, _, _, φ => by
    have hzero : unitaryEquiv (tensorPairsUnitary A) (prodState φ (ket (zeroBits 0))) =
        prodState (unitaryEquiv (tensorQubitsUnitary B) φ) (ket (zeroBits 0)) := by
      ext ⟨b, s⟩
      rw [unitaryEquiv_apply, prodState_apply, unitaryEquiv_apply, coe_tensorPairsUnitary,
        coe_tensorQubitsUnitary]
      simp only [mulVec, dotProduct, tensorPairsMatrix_apply, tensorQubitsMatrix_apply,
        Finset.univ_eq_empty, Finset.prod_empty, one_mul, prodState_apply]
      have hb : b = zeroBits 0 := funext fun i => Fin.elim0 i
      have hs : s = zeroBits 0 := funext fun i => Fin.elim0 i
      have hcard : ∀ x : Fin 0 → Bool, x = zeroBits 0 := fun x => funext fun i => Fin.elim0 i
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_subsingleton _ (zeroBits 0), ket_apply, hs]
    rw [hzero, sub_self, norm_zero]
    simp
  | m + 1, A, B, ε, hε, hA, φ => by
    -- Split `Fin (m + 1) → Bool` into head `b₀ : Bool` and tail `b' : Fin m → Bool`.
    let eSplit : ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) ≃
        (Bool × Bool) × ((Fin m → Bool) × (Fin m → Bool)) :=
      { toFun := fun p => ((p.1 0, p.2 0), (fun i => p.1 i.succ, fun i => p.2 i.succ))
        invFun := fun q => (Fin.cons q.1.1 q.2.1, Fin.cons q.1.2 q.2.2)
        left_inv := fun p => by
          ext i
          · exact Fin.cases rfl (fun _ => rfl) i
          · exact Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by
          simp }
    let Atail : Fin m → unitaryGroup (Bool × Bool) ℂ := fun i => A i.succ
    let Btail : Fin m → unitaryGroup Bool ℂ := fun i => B i.succ
    -- Intermediate state `mid`: apply `A 0` on slot 0 and `Btail ⊗ I` on slots `1..m`.
    -- Even better: put `Btail ⊗ I` on the tail first (`φMid`), then apply `A 0` on slot 0!
    let φMid : EuclideanSpace ℂ (Fin (m + 1) → Bool) :=
      WithLp.toLp 2 fun b =>
        (unitaryEquiv (tensorQubitsUnitary Btail)
          (WithLp.toLp 2 fun t => φ.ofLp (Fin.cons (b 0) t))).ofLp (fun i => b i.succ)
    have hφMid_norm : ‖φMid‖ = ‖φ‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      have h1 : ∑ b : Fin (m + 1) → Bool, ‖φMid.ofLp b‖ ^ 2 =
          ∑ b₀ : Bool, ∑ t : Fin m → Bool, ‖φMid.ofLp (Fin.cons b₀ t)‖ ^ 2 := by
        have h1' : ∑ b : Fin (m + 1) → Bool, ‖φMid.ofLp b‖ ^ 2 =
            ∑ q : Bool × (Fin m → Bool), ‖φMid.ofLp (Fin.cons q.1 q.2)‖ ^ 2 :=
          (Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)) _ _ fun _ => rfl).symm
        rw [h1', Fintype.sum_prod_type]
      have h2 : ∑ b : Fin (m + 1) → Bool, ‖φ.ofLp b‖ ^ 2 =
          ∑ b₀ : Bool, ∑ t : Fin m → Bool, ‖φ.ofLp (Fin.cons b₀ t)‖ ^ 2 := by
        have h2' : ∑ b : Fin (m + 1) → Bool, ‖φ.ofLp b‖ ^ 2 =
            ∑ q : Bool × (Fin m → Bool), ‖φ.ofLp (Fin.cons q.1 q.2)‖ ^ 2 :=
          (Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)) _ _ fun _ => rfl).symm
        rw [h2', Fintype.sum_prod_type]
      rw [h1, h2]
      refine Finset.sum_congr rfl fun b₀ _ => ?_
      have hslice : ∑ t : Fin m → Bool, ‖φMid.ofLp (Fin.cons b₀ t)‖ ^ 2 =
          ‖unitaryEquiv (tensorQubitsUnitary Btail)
            (WithLp.toLp 2 fun t => φ.ofLp (Fin.cons b₀ t))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        rfl
      rw [hslice, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
    -- Define the hybrid vector `midVec` applying `A 0` to slot 0 of `|φMid⟩ ⊗ |0^{m+1}⟩`.
    let midVec : EuclideanSpace ℂ ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) :=
      WithLp.toLp 2 fun p =>
        if (fun i : Fin m => p.2 i.succ) = zeroBits m then
          (unitaryEquiv (A 0)
            (prodState (WithLp.toLp 2 fun b₀ => φMid.ofLp (Fin.cons b₀ (fun i => p.1 i.succ)))
              (ket false))).ofLp (p.1 0, p.2 0)
        else 0
    -- Bound 1: `‖(A 0 ⊗ Atail)(|φ⟩ ⊗ |0^{m+1}⟩) - midVec‖ ≤ m * ε * ‖φ‖`.
    have hbound1 :
        ‖unitaryEquiv (tensorPairsUnitary A) (prodState φ (ket (zeroBits (m + 1)))) - midVec‖ ≤
          (m : ℝ) * ε * ‖φ‖ := by
      -- Map both vectors through `eSplit`: `A 0 ⊗ I` acts on the left `(Bool × Bool)` factor,
      -- and preserves norm!
      let diffTail : EuclideanSpace ℂ ((Bool × Bool) × ((Fin m → Bool) × (Fin m → Bool))) :=
        WithLp.toLp 2 fun q =>
          if q.1.2 = false then
            (unitaryEquiv (tensorPairsUnitary Atail)
                (prodState (WithLp.toLp 2 fun t => φ.ofLp (Fin.cons q.1.1 t))
                  (ket (zeroBits m))) -
              prodState (unitaryEquiv (tensorQubitsUnitary Btail)
                (WithLp.toLp 2 fun t => φ.ofLp (Fin.cons q.1.1 t)))
                (ket (zeroBits m))).ofLp q.2
          else 0
      have hfactor : ∀ p : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool),
          (unitaryEquiv (tensorPairsUnitary A) (prodState φ (ket (zeroBits (m + 1)))) -
            midVec).ofLp p =
          (unitaryEquiv (liftLeftUnitary ((Fin m → Bool) × (Fin m → Bool)) (A 0)) diffTail).ofLp
            (eSplit p) := by
        intro ⟨b, s⟩
        rw [PiLp.sub_apply, unitaryEquiv_apply, unitaryEquiv_apply, coe_tensorPairsUnitary,
          coe_liftLeftUnitary]
        -- Expand LHS `tensorPairsUnitary A` along `eSplit`
        have hLHS : ((tensorPairsMatrix fun i => (A i : Matrix _ _ ℂ)) *ᵥ
            (prodState φ (ket (zeroBits (m + 1)))).ofLp) (b, s) =
            ∑ x₀ : Bool × Bool, (A 0 : Matrix _ _ ℂ) (b 0, s 0) x₀ *
              (if x₀.2 = false then
                (unitaryEquiv (tensorPairsUnitary Atail)
                  (prodState (WithLp.toLp 2 fun t => φ.ofLp (Fin.cons x₀.1 t))
                    (ket (zeroBits m)))).ofLp (fun i => b i.succ, fun i => s i.succ)
              else 0) := by
          rw [mulVec, dotProduct]
          have hsum : ∑ p' : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool),
              tensorPairsMatrix (fun i => (A i : Matrix _ _ ℂ)) (b, s) p' *
                (prodState φ (ket (zeroBits (m + 1)))).ofLp p' =
              ∑ q : (Bool × Bool) × ((Fin m → Bool) × (Fin m → Bool)),
              tensorPairsMatrix (fun i => (A i : Matrix _ _ ℂ)) (b, s) (eSplit.symm q) *
                (prodState φ (ket (zeroBits (m + 1)))).ofLp (eSplit.symm q) :=
            Fintype.sum_equiv eSplit _ _ fun p' => by simp
          rw [hsum, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x₀ _ => ?_
          have htail_entry : ∀ q : (Fin m → Bool) × (Fin m → Bool),
              tensorPairsMatrix (fun i => (A i : Matrix _ _ ℂ)) (b, s) (eSplit.symm (x₀, q)) *
                (prodState φ (ket (zeroBits (m + 1)))).ofLp (eSplit.symm (x₀, q)) =
              (A 0 : Matrix _ _ ℂ) (b 0, s 0) x₀ *
                (if x₀.2 = false then
                  tensorPairsMatrix (fun i => (Atail i : Matrix _ _ ℂ))
                    (fun i => b i.succ, fun i => s i.succ) q *
                    (prodState (WithLp.toLp 2 fun t => φ.ofLp (Fin.cons x₀.1 t))
                      (ket (zeroBits m))).ofLp q
                else 0) := by
            intro ⟨bt, st⟩
            simp only [eSplit, Equiv.coe_fn_symm_mk, tensorPairsMatrix_apply,
              Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, prodState_apply, ket_apply,
              Atail]
            have hzero_iff : (Fin.cons x₀.2 st = zeroBits (m + 1)) ↔
                (x₀.2 = false ∧ st = zeroBits m) := by
              constructor
              · intro h
                refine ⟨by simpa using congrFun h 0,
                  funext fun i => by simpa using congrFun h i.succ⟩
              · rintro ⟨hx, hst⟩
                funext i
                refine Fin.cases ?_ ?_ i
                · simpa using hx
                · intro j; simpa using congrFun hst j
            by_cases hx : x₀.2 = false
            · rw [ite_eq_left hx]
              by_cases hst : st = zeroBits m
              · rw [ite_eq_left (hzero_iff.mpr ⟨hx, hst⟩), ite_eq_left hst]
                ring
              · rw [ite_eq_right (fun h => hst (hzero_iff.mp h).2), ite_eq_right hst]
                ring
            · rw [ite_eq_right hx, ite_eq_right (fun h => hx (hzero_iff.mp h).1)]
              ring
          simp only [htail_entry]
          rw [← Finset.mul_sum]
          by_cases hx : x₀.2 = false
          · simp only [ite_eq_left hx]
            congr 1
          · simp [hx]
        have hMID : midVec.ofLp (b, s) =
            ∑ x₀ : Bool × Bool, (A 0 : Matrix _ _ ℂ) (b 0, s 0) x₀ *
              (if x₀.2 = false then
                (prodState (unitaryEquiv (tensorQubitsUnitary Btail)
                  (WithLp.toLp 2 fun t => φ.ofLp (Fin.cons x₀.1 t)))
                  (ket (zeroBits m))).ofLp (fun i => b i.succ, fun i => s i.succ)
              else 0) := by
          change (if (fun i : Fin m => s i.succ) = zeroBits m then
              (unitaryEquiv (A 0)
                (prodState (WithLp.toLp 2 fun b₀ => φMid.ofLp (Fin.cons b₀ (fun i => b i.succ)))
                  (ket false))).ofLp (b 0, s 0) else 0) = _
          by_cases hs : (fun i : Fin m => s i.succ) = zeroBits m
          · rw [ite_eq_left hs, unitaryEquiv_apply, mulVec, dotProduct]
            refine Finset.sum_congr rfl fun ⟨b₀, s₀⟩ _ => ?_
            cases s₀ <;> simp [prodState_apply, ket_apply, hs, φMid]
          · rw [ite_eq_right hs]
            symm
            refine Finset.sum_eq_zero fun ⟨b₀, s₀⟩ _ => ?_
            cases s₀ <;> simp [prodState_apply, ket_apply, hs]
        rw [hLHS, hMID, ← Finset.sum_sub_distrib]
        rw [Matrix.kronecker_one_mulVec_apply, mulVec, dotProduct]
        refine Finset.sum_congr rfl fun x₀ _ => ?_
        rw [← mul_sub]
        congr 1
        by_cases hx : x₀.2 = false
        · simp [diffTail, hx, eSplit]
        · simp [diffTail, hx]
      have hnorm_eq :
          ‖unitaryEquiv (tensorPairsUnitary A) (prodState φ (ket (zeroBits (m + 1)))) - midVec‖ =
            ‖diffTail‖ := by
        rw [← LinearIsometryEquiv.norm_map
          (unitaryEquiv (liftLeftUnitary ((Fin m → Bool) × (Fin m → Bool)) (A 0))) diffTail]
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        simp only [hfactor]
        exact Fintype.sum_equiv eSplit _ _ fun _ => rfl
      rw [hnorm_eq]
      have hsq : ‖diffTail‖ ^ 2 ≤ ((m : ℝ) * ε) ^ 2 * ‖φ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
          Fintype.sum_prod_type]
        have hsum_φ : ∑ b : Fin (m + 1) → Bool, ‖φ.ofLp b‖ ^ 2 =
            ∑ b₀ : Bool, ∑ t : Fin m → Bool, ‖φ.ofLp (Fin.cons b₀ t)‖ ^ 2 := by
          have hφ' : ∑ b : Fin (m + 1) → Bool, ‖φ.ofLp b‖ ^ 2 =
              ∑ q : Bool × (Fin m → Bool), ‖φ.ofLp (Fin.cons q.1 q.2)‖ ^ 2 :=
            (Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)) _ _ fun _ => rfl).symm
          rw [hφ', Fintype.sum_prod_type]
        rw [hsum_φ, Finset.mul_sum]
        refine Finset.sum_le_sum fun b₀ _ => ?_
        rw [Fintype.sum_bool]
        have htrue_zero : ∑ x : (Fin m → Bool) × (Fin m → Bool),
            ‖diffTail.ofLp ((b₀, true), x)‖ ^ 2 = 0 := by
          simp [diffTail]
        rw [htrue_zero, zero_add]
        have hfalse_eq : ∑ x : (Fin m → Bool) × (Fin m → Bool),
            ‖diffTail.ofLp ((b₀, false), x)‖ ^ 2 =
            ‖unitaryEquiv (tensorPairsUnitary Atail)
                (prodState (WithLp.toLp 2 fun t => φ.ofLp (Fin.cons b₀ t)) (ket (zeroBits m))) -
              prodState (unitaryEquiv (tensorQubitsUnitary Btail)
                (WithLp.toLp 2 fun t => φ.ofLp (Fin.cons b₀ t))) (ket (zeroBits m))‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [diffTail]
        rw [hfalse_eq]
        have hih := norm_tensorPairs_sub_le Atail Btail hε (fun i => hA i.succ)
          (WithLp.toLp 2 fun t => φ.ofLp (Fin.cons b₀ t))
        have hslice_norm : ∑ t : Fin m → Bool, ‖φ.ofLp (Fin.cons b₀ t)‖ ^ 2 =
            ‖(WithLp.toLp 2 fun t => φ.ofLp (Fin.cons b₀ t) :
              EuclideanSpace ℂ (Fin m → Bool))‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
        rw [hslice_norm]
        have hnonneg : 0 ≤ (m : ℝ) * ε *
            ‖(WithLp.toLp 2 fun t => φ.ofLp (Fin.cons b₀ t) :
              EuclideanSpace ℂ (Fin m → Bool))‖ := by positivity
        nlinarith [norm_nonneg (unitaryEquiv (tensorPairsUnitary Atail)
          (prodState (WithLp.toLp 2 fun t => φ.ofLp (Fin.cons b₀ t)) (ket (zeroBits m))) -
          prodState (unitaryEquiv (tensorQubitsUnitary Btail)
            (WithLp.toLp 2 fun t => φ.ofLp (Fin.cons b₀ t))) (ket (zeroBits m)))]
      have hnonneg : 0 ≤ (m : ℝ) * ε * ‖φ‖ := by positivity
      nlinarith [norm_nonneg diffTail]
    -- Bound 2: `‖midVec - (B 0 ⊗ Btail) |φ⟩ ⊗ |0^{m+1}⟩‖ ≤ ε * ‖φ‖`.
    have hbound2 :
        ‖midVec - prodState (unitaryEquiv (tensorQubitsUnitary B) φ) (ket (zeroBits (m + 1)))‖ ≤
          ε * ‖φ‖ := by
      have hB_factor : ∀ b : Fin (m + 1) → Bool,
          (unitaryEquiv (tensorQubitsUnitary B) φ).ofLp b =
            (unitaryEquiv (B 0)
              (WithLp.toLp 2 fun b₀ => φMid.ofLp (Fin.cons b₀ (fun i => b i.succ)))).ofLp
                (b 0) := by
        intro b
        rw [unitaryEquiv_apply, unitaryEquiv_apply, coe_tensorQubitsUnitary, mulVec, dotProduct,
          mulVec, dotProduct]
        have hsum : ∑ x : Fin (m + 1) → Bool,
            tensorQubitsMatrix (fun i => (B i : Matrix Bool Bool ℂ)) b x * φ.ofLp x =
            ∑ q : Bool × (Fin m → Bool),
            tensorQubitsMatrix (fun i => (B i : Matrix Bool Bool ℂ)) b (Fin.cons q.1 q.2) *
              φ.ofLp (Fin.cons q.1 q.2) :=
          (Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)) _ _ fun _ => rfl).symm
        rw [hsum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b₀ _ => ?_
        simp only [φMid, unitaryEquiv_apply, coe_tensorQubitsUnitary, mulVec, dotProduct,
          tensorQubitsMatrix_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Btail]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      have hsq : ‖midVec -
            prodState (unitaryEquiv (tensorQubitsUnitary B) φ) (ket (zeroBits (m + 1)))‖ ^ 2 ≤
          ε ^ 2 * ‖φMid‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hsum_lhs' : ∑ p : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool),
            ‖(midVec - prodState (unitaryEquiv (tensorQubitsUnitary B) φ)
              (ket (zeroBits (m + 1)))).ofLp p‖ ^ 2 =
            ∑ bt : Fin m → Bool, ∑ st : Fin m → Bool, ∑ x₀ : Bool × Bool,
              ‖(midVec - prodState (unitaryEquiv (tensorQubitsUnitary B) φ)
                (ket (zeroBits (m + 1)))).ofLp (eSplit.symm (x₀, (bt, st)))‖ ^ 2 := by
          have h1 : ∑ p : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool),
              ‖(midVec - prodState (unitaryEquiv (tensorQubitsUnitary B) φ)
                (ket (zeroBits (m + 1)))).ofLp p‖ ^ 2 =
              ∑ q : (Bool × Bool) × ((Fin m → Bool) × (Fin m → Bool)),
                ‖(midVec - prodState (unitaryEquiv (tensorQubitsUnitary B) φ)
                  (ket (zeroBits (m + 1)))).ofLp (eSplit.symm q)‖ ^ 2 :=
            Fintype.sum_equiv eSplit _ _ fun p => by simp
          rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
          rw [Fintype.sum_prod_type]
        have hsum_rhs : ∑ b : Fin (m + 1) → Bool, ‖φMid.ofLp b‖ ^ 2 =
            ∑ bt : Fin m → Bool, ∑ b₀ : Bool, ‖φMid.ofLp (Fin.cons b₀ bt)‖ ^ 2 := by
          have h1 : ∑ b : Fin (m + 1) → Bool, ‖φMid.ofLp b‖ ^ 2 =
              ∑ q : Bool × (Fin m → Bool), ‖φMid.ofLp (Fin.cons q.1 q.2)‖ ^ 2 :=
            (Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)) _ _ fun _ => rfl).symm
          rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
        rw [hsum_lhs', hsum_rhs, Finset.mul_sum]
        refine Finset.sum_le_sum fun bt _ => ?_
        rw [Finset.sum_eq_single (zeroBits m)]
        · let ψbt : EuclideanSpace ℂ Bool := WithLp.toLp 2 fun b₀ => φMid.ofLp (Fin.cons b₀ bt)
          have hpair : ∑ x₀ : Bool × Bool,
              ‖(midVec - prodState (unitaryEquiv (tensorQubitsUnitary B) φ)
                (ket (zeroBits (m + 1)))).ofLp (eSplit.symm (x₀, (bt, zeroBits m)))‖ ^ 2 =
              ‖unitaryEquiv (A 0) (prodState ψbt (ket false)) -
                prodState (unitaryEquiv (B 0) ψbt) (ket false)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun ⟨b₀, s₀⟩ _ => ?_
            congr 2
            rw [PiLp.sub_apply, PiLp.sub_apply]
            have hmid_val : midVec.ofLp (eSplit.symm ((b₀, s₀), (bt, zeroBits m))) =
                (unitaryEquiv (A 0) (prodState ψbt (ket false))).ofLp (b₀, s₀) := by
              have hzm : (fun _ : Fin m => false) = zeroBits m :=
                funext fun i => (zeroBits_apply m i).symm
              simp [midVec, eSplit, ψbt, hzm]
            have hB_val : (prodState (unitaryEquiv (tensorQubitsUnitary B) φ)
                  (ket (zeroBits (m + 1)))).ofLp (eSplit.symm ((b₀, s₀), (bt, zeroBits m))) =
                (prodState (unitaryEquiv (B 0) ψbt) (ket false)).ofLp (b₀, s₀) := by
              simp only [eSplit, Equiv.coe_fn_symm_mk, prodState_apply, hB_factor, Fin.cons_zero,
                Fin.cons_succ, ket_apply, ψbt]
              have hiff : (Fin.cons s₀ (zeroBits m) = zeroBits (m + 1)) ↔ (s₀ = false) := by
                constructor
                · intro h; simpa using congrFun h 0
                · intro h
                  funext i
                  refine Fin.cases ?_ ?_ i
                  · simpa using h
                  · intro j; simp
              by_cases hs₀ : s₀ = false
              · rw [ite_eq_left (hiff.mpr hs₀), ite_eq_left hs₀]
              · rw [ite_eq_right (fun h => hs₀ (hiff.mp h)), ite_eq_right hs₀]
            rw [hmid_val, hB_val]
          rw [hpair]
          have hnorm_ψbt : ∑ b₀ : Bool, ‖φMid.ofLp (Fin.cons b₀ bt)‖ ^ 2 = ‖ψbt‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
          rw [hnorm_ψbt]
          have h0 := hA 0 ψbt
          have hnonneg : 0 ≤ ε * ‖ψbt‖ := mul_nonneg hε (norm_nonneg ψbt)
          nlinarith [norm_nonneg (unitaryEquiv (A 0) (prodState ψbt (ket false)) -
            prodState (unitaryEquiv (B 0) ψbt) (ket false))]
        · intro st _ hne
          refine Finset.sum_eq_zero fun ⟨b₀, s₀⟩ _ => ?_
          have hzero : (midVec - prodState (unitaryEquiv (tensorQubitsUnitary B) φ)
              (ket (zeroBits (m + 1)))).ofLp (eSplit.symm ((b₀, s₀), (bt, st))) = 0 := by
            rw [PiLp.sub_apply]
            have h1 : midVec.ofLp (eSplit.symm ((b₀, s₀), (bt, st))) = 0 := by
              simp [midVec, eSplit, hne]
            have h2 : (prodState (unitaryEquiv (tensorQubitsUnitary B) φ)
                (ket (zeroBits (m + 1)))).ofLp (eSplit.symm ((b₀, s₀), (bt, st))) = 0 := by
              simp only [eSplit, Equiv.coe_fn_symm_mk, prodState_apply, ket_apply]
              have hne' : Fin.cons s₀ st ≠ zeroBits (m + 1) := by
                intro h
                exact hne (funext fun i => by simpa using congrFun h i.succ)
              simp [hne']
            rw [h1, h2, sub_zero]
          simp [hzero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hφMid_norm] at hsq
      have hnonneg : 0 ≤ ε * ‖φ‖ := mul_nonneg hε (norm_nonneg φ)
      nlinarith [norm_nonneg (midVec -
        prodState (unitaryEquiv (tensorQubitsUnitary B) φ) (ket (zeroBits (m + 1))))]
    calc ‖unitaryEquiv (tensorPairsUnitary A) (prodState φ (ket (zeroBits (m + 1)))) -
            prodState (unitaryEquiv (tensorQubitsUnitary B) φ) (ket (zeroBits (m + 1)))‖
        = ‖(unitaryEquiv (tensorPairsUnitary A) (prodState φ (ket (zeroBits (m + 1)))) - midVec) +
            (midVec - prodState (unitaryEquiv (tensorQubitsUnitary B) φ)
              (ket (zeroBits (m + 1))))‖ := by abel_nf
      _ ≤ ‖unitaryEquiv (tensorPairsUnitary A) (prodState φ (ket (zeroBits (m + 1)))) - midVec‖ +
            ‖midVec - prodState (unitaryEquiv (tensorQubitsUnitary B) φ)
              (ket (zeroBits (m + 1)))‖ := norm_add_le _ _
      _ ≤ (m : ℝ) * ε * ‖φ‖ + ε * ‖φ‖ := add_le_add hbound1 hbound2
      _ = ((m + 1 : ℕ) : ℝ) * ε * ‖φ‖ := by push_cast; ring

/-- Lift `G_f^t` to act on `((Z × B) × T) × S` (identity on an arbitrary workspace register `T`). -/
noncomputable def robustMultiFullOracleAuxUnitary {n m : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (f : (Fin n → Bool) → (Fin m → Bool)) (t : ℕ) (c₁ c₂ : Fin t → Bool) :
    unitaryGroup ((((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool)) ℂ :=
  ⟨Matrix.of fun p q =>
      if p.1.2 = q.1.2 then
        (robustMultiFullOracleUnitary f t c₁ c₂ : Matrix _ _ ℂ) (p.1.1, p.2) (q.1.1, q.2)
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext ⟨⟨zb₁, w₁⟩, s₁⟩ ⟨⟨zb₂, w₂⟩, s₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext s
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single w₁]
    · by_cases hw : w₁ = w₂
      · subst hw
        have hU : (robustMultiFullOracleUnitary f t c₁ c₂ :
              Matrix (((Fin n → Bool) × (Fin m → Bool)) × (Fin m → Bool))
                (((Fin n → Bool) × (Fin m → Bool)) × (Fin m → Bool)) ℂ) *
            (robustMultiFullOracleUnitary f t c₁ c₂ :
              Matrix (((Fin n → Bool) × (Fin m → Bool)) × (Fin m → Bool))
                (((Fin n → Bool) × (Fin m → Bool)) × (Fin m → Bool)) ℂ)ᴴ = 1 :=
          Matrix.mem_unitaryGroup_iff.mp (robustMultiFullOracleUnitary f t c₁ c₂).2
        have hentry := congrFun (congrFun hU (zb₁, s₁)) (zb₂, s₂)
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at hentry
        simp only [Matrix.one_apply, Prod.mk.injEq] at hentry
        rw [Finset.sum_comm]
        simpa only [conjTranspose_apply, ↓reduceIte, and_true, true_and] using hentry
      · have hw' : w₂ ≠ w₁ := Ne.symm hw
        simp [hw, hw']
    · intro w _ hne
      have hne' : w₁ ≠ w := Ne.symm hne
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ w₁) h⟩

theorem robustMultiFullOracleAuxUnitary_apply {n m : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (f : (Fin n → Bool) → (Fin m → Bool)) (t : ℕ) (c₁ c₂ : Fin t → Bool)
    (p q : (((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool)) :
    (robustMultiFullOracleAuxUnitary (T := T) f t c₁ c₂ : Matrix _ _ ℂ) p q =
      if p.1.2 = q.1.2 then
        (robustMultiFullOracleUnitary f t c₁ c₂ : Matrix _ _ ℂ) (p.1.1, p.2) (q.1.1, q.2)
      else 0 := by rfl

/-- Deterministic workspace-register error bound for `G_f^t`:
whenever `0 < t` and both `c₁, c₂` satisfy `GoodCoins t (γ / (2 * m))` (with `m ≥ 1`),
for any workspace register `T` and any `|φ⟩_{ZBT}` with `‖φ‖ ≤ 1`,
`‖((G_f^t ⊗ I_T) - ((O_f ⊗ I_T) ⊗ I_S)) (|φ⟩_{ZBT} ⊗ |0^m⟩_S)‖ ≤ γ`. -/
theorem norm_robustMultiFullOracleAux_sub_le_of_good {n m : ℕ} {T : Type*}
    [Fintype T] [DecidableEq T] (f : (Fin n → Bool) → (Fin m → Bool))
    {t : ℕ} (ht : 0 < t) {γ : ℝ} (hγ : 0 ≤ γ)
    {c₁ c₂ : Fin t → Bool}
    (hc₁ : 0 < m → GoodCoins t (γ / (2 * (m : ℝ))) c₁)
    (hc₂ : 0 < m → GoodCoins t (γ / (2 * (m : ℝ))) c₂)
    {φ : EuclideanSpace ℂ (((Fin n → Bool) × (Fin m → Bool)) × T)} (hφ : ‖φ‖ ≤ 1) :
    ‖unitaryEquiv (robustMultiFullOracleAuxUnitary (T := T) f t c₁ c₂)
        (prodState φ (ket (zeroBits m))) -
      unitaryEquiv (liftLeftUnitary (Fin m → Bool) (liftLeftUnitary T (multiOracleUnitary f)))
        (prodState φ (ket (zeroBits m)))‖ ≤ γ := by
  have haux_apply : ∀ (Ψ : EuclideanSpace ℂ ((((Fin n → Bool) × (Fin m → Bool)) × T) ×
      (Fin m → Bool))) (z : Fin n → Bool) (b : Fin m → Bool) (w : T) (s : Fin m → Bool),
      (unitaryEquiv (robustMultiFullOracleAuxUnitary (T := T) f t c₁ c₂) Ψ).ofLp (((z, b), w), s) =
        (unitaryEquiv (tensorPairsUnitary (fun i : Fin m => twoQubitRobustBlock t c₁ c₂ (f z i)))
          (WithLp.toLp 2 fun bs => Ψ.ofLp (((z, bs.1), w), bs.2))).ofLp (b, s) := by
    intro Ψ z b w s
    rw [unitaryEquiv_apply, unitaryEquiv_apply]
    rw [mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext s'
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single w]
    · simp only [robustMultiFullOracleAuxUnitary_apply, ↓reduceIte]
      conv_lhs =>
        arg 2; ext s'
        rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      simp only [robustMultiFullOracleUnitary_entry]
      rw [Finset.sum_eq_single z]
      · rw [Finset.sum_comm]
        simp [mulVec, dotProduct, Fintype.sum_prod_type]
      · intro z' _ hne
        have hne' : z ≠ z' := Ne.symm hne
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ z) h
    · intro w' _ hne
      have hne' : w ≠ w' := Ne.symm hne
      simp [robustMultiFullOracleAuxUnitary_apply, hne']
    · intro h; exact absurd (Finset.mem_univ w) h
  have hideal_apply : ∀ (z : Fin n → Bool) (b : Fin m → Bool) (w : T) (s : Fin m → Bool),
      (unitaryEquiv (liftLeftUnitary (Fin m → Bool) (liftLeftUnitary T (multiOracleUnitary f)))
        (prodState φ (ket (zeroBits m)))).ofLp (((z, b), w), s) =
      (prodState (unitaryEquiv (tensorQubitsUnitary (fun i : Fin m =>
          if f z i then pauliXUnitary else 1))
        (WithLp.toLp 2 fun b' => φ.ofLp ((z, b'), w))) (ket (zeroBits m))).ofLp (b, s) := by
    intro z b w s
    rw [unitaryEquiv_liftLeftUnitary_prodState, prodState_apply, prodState_apply]
    congr 1
    rw [unitaryEquiv_apply, coe_liftLeftUnitary, Matrix.kronecker_one_mulVec_apply,
      unitaryEquiv_apply, mulVec, dotProduct, mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single z]
    · simp only [multiOracleMatrix_eq_zBlock, ↓reduceIte]
    · intro z' _ hne
      simp [multiOracleMatrix_eq_zBlock, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ z) h
  have hsq :
      ‖unitaryEquiv (robustMultiFullOracleAuxUnitary (T := T) f t c₁ c₂)
          (prodState φ (ket (zeroBits m))) -
        unitaryEquiv (liftLeftUnitary (Fin m → Bool) (liftLeftUnitary T (multiOracleUnitary f)))
          (prodState φ (ket (zeroBits m)))‖ ^ 2 ≤ γ ^ 2 * ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    -- Group LHS by `(z, w)` and then `(b, s)`
    have hL : ∑ s : Fin m → Bool, ∑ zbw : ((Fin n → Bool) × (Fin m → Bool)) × T,
        ‖(unitaryEquiv (robustMultiFullOracleAuxUnitary (T := T) f t c₁ c₂)
            (prodState φ (ket (zeroBits m))) -
          unitaryEquiv (liftLeftUnitary (Fin m → Bool) (liftLeftUnitary T (multiOracleUnitary f)))
            (prodState φ (ket (zeroBits m)))).ofLp (zbw, s)‖ ^ 2 =
        ∑ w : T, ∑ z : Fin n → Bool,
          ‖unitaryEquiv (tensorPairsUnitary (fun i : Fin m =>
                twoQubitRobustBlock t c₁ c₂ (f z i)))
              (prodState (WithLp.toLp 2 fun b => φ.ofLp ((z, b), w)) (ket (zeroBits m))) -
            prodState (unitaryEquiv (tensorQubitsUnitary (fun i : Fin m =>
                if f z i then pauliXUnitary else 1))
              (WithLp.toLp 2 fun b => φ.ofLp ((z, b), w))) (ket (zeroBits m))‖ ^ 2 := by
      have h1 : ∀ s, ∑ zbw : ((Fin n → Bool) × (Fin m → Bool)) × T,
          ‖(unitaryEquiv (robustMultiFullOracleAuxUnitary (T := T) f t c₁ c₂)
              (prodState φ (ket (zeroBits m))) -
            unitaryEquiv (liftLeftUnitary (Fin m → Bool)
              (liftLeftUnitary T (multiOracleUnitary f)))
              (prodState φ (ket (zeroBits m)))).ofLp (zbw, s)‖ ^ 2 =
          ∑ w : T, ∑ z : Fin n → Bool, ∑ b : Fin m → Bool,
            ‖(unitaryEquiv (robustMultiFullOracleAuxUnitary (T := T) f t c₁ c₂)
                (prodState φ (ket (zeroBits m))) -
              unitaryEquiv (liftLeftUnitary (Fin m → Bool)
                (liftLeftUnitary T (multiOracleUnitary f)))
                (prodState φ (ket (zeroBits m)))).ofLp (((z, b), w), s)‖ ^ 2 := fun s => by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Fintype.sum_prod_type]
      simp only [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => ?_
      congr 2
      rw [PiLp.sub_apply, PiLp.sub_apply, haux_apply, hideal_apply]
      have hslice : (WithLp.toLp 2 fun bs : (Fin m → Bool) × (Fin m → Bool) =>
            (prodState φ (ket (zeroBits m))).ofLp (((z, bs.1), w), bs.2)) =
          prodState (WithLp.toLp 2 fun b => φ.ofLp ((z, b), w)) (ket (zeroBits m)) := by
        ext ⟨b', s'⟩
        simp [prodState_apply]
      rw [hslice]
    have hR : ∑ zbw : ((Fin n → Bool) × (Fin m → Bool)) × T, ‖φ.ofLp zbw‖ ^ 2 =
        ∑ w : T, ∑ z : Fin n → Bool,
          ‖(WithLp.toLp 2 fun b => φ.ofLp ((z, b), w) :
            EuclideanSpace ℂ (Fin m → Bool))‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
    rw [hL, hR, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hb := norm_tensorPairs_sub_le (m := 0)
        (fun i => twoQubitRobustBlock t c₁ c₂ (f z i))
        (fun i => if f z i then pauliXUnitary else 1) (ε := 0) le_rfl
        (fun i => Fin.elim0 i)
        (WithLp.toLp 2 fun b => φ.ofLp ((z, b), w))
      simp only [Nat.cast_zero, zero_mul] at hb
      have h0 : ‖unitaryEquiv (tensorPairsUnitary (fun i : Fin 0 =>
              twoQubitRobustBlock t c₁ c₂ (f z i)))
            (prodState (WithLp.toLp 2 fun b => φ.ofLp ((z, b), w)) (ket (zeroBits 0))) -
          prodState (unitaryEquiv (tensorQubitsUnitary (fun i : Fin 0 =>
              if f z i then pauliXUnitary else 1))
            (WithLp.toLp 2 fun b => φ.ofLp ((z, b), w))) (ket (zeroBits 0))‖ = 0 :=
        le_antisymm hb (norm_nonneg _)
      rw [h0, zero_pow (by decide : 2 ≠ 0)]
      positivity
    · have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hε0 : 0 ≤ γ / (m : ℝ) := by positivity
      have hdiv2 : (γ / (m : ℝ)) / 2 = γ / (2 * (m : ℝ)) := by ring
      have hb := norm_tensorPairs_sub_le
        (fun i : Fin m => twoQubitRobustBlock t c₁ c₂ (f z i))
        (fun i : Fin m => if f z i then pauliXUnitary else 1) hε0
        (fun i ψ => norm_twoQubitRobustBlock_sub_le ht hε0
          (hdiv2.symm ▸ hc₁ hm) (hdiv2.symm ▸ hc₂ hm) (f z i) ψ)
        (WithLp.toLp 2 fun b => φ.ofLp ((z, b), w))
      have hcancel : (m : ℝ) * (γ / (m : ℝ)) = γ := mul_div_cancel₀ γ (ne_of_gt hmR)
      rw [hcancel] at hb
      have hnonneg : 0 ≤ γ * ‖(WithLp.toLp 2 fun b => φ.ofLp ((z, b), w) :
          EuclideanSpace ℂ (Fin m → Bool))‖ := mul_nonneg hγ (norm_nonneg _)
      nlinarith [norm_nonneg (unitaryEquiv (tensorPairsUnitary (fun i : Fin m =>
            twoQubitRobustBlock t c₁ c₂ (f z i)))
          (prodState (WithLp.toLp 2 fun b => φ.ofLp ((z, b), w)) (ket (zeroBits m))) -
        prodState (unitaryEquiv (tensorQubitsUnitary (fun i : Fin m =>
            if f z i then pauliXUnitary else 1))
          (WithLp.toLp 2 fun b => φ.ofLp ((z, b), w))) (ket (zeroBits m)))]
  have hΦsq : ‖φ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg φ]
  have hle_sq : ‖unitaryEquiv (robustMultiFullOracleAuxUnitary (T := T) f t c₁ c₂)
        (prodState φ (ket (zeroBits m))) -
      unitaryEquiv (liftLeftUnitary (Fin m → Bool) (liftLeftUnitary T (multiOracleUnitary f)))
        (prodState φ (ket (zeroBits m)))‖ ^ 2 ≤ γ ^ 2 := by
    nlinarith [sq_nonneg γ]
  nlinarith [norm_nonneg (unitaryEquiv (robustMultiFullOracleAuxUnitary (T := T) f t c₁ c₂)
      (prodState φ (ket (zeroBits m))) -
    unitaryEquiv (liftLeftUnitary (Fin m → Bool) (liftLeftUnitary T (multiOracleUnitary f)))
      (prodState φ (ket (zeroBits m))))]

/-- Deterministic bound for `G_f^t` without workspace register (`T = Unit` specialization). -/
theorem norm_robustMultiFullOracle_sub_le_of_good {n m : ℕ}
    (f : (Fin n → Bool) → (Fin m → Bool)) {t : ℕ} (ht : 0 < t) {γ : ℝ} (hγ : 0 ≤ γ)
    {c₁ c₂ : Fin t → Bool}
    (hc₁ : 0 < m → GoodCoins t (γ / (2 * (m : ℝ))) c₁)
    (hc₂ : 0 < m → GoodCoins t (γ / (2 * (m : ℝ))) c₂)
    {φ : EuclideanSpace ℂ ((Fin n → Bool) × (Fin m → Bool))} (hφ : ‖φ‖ ≤ 1) :
    ‖robustMultiFullOracleOp f t c₁ c₂ (prodState φ (ket (zeroBits m))) -
      unitaryEquiv (liftLeftUnitary (Fin m → Bool) (multiOracleUnitary f))
        (prodState φ (ket (zeroBits m)))‖ ≤ γ := by
  let Φ : EuclideanSpace ℂ (((Fin n → Bool) × (Fin m → Bool)) × Unit) :=
    WithLp.toLp 2 fun p => φ.ofLp p.1
  have hΦ : ‖Φ‖ = ‖φ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    simp [Φ]
  have hmain := norm_robustMultiFullOracleAux_sub_le_of_good (T := Unit) f ht hγ hc₁ hc₂
    (hΦ ▸ hφ)
  have heq :
      ‖robustMultiFullOracleOp f t c₁ c₂ (prodState φ (ket (zeroBits m))) -
        unitaryEquiv (liftLeftUnitary (Fin m → Bool) (multiOracleUnitary f))
          (prodState φ (ket (zeroBits m)))‖ =
      ‖unitaryEquiv (robustMultiFullOracleAuxUnitary (T := Unit) f t c₁ c₂)
          (prodState Φ (ket (zeroBits m))) -
        unitaryEquiv (liftLeftUnitary (Fin m → Bool)
          (liftLeftUnitary Unit (multiOracleUnitary f)))
          (prodState Φ (ket (zeroBits m)))‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fintype.sum_prod_type]
    conv_rhs =>
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Fintype.sum_unique]
    refine Finset.sum_congr rfl fun zb _ => Finset.sum_congr rfl fun s _ => ?_
    congr 2
    rw [PiLp.sub_apply, PiLp.sub_apply, unitaryEquiv_liftLeftUnitary_prodState,
      unitaryEquiv_liftLeftUnitary_prodState, prodState_apply, prodState_apply]
    congr 1
    · rw [robustMultiFullOracleOp, unitaryEquiv_apply, unitaryEquiv_apply, mulVec, dotProduct,
        mulVec, dotProduct, Fintype.sum_prod_type]
      conv_rhs =>
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [Fintype.sum_unique]
      refine Finset.sum_congr rfl fun zb' _ => Finset.sum_congr rfl fun s' _ => ?_
      simp only [robustMultiFullOracleAuxUnitary_apply, ↓reduceIte, prodState_apply, Φ]
    · congr 1
      rw [unitaryEquiv_apply, unitaryEquiv_apply, coe_liftLeftUnitary,
        Matrix.kronecker_one_mulVec_apply]
  rw [heq]
  exact hmain

/-- **Theorem 5.1 (`thm:bound-non-bool-function`, `main.tex:956-970`)**:
Let `t ≥ 6 π² m² ln(4 δ⁻¹) / γ²` (`γ > 0`, `0 < δ ≤ 1`). Over two independent uniform coin
sequences `(c₁, c₂) ∈ {0, 1}^t × {0, 1}^t` (shared across all `m` output bits), with probability
at least `1 - δ`, simultaneously for every state `|φ⟩_{ZB}` (`‖φ‖ ≤ 1`),
`‖(G_f^t(c₁, c₂) - ((O_f)_{ZB} ⊗ I_S)) (|φ⟩_{ZB} ⊗ |0^m⟩_S)‖ ≤ γ`. -/
theorem prob_norm_robustMultiFullOracle_sub_le {n m : ℕ}
    (f : (Fin n → Bool) → (Fin m → Bool))
    {t : ℕ} {γ δ : ℝ} (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ht_bound : 6 * Real.pi ^ 2 * (m : ℝ) ^ 2 * Real.log (4 * δ⁻¹) / γ ^ 2 ≤ (t : ℝ)) :
    1 - δ ≤ ((Cslib.Probability.PMF.uniformOfFintype
        ((Fin t → Bool) × (Fin t → Bool))).toOuterMeasure
      {p : (Fin t → Bool) × (Fin t → Bool) |
        ∀ φ : EuclideanSpace ℂ ((Fin n → Bool) × (Fin m → Bool)), ‖φ‖ ≤ 1 →
          ‖robustMultiFullOracleOp f t p.1 p.2 (prodState φ (ket (zeroBits m))) -
            unitaryEquiv (liftLeftUnitary (Fin m → Bool) (multiOracleUnitary f))
              (prodState φ (ket (zeroBits m)))‖ ≤ γ}).toReal := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- When `m = 0`, the target space is a singleton, so `G_f^t = O_f ⊗ I_S` identically.
    have hall : ∀ (p : (Fin t → Bool) × (Fin t → Bool))
        (φ : EuclideanSpace ℂ ((Fin n → Bool) × (Fin 0 → Bool))), ‖φ‖ ≤ 1 →
        ‖robustMultiFullOracleOp f t p.1 p.2 (prodState φ (ket (zeroBits 0))) -
          unitaryEquiv (liftLeftUnitary (Fin 0 → Bool) (multiOracleUnitary f))
            (prodState φ (ket (zeroBits 0)))‖ ≤ γ := by
      intro p φ _
      have hzero : robustMultiFullOracleOp f t p.1 p.2 (prodState φ (ket (zeroBits 0))) =
          unitaryEquiv (liftLeftUnitary (Fin 0 → Bool) (multiOracleUnitary f))
            (prodState φ (ket (zeroBits 0))) := by
        ext ⟨⟨z, b⟩, s⟩
        rw [robustMultiFullOracleOp_apply, unitaryEquiv_liftLeftUnitary_prodState,
          prodState_apply, unitaryEquiv_apply, coe_tensorPairsUnitary, mulVec, dotProduct,
          Fintype.sum_prod_type]
        simp only [tensorPairsMatrix_apply, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
          Fintype.sum_subsingleton _ (zeroBits 0), prodState_apply, ket_apply]
        have hb : b = zeroBits 0 := funext fun i => Fin.elim0 i
        have hs : s = zeroBits 0 := funext fun i => Fin.elim0 i
        simp only [hs, ↓reduceIte, mul_one]
        rw [← multiOracleOp_eq_unitaryEquiv, multiOracleOp_apply, hb]
        have hxor : bitXor (zeroBits 0) (f z) = zeroBits 0 := funext fun i => Fin.elim0 i
        rw [hxor]
      rw [hzero, sub_self, norm_zero]
      exact le_of_lt hγ
    have huniv : {p : (Fin t → Bool) × (Fin t → Bool) |
        ∀ φ : EuclideanSpace ℂ ((Fin n → Bool) × (Fin 0 → Bool)), ‖φ‖ ≤ 1 →
          ‖robustMultiFullOracleOp f t p.1 p.2 (prodState φ (ket (zeroBits 0))) -
            unitaryEquiv (liftLeftUnitary (Fin 0 → Bool) (multiOracleUnitary f))
              (prodState φ (ket (zeroBits 0)))‖ ≤ γ} = Set.univ :=
      Set.eq_univ_of_forall hall
    have huniv1 : ((Cslib.Probability.PMF.uniformOfFintype
        ((Fin t → Bool) × (Fin t → Bool))).toOuterMeasure Set.univ).toReal = 1 := by
      have h := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (Cslib.Probability.PMF.uniformOfFintype ((Fin t → Bool) × (Fin t → Bool))) Set.univ
      simpa using h
    rw [huniv, huniv1]
    linarith
  · have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hγm : 0 < γ / (2 * (m : ℝ)) := by positivity
    have hδ2_pos : 0 < δ / 2 := by positivity
    have hδ2_le : δ / 2 ≤ 1 := by linarith
    have ht_half : (3 / 2 : ℝ) * Real.pi ^ 2 * Real.log (2 * (δ / 2)⁻¹) /
        (γ / (2 * (m : ℝ))) ^ 2 ≤ (t : ℝ) := by
      refine le_trans (le_of_eq ?_) ht_bound
      have h4 : 2 * (δ / 2)⁻¹ = 4 * δ⁻¹ := by field_simp; ring
      rw [h4]
      field_simp
      ring
    have hlog_pos : 0 < Real.log (4 * δ⁻¹) := by
      apply Real.log_pos
      have : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
      linarith
    have ht : 0 < t := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) ht_bound)
    let μ := Cslib.Probability.PMF.uniformOfFintype ((Fin t → Bool) × (Fin t → Bool))
    let E₁ : Set ((Fin t → Bool) × (Fin t → Bool)) := {p | GoodCoins t (γ / (2 * (m : ℝ))) p.1}
    let E₂ : Set ((Fin t → Bool) × (Fin t → Bool)) := {p | GoodCoins t (γ / (2 * (m : ℝ))) p.2}
    have hgood_single := prob_goodCoins hγm hδ2_pos hδ2_le ht_half
    have hE1 : (μ.toOuterMeasure E₁ᶜ).toReal ≤ δ / 2 := by
      have hmap : μ.toOuterMeasure E₁ =
          (Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toOuterMeasure
            {c | GoodCoins t (γ / (2 * (m : ℝ))) c} := by
        rw [← Cslib.Probability.PMF.uniformOfFintype_prod_map_fst
              (α := Fin t → Bool) (β := Fin t → Bool),
          PMF.toOuterMeasure_map_apply]
        rfl
      have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ E₁
      rw [hmap] at hcompl
      linarith
    have hE2 : (μ.toOuterMeasure E₂ᶜ).toReal ≤ δ / 2 := by
      have hmap : μ.toOuterMeasure E₂ =
          (Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toOuterMeasure
            {c | GoodCoins t (γ / (2 * (m : ℝ))) c} := by
        rw [← Cslib.Probability.PMF.uniformOfFintype_prod_map_snd
              (α := Fin t → Bool) (β := Fin t → Bool),
          PMF.toOuterMeasure_map_apply]
        rfl
      have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ E₂
      rw [hmap] at hcompl
      linarith
    have hinter : 1 - δ ≤ (μ.toOuterMeasure (E₁ ∩ E₂)).toReal := by
      have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ (E₁ ∩ E₂)
      have hunion : (μ.toOuterMeasure (E₁ ∩ E₂)ᶜ).toReal ≤
          (μ.toOuterMeasure E₁ᶜ).toReal + (μ.toOuterMeasure E₂ᶜ).toReal := by
        rw [Set.compl_inter]
        have hsub := MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) E₁ᶜ E₂ᶜ
        have htoReal := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr
            ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
             Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩) hsub
        rwa [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at htoReal
      linarith
    refine hinter.trans ?_
    apply ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    apply MeasureTheory.OuterMeasure.mono
    intro p ⟨hp1, hp2⟩ φ hφ
    exact norm_robustMultiFullOracle_sub_le_of_good f ht (le_of_lt hγ)
      (fun _ => hp1) (fun _ => hp2) hφ

end Papers.arxiv_2411_04931
