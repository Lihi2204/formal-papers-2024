module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Omirov, Sh. B. Redjepov, J. B.
   Usmonov, "2D Moore CA with new boundary conditions and its reversibility", arXiv:2406.06195,
   https://arxiv.org/abs/2406.06195. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06195.RuleBlocks

/-!
# Interior Stencils, von Neumann Specialization, and Lattice Rotations

This module derives the interior 8-neighbor stencil evaluation and row stencil expansion for 2D
finite Moore cellular automata, the 4-neighbor von Neumann specialization on subblocks, and the
`90°` and `180°` lattice rotation conjugacy identities under standard Lean axioms.

## Main declarations

* `mooreStep_interior`, `mooreStep_interior_congr_bc`, `ruleRowStencil`,
  `ruleRowStencil_interior`: interior cell stencil evaluation and row unflatness.
* `mooreStep_vonNeumann`, `mooreStep_vonNeumann_interior`,
  `blockA_vonNeumann`–`blockD1_vonNeumann`: 4-neighbor von Neumann specialization on local rules
  and subblocks.
* `rot180Mat`, `gridRot90`, `gridRot180`, `mooreStep_gridRot90`, `mooreStep_gridRot180`,
  `ruleMatrix_rot180`, `ruleMatrix_phi180BC_eq_rot180_phiBC`,
  `ruleMatrix_phi270BC_eq_rot180_phi90BC`, `blockTridiagCorner_submatrix_rev`: `90°` and `180°`
  lattice rotation equivariance and block-tridiagonal reversal identities.
-/

public section

namespace Papers.arxiv_2406_06195

open scoped Matrix

/-! ### Interior cell stencil and von Neumann specialization -/

section InteriorAndVonNeumann

/-- At any non-border cell `(i, j)` (`0 < i`, `i + 1 < m`, `0 < j`, `j + 1 < n`), `mooreStep`
evaluates directly on the 8 interior neighbors of `C`, independent of `bc`. -/
theorem mooreStep_interior {R : Type*} [Semiring R] {m n : ℕ} (bc : BoundaryConfig)
    (w : MooreRule R) (C : Matrix (Fin m) (Fin n) R) {i : Fin m} {j : Fin n}
    (hi0 : 0 < i.1) (him : i.1 + 1 < m) (hj0 : 0 < j.1) (hjn : j.1 + 1 < n) :
    mooreStep m n bc w C i j =
      w.nw * C ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ + w.n * C ⟨i.1 - 1, by omega⟩ j +
      w.ne * C ⟨i.1 - 1, by omega⟩ ⟨j.1 + 1, hjn⟩ + w.e * C i ⟨j.1 + 1, hjn⟩ +
      w.se * C ⟨i.1 + 1, him⟩ ⟨j.1 + 1, hjn⟩ + w.s * C ⟨i.1 + 1, him⟩ j +
      w.sw * C ⟨i.1 + 1, him⟩ ⟨j.1 - 1, by omega⟩ + w.w * C i ⟨j.1 - 1, by omega⟩ := by
  let ip : Fin m := ⟨i.1 - 1, by omega⟩; let is : Fin m := ⟨i.1 + 1, him⟩
  let jp : Fin n := ⟨j.1 - 1, by omega⟩; let js : Fin n := ⟨j.1 + 1, hjn⟩
  rw [mooreStep_apply, show (i : ℤ) - 1 = (ip.1 : ℤ) by dsimp [ip]; omega,
    show (i : ℤ) + 1 = (is.1 : ℤ) by dsimp [is],
    show (j : ℤ) - 1 = (jp.1 : ℤ) by dsimp [jp]; omega,
    show (j : ℤ) + 1 = (js.1 : ℤ) by dsimp [js]]
  simp only [ghostEval_coe]; ac_rfl

/-- Any two boundary configurations agree on interior cells under `mooreStep`. -/
theorem mooreStep_interior_congr_bc {R : Type*} [Semiring R] {m n : ℕ}
    (bc₁ bc₂ : BoundaryConfig) (w : MooreRule R) (C : Matrix (Fin m) (Fin n) R)
    {i : Fin m} {j : Fin n} (hi0 : 0 < i.1) (him : i.1 + 1 < m) (hj0 : 0 < j.1)
    (hjn : j.1 + 1 < n) :
    mooreStep m n bc₁ w C i j = mooreStep m n bc₂ w C i j := by
  rw [mooreStep_interior bc₁ w C hi0 him hj0 hjn, mooreStep_interior bc₂ w C hi0 him hj0 hjn]

/-- Row `(i, j)` of `ruleMatrix m n bc w` unflattened back into an `m × n` stencil matrix. -/
def ruleRowStencil {R : Type*} [CommSemiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) (i : Fin m) (j : Fin n) : Matrix (Fin m) (Fin n) R :=
  (configToVec R m n).symm (ruleMatrix m n bc w (finProdFinEquiv (i, j)))

theorem ruleRowStencil_def {R : Type*} [CommSemiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) (i : Fin m) (j : Fin n) : ruleRowStencil m n bc w i j =
      (configToVec R m n).symm (ruleMatrix m n bc w (finProdFinEquiv (i, j))) := by rfl

@[simp] theorem ruleRowStencil_apply {R : Type*} [CommSemiring R] {m n : ℕ} (bc : BoundaryConfig)
    (w : MooreRule R) (i : Fin m) (j : Fin n) (i' : Fin m) (j' : Fin n) :
    ruleRowStencil m n bc w i j i' j' = mooreStep m n bc w (Matrix.single i' j' 1) i j := by
  rw [ruleRowStencil_def, configToVec_symm_apply, ruleMatrix_entry]

/-- For an interior cell `(i, j)`, `ruleRowStencil` is the sum of the eight neighboring units. -/
theorem ruleRowStencil_interior {R : Type*} [CommSemiring R] {m n : ℕ} (bc : BoundaryConfig)
    (w : MooreRule R) {i : Fin m} {j : Fin n}
    (hi0 : 0 < i.1) (him : i.1 + 1 < m) (hj0 : 0 < j.1) (hjn : j.1 + 1 < n) :
    ruleRowStencil m n bc w i j =
      w.nw • Matrix.single ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ 1 +
      w.n  • Matrix.single ⟨i.1 - 1, by omega⟩ j 1 +
      w.ne • Matrix.single ⟨i.1 - 1, by omega⟩ ⟨j.1 + 1, hjn⟩ 1 +
      w.e  • Matrix.single i ⟨j.1 + 1, hjn⟩ 1 +
      w.se • Matrix.single ⟨i.1 + 1, him⟩ ⟨j.1 + 1, hjn⟩ 1 +
      w.s  • Matrix.single ⟨i.1 + 1, him⟩ j 1 +
      w.sw • Matrix.single ⟨i.1 + 1, him⟩ ⟨j.1 - 1, by omega⟩ 1 +
      w.w  • Matrix.single i ⟨j.1 - 1, by omega⟩ 1 := by
  ext i' j'; rw [ruleRowStencil_apply, mooreStep_interior bc w _ hi0 him hj0 hjn]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
    mul_ite, mul_one, mul_zero, @eq_comm _ i', @eq_comm _ j']

/-- When diagonal weights vanish (`w = MooreRule.vonNeumann b d f h`), `mooreStep` reduces to the
4-neighbor von Neumann transition stencil. -/
theorem mooreStep_vonNeumann {R : Type*} [Semiring R] (m n : ℕ) (bc : BoundaryConfig)
    (b d f h : R) (C : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    mooreStep m n bc (MooreRule.vonNeumann b d f h) C i j =
      b * ghostEval m n bc C ((i : ℤ) - 1) (j : ℤ) +
      d * ghostEval m n bc C (i : ℤ) ((j : ℤ) + 1) +
      f * ghostEval m n bc C ((i : ℤ) + 1) (j : ℤ) +
      h * ghostEval m n bc C (i : ℤ) ((j : ℤ) - 1) := by simp [mooreStep_apply]

/-- Interior evaluation of `mooreStep` under the von Neumann specialization. -/
theorem mooreStep_vonNeumann_interior {R : Type*} [Semiring R] {m n : ℕ} (bc : BoundaryConfig)
    (b d f h : R) (C : Matrix (Fin m) (Fin n) R) {i : Fin m} {j : Fin n}
    (hi0 : 0 < i.1) (him : i.1 + 1 < m) (hj0 : 0 < j.1) (hjn : j.1 + 1 < n) :
    mooreStep m n bc (MooreRule.vonNeumann b d f h) C i j =
      b * C ⟨i.1 - 1, by omega⟩ j + d * C i ⟨j.1 + 1, hjn⟩ +
      f * C ⟨i.1 + 1, him⟩ j + h * C i ⟨j.1 - 1, by omega⟩ := by
  rw [mooreStep_interior bc _ C hi0 him hj0 hjn]; simp

@[simp] theorem blockA_vonNeumann {R : Type*} [Semiring R] (b d f h : R) (n : ℕ) :
    blockA (MooreRule.vonNeumann b d f h) n = d • shiftSuper R n + h • shiftSub R n := by
  rw [blockA_def]; simp
@[simp] theorem blockB_vonNeumann {R : Type*} [Semiring R] (b d f h : R) (n : ℕ) :
    blockB (MooreRule.vonNeumann b d f h) n = f • (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j; simp [Matrix.one_apply]
@[simp] theorem blockC_vonNeumann {R : Type*} [Semiring R] (b d f h : R) (n : ℕ) :
    blockC (MooreRule.vonNeumann b d f h) n = b • (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j; simp [Matrix.one_apply]
@[simp] theorem blockB1_vonNeumann {R : Type*} [Semiring R] (b d f h : R) (n : ℕ) (hn : 2 ≤ n) :
    blockB1 (MooreRule.vonNeumann b d f h) n hn = f • (1 : Matrix (Fin n) (Fin n) R) := by
  rw [blockB1_def]; simp
@[simp] theorem blockC1_vonNeumann {R : Type*} [Semiring R] (b d f h : R) (n : ℕ) (hn : 2 ≤ n) :
    blockC1 (MooreRule.vonNeumann b d f h) n hn = b • (1 : Matrix (Fin n) (Fin n) R) := by
  rw [blockC1_def]; simp
@[simp] theorem blockD1_vonNeumann {R : Type*} [Semiring R] (b d f h : R) (n : ℕ) (hn : 2 ≤ n) :
    blockD1 (MooreRule.vonNeumann b d f h) n hn = (f + b) • (1 : Matrix (Fin n) (Fin n) R) := by
  rw [blockD1_def]; simp [add_smul]

end InteriorAndVonNeumann

/-! ### Block and lattice rotation identities (`90°` and `180°`) -/

section RotationIdentities

/-- Reverse rows and columns of an `n × n` matrix (`rot^{180°}`). -/
def rot180Mat {R : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  M.submatrix Fin.rev Fin.rev

theorem rot180Mat_def {R : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    rot180Mat M = M.submatrix Fin.rev Fin.rev := by rfl

@[simp] theorem rot180Mat_apply {R : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) : rot180Mat M i j = M i.rev j.rev := by rfl
@[simp] theorem rot180Mat_rot180Mat {R : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    rot180Mat (rot180Mat M) = M := by ext i j; simp
@[simp] theorem rot180Mat_zero {R : Type*} [Zero R] {n : ℕ} :
    rot180Mat (0 : Matrix (Fin n) (Fin n) R) = 0 := by ext i j; simp
@[simp] theorem rot180Mat_add {R : Type*} [Add R] {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) R) :
    rot180Mat (M₁ + M₂) = rot180Mat M₁ + rot180Mat M₂ := by ext i j; simp
@[simp] theorem rot180Mat_smul {R : Type*} [SMul R R] {n : ℕ} (c : R)
    (M : Matrix (Fin n) (Fin n) R) : rot180Mat (c • M) = c • rot180Mat M := by ext i j; simp
@[simp] theorem rot180Mat_one {R : Type*} [Zero R] [One R] {n : ℕ} :
    rot180Mat (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j; simp [Matrix.one_apply, Fin.rev_inj]

@[simp] theorem rot180Mat_shiftSuper (R : Type*) [Zero R] [One R] (n : ℕ) :
    rot180Mat (shiftSuper R n) = shiftSub R n := by
  ext i j; rw [rot180Mat_apply, shiftSuper_apply, shiftSub_apply]
  have hi := i.isLt; have hj := j.isLt
  split_ifs with h₁ h₂ <;> first | rfl | (exfalso; simp only [Fin.val_rev] at h₁; omega)

@[simp] theorem rot180Mat_shiftSub (R : Type*) [Zero R] [One R] (n : ℕ) :
    rot180Mat (shiftSub R n) = shiftSuper R n := by
  rw [← rot180Mat_shiftSuper, rot180Mat_rot180Mat]

@[simp] theorem rot180Mat_unitMat (R : Type*) [Zero R] [One R] {n : ℕ} (r c : Fin n) :
    rot180Mat (unitMat R r c) = unitMat R r.rev c.rev := by
  ext i j; rw [rot180Mat_apply, unitMat_apply, unitMat_apply]
  have hiff : (r = i.rev ∧ c = j.rev) ↔ (r.rev = i ∧ c.rev = j) :=
    ⟨by rintro ⟨rfl, rfl⟩; simp, by rintro ⟨rfl, rfl⟩; simp⟩
  by_cases h : r.rev = i ∧ c.rev = j <;> simp [hiff, h]

/-- Reversing `ε_{1,2}` yields `ε_{n,n-1}` (`rot^{180°}(ε_{1,2}) = ε_{n,n-1}`). -/
theorem rot180Mat_unitMat_first_second (R : Type*) [Zero R] [One R] (n : ℕ) (hn : 2 ≤ n) :
    rot180Mat (unitMat R (firstIdx n hn) (secondIdx n hn)) =
      unitMat R (lastIdx n hn) (penultIdx n hn) := by simp

/-- Reversing `ε_{n,n-1}` yields `ε_{1,2}` (`rot^{180°}(ε_{n,n-1}) = ε_{1,2}`). -/
theorem rot180Mat_unitMat_last_penult (R : Type*) [Zero R] [One R] (n : ℕ) (hn : 2 ≤ n) :
    rot180Mat (unitMat R (lastIdx n hn) (penultIdx n hn)) =
      unitMat R (firstIdx n hn) (secondIdx n hn) := by simp

@[simp] theorem rot180Mat_blockA {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) :
    rot180Mat (blockA w.rot180 n) = blockA w n := by rw [blockA_def, blockA_def]; simp [add_comm]
@[simp] theorem rot180Mat_blockB {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) :
    rot180Mat (blockB w.rot180 n) = blockC w n := by rw [blockB_def, blockC_def]; simp; ac_rfl
@[simp] theorem rot180Mat_blockC {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) :
    rot180Mat (blockC w.rot180 n) = blockB w n := by rw [blockC_def, blockB_def]; simp; ac_rfl

theorem rot180Mat_blockA1 {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    rot180Mat (blockA1 w.rot180 n hn) = blockA3 w n hn := by rw [blockA1_def, blockA3_def]; simp
theorem rot180Mat_blockB1 {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    rot180Mat (blockB1 w.rot180 n hn) = blockC3 w n hn := by rw [blockB1_def, blockC3_def]; simp
theorem rot180Mat_blockC1 {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    rot180Mat (blockC1 w.rot180 n hn) = blockB3 w n hn := by rw [blockC1_def, blockB3_def]; simp
theorem rot180Mat_blockD1 {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    rot180Mat (blockD1 w.rot180 n hn) = blockD3 w n hn := by
  rw [blockD1_def, blockD3_def]; simp; ac_rfl
theorem rot180Mat_blockA2 {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    rot180Mat (blockA2 w.rot180 n hn) = blockA4 w n hn := by rw [blockA2_def, blockA4_def]; simp
theorem rot180Mat_blockB2 {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    rot180Mat (blockB2 w.rot180 n hn) = blockC4 w n hn := by rw [blockB2_def, blockC4_def]; simp
theorem rot180Mat_blockC2 {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    rot180Mat (blockC2 w.rot180 n hn) = blockB4 w n hn := by rw [blockC2_def, blockB4_def]; simp
theorem rot180Mat_blockD2 {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    rot180Mat (blockD2 w.rot180 n hn) = blockD4 w n hn := by
  rw [blockD2_def, blockD4_def]; simp; ac_rfl
theorem rot180Mat_blockF2 {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    rot180Mat (blockF2 w.rot180 n hn) = blockF4 w n hn := by
  rw [blockF2_def, blockF4_def]; simp; ac_rfl

/-- Clockwise `90°` rotation of an `m × n` grid configuration into an `n × m` configuration. -/
def gridRot90 {R : Type*} {m n : ℕ} (C : Matrix (Fin m) (Fin n) R) : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun j i ↦ C i.rev j
/-- `180°` rotation of an `m × n` grid configuration. -/
def gridRot180 {R : Type*} {m n : ℕ} (C : Matrix (Fin m) (Fin n) R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ C i.rev j.rev

theorem gridRot90_def {R : Type*} {m n : ℕ} (C : Matrix (Fin m) (Fin n) R) :
    gridRot90 C = Matrix.of fun j i ↦ C i.rev j := by rfl
theorem gridRot180_def {R : Type*} {m n : ℕ} (C : Matrix (Fin m) (Fin n) R) :
    gridRot180 C = Matrix.of fun i j ↦ C i.rev j.rev := by rfl

@[simp] theorem gridRot90_apply {R : Type*} {m n : ℕ} (C : Matrix (Fin m) (Fin n) R)
    (j : Fin n) (i : Fin m) : gridRot90 C j i = C i.rev j := by rfl
@[simp] theorem gridRot180_apply {R : Type*} {m n : ℕ} (C : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) : gridRot180 C i j = C i.rev j.rev := by rfl
@[simp] theorem gridRot90_gridRot90 {R : Type*} {m n : ℕ} (C : Matrix (Fin m) (Fin n) R) :
    gridRot90 (gridRot90 C) = gridRot180 C := by ext i j; simp
@[simp] theorem gridRot180_gridRot180 {R : Type*} {m n : ℕ} (C : Matrix (Fin m) (Fin n) R) :
    gridRot180 (gridRot180 C) = C := by ext i j; simp

private theorem axisResolve_rev_neg_one (b : BoundaryType) {L : ℕ} (hL : 0 < L) :
    axisResolve b L L = (axisResolve b L (-1)).map Fin.rev := by
  cases b
  · rw [axisResolve_length_adiabatic hL, axisResolve_neg_one_adiabatic hL, Option.map_some]
    exact congrArg some (Fin.ext (by simp [Fin.val_rev]))
  · simp
  · rw [axisResolve_length_periodic hL, axisResolve_neg_one_periodic hL, Option.map_some]
    exact congrArg some (Fin.ext (by simp [Fin.val_rev]; omega))
  · by_cases h1 : 1 < L
    · rw [axisResolve_length_reflexive h1, axisResolve_neg_one_reflexive h1, Option.map_some]
      exact congrArg some (Fin.ext (by simp [Fin.val_rev]))
    · rw [axisResolve_def, axisResolve_def]; split_ifs <;> first | rfl | (exfalso; omega)

private theorem axisResolve_rev (b : BoundaryType) (L : ℕ) (z : ℤ) :
    axisResolve b L ((L : ℤ) - 1 - z) = (axisResolve b L z).map Fin.rev := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · by_cases hz : 0 ≤ z ∧ z < L
    · rw [axisResolve_of_mem b (by omega) (by omega), axisResolve_of_mem b hz.1 hz.2]
      exact congrArg some (Fin.ext (by simp [Fin.val_rev]; omega))
    · by_cases hm1 : z = -1
      · subst hm1; rw [show (L : ℤ) - 1 - (-1) = L by omega]; exact axisResolve_rev_neg_one b hL
      · by_cases hpL : z = L
        · subst hpL; rw [show (L : ℤ) - 1 - L = -1 by omega, axisResolve_rev_neg_one b hL,
            Option.map_map]
          have hid : Fin.rev ∘ (@Fin.rev L) = id := funext Fin.rev_rev
          rw [hid, Option.map_id]; rfl
        · rw [axisResolve_def, axisResolve_def]; split_ifs <;> first | rfl | (exfalso; omega)

private theorem cornerResolve_rot90 (m n : ℕ) (cr : CornerRule) (r c : ℤ) :
    cornerResolve n m cr.swap c ((m : ℤ) - 1 - r) =
      (cornerResolve m n cr r c).map (fun p ↦ (p.2, p.1.rev)) := by
  cases cr with
  | null => rw [CornerRule.swap_null, cornerResolve_null, cornerResolve_null]; rfl
  | sides rowBC colBC =>
    simp only [CornerRule.swap_sides, cornerResolve_sides, axisResolve_rev]
    cases axisResolve rowBC m r <;> cases axisResolve colBC n c <;> rfl

private theorem ghostResolve_rot90 (m n : ℕ) (bc : BoundaryConfig) (r c : ℤ) :
    ghostResolve n m bc.rot90 c ((m : ℤ) - 1 - r) =
      (ghostResolve m n bc r c).map (fun p ↦ (p.2, p.1.rev)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · cases h : ghostResolve 0 n bc r c with
    | none =>
      cases h' : ghostResolve n 0 bc.rot90 c (0 - 1 - r) with
      | none => rfl
      | some p => exact Fin.elim0 p.2
    | some p => exact Fin.elim0 p.1
  · by_cases hr : 0 ≤ r ∧ r < m
    · let i : Fin m := ⟨r.toNat, by omega⟩
      rw [show r = (i.1 : ℤ) by dsimp [i]; omega,
        show (m : ℤ) - 1 - (i.1 : ℤ) = (i.rev.1 : ℤ) by have := i.isLt; rw [Fin.val_rev]; omega]
      by_cases hc : 0 ≤ c ∧ c < n
      · let j : Fin n := ⟨c.toNat, by omega⟩
        rw [show c = (j.1 : ℤ) by dsimp [j]; omega, ghostResolve_coe, ghostResolve_coe]; rfl
      · by_cases hcm1 : c = -1
        · rw [hcm1, ghostResolve_top, ghostResolve_left, BoundaryConfig.rot90_def]
          cases axisResolve bc.left n (-1) <;> rfl
        · by_cases hcn : c = n
          · rw [hcn, ghostResolve_bottom, ghostResolve_right, BoundaryConfig.rot90_def]
            cases axisResolve bc.right n n <;> rfl
          · rw [ghostResolve_def, ghostResolve_def]; split_ifs <;> first | rfl | (exfalso; omega)
    · by_cases hc : 0 ≤ c ∧ c < n
      · let j : Fin n := ⟨c.toNat, by omega⟩
        rw [show c = (j.1 : ℤ) by dsimp [j]; omega]
        by_cases hrm1 : r = -1
        · rw [show (m : ℤ) - 1 - r = m by omega, hrm1, ghostResolve_right, ghostResolve_top,
            BoundaryConfig.rot90_def]; dsimp only
          rw [axisResolve_rev_neg_one bc.top hm]; cases axisResolve bc.top m (-1) <;> rfl
        · by_cases hrm : r = m
          · have heq := axisResolve_rev bc.bottom m m
            rw [show (m : ℤ) - 1 - m = -1 by omega] at heq
            rw [show (m : ℤ) - 1 - r = -1 by omega, hrm, ghostResolve_left, ghostResolve_bottom,
              BoundaryConfig.rot90_def]; dsimp only; rw [heq]
            cases axisResolve bc.bottom m m <;> rfl
          · rw [ghostResolve_def, ghostResolve_def]; split_ifs <;> first | rfl | (exfalso; omega)
      · rcases eq_or_ne r (-1) with rfl | hr1
        · have hs : (m : ℤ) - 1 - (-1) = m := by omega
          rcases eq_or_ne c (-1) with rfl | hc1
          · rw [hs, ghostResolve_tr, ghostResolve_tl, BoundaryConfig.rot90_def]
            simpa only [hs] using cornerResolve_rot90 m n bc.tl (-1) (-1)
          · rcases eq_or_ne c n with rfl | hcn
            · rw [hs, ghostResolve_br, ghostResolve_tr, BoundaryConfig.rot90_def]
              simpa only [hs] using cornerResolve_rot90 m n bc.tr (-1) n
            · rw [ghostResolve_def, ghostResolve_def]
              split_ifs <;> first | rfl | (exfalso; omega)
        · rcases eq_or_ne r m with rfl | hrm
          · have hs : (m : ℤ) - 1 - m = -1 := by omega
            rcases eq_or_ne c (-1) with rfl | hc1
            · rw [hs, ghostResolve_tl, ghostResolve_bl, BoundaryConfig.rot90_def]
              simpa only [hs] using cornerResolve_rot90 m n bc.bl m (-1)
            · rcases eq_or_ne c n with rfl | hcn
              · rw [hs, ghostResolve_bl, ghostResolve_br, BoundaryConfig.rot90_def]
                simpa only [hs] using cornerResolve_rot90 m n bc.br m n
              · rw [ghostResolve_def, ghostResolve_def]
                split_ifs <;> first | rfl | (exfalso; omega)
          · rw [ghostResolve_def, ghostResolve_def]; split_ifs <;> first | rfl | (exfalso; omega)

private theorem ghostEval_rot90 {R : Type*} [Zero R] {m n : ℕ} (bc : BoundaryConfig)
    (C : Matrix (Fin m) (Fin n) R) (r c : ℤ) :
    ghostEval n m bc.rot90 (gridRot90 C) c ((m : ℤ) - 1 - r) = ghostEval m n bc C r c := by
  rw [ghostEval_def, ghostEval_def, ghostResolve_rot90]
  cases ghostResolve m n bc r c with
  | none => rfl
  | some p => simp

/-- `mooreStep` commutes with clockwise `90°` rotation of the grid, boundary configuration, and
local Moore rule. -/
theorem mooreStep_gridRot90 {R : Type*} [Semiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) (C : Matrix (Fin m) (Fin n) R) :
    mooreStep n m bc.rot90 w.rot90 (gridRot90 C) = gridRot90 (mooreStep m n bc w C) := by
  ext j i; have hi := i.isLt
  rw [gridRot90_apply, mooreStep_apply, mooreStep_apply,
    MooreRule.rot90_nw, MooreRule.rot90_n, MooreRule.rot90_ne, MooreRule.rot90_e,
    MooreRule.rot90_se, MooreRule.rot90_s, MooreRule.rot90_sw, MooreRule.rot90_w,
    show ((i : ℤ) - 1) = (m : ℤ) - 1 - ((i.rev : ℤ) + 1) by simp [Fin.val_rev]; omega,
    show ((i : ℤ) + 1) = (m : ℤ) - 1 - ((i.rev : ℤ) - 1) by simp [Fin.val_rev]; omega,
    show (i : ℤ) = (m : ℤ) - 1 - (i.rev : ℤ) by simp [Fin.val_rev]; omega]
  simp only [ghostEval_rot90]; ac_rfl

/-- `mooreStep` commutes with `180°` rotation of the grid, boundary configuration, and local Moore
rule. -/
theorem mooreStep_gridRot180 {R : Type*} [Semiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) (C : Matrix (Fin m) (Fin n) R) :
    mooreStep m n bc.rot180 w.rot180 (gridRot180 C) = gridRot180 (mooreStep m n bc w C) := by
  rw [← BoundaryConfig.rot90_rot90, ← MooreRule.rot90_rot90, ← gridRot90_gridRot90,
    mooreStep_gridRot90, mooreStep_gridRot90, gridRot90_gridRot90]

private theorem val_finProdFinEquiv {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).1 = n * i.1 + j.1 := by
  have hd : (finProdFinEquiv (i, j)).1 / n = i.1 := congrArg Fin.val (divNat_finProdFinEquiv i j)
  have hm : (finProdFinEquiv (i, j)).1 % n = j.1 := congrArg Fin.val (modNat_finProdFinEquiv i j)
  have hdm := Nat.div_add_mod (finProdFinEquiv (i, j)).1 n
  rw [hd, hm] at hdm; exact hdm.symm

/-- Row-major flattening commutes with simultaneous `Fin.rev` reversal on rows and columns. -/
@[simp] theorem finProdFinEquiv_rev {m n : ℕ} (i : Fin m) (j : Fin n) :
    finProdFinEquiv (i.rev, j.rev) = (finProdFinEquiv (i, j)).rev := by
  have hi := i.isLt; have hj := j.isLt; have hk := (finProdFinEquiv (i, j)).isLt
  ext; rw [val_finProdFinEquiv, Fin.val_rev, Fin.val_rev, Fin.val_rev, val_finProdFinEquiv]
  have h2 : n * (m - (i.1 + 1)) + n * (i.1 + 1) = m * n := by
    rw [← Nat.mul_add, show m - (i.1 + 1) + (i.1 + 1) = m by omega, Nat.mul_comm]
  rw [Nat.mul_add, Nat.mul_one] at h2; omega

private theorem gridRot180_single {R : Type*} [Zero R] {m n : ℕ} (i : Fin m) (j : Fin n) (a : R) :
    gridRot180 (Matrix.single i j a) = Matrix.single i.rev j.rev a := by
  ext i' j'; rw [gridRot180_apply, Matrix.single_apply, Matrix.single_apply]
  have hiff : (i = i'.rev ∧ j = j'.rev) ↔ (i.rev = i' ∧ j.rev = j') :=
    ⟨by rintro ⟨rfl, rfl⟩; simp, by rintro ⟨rfl, rfl⟩; simp⟩
  by_cases h : i.rev = i' ∧ j.rev = j' <;> simp [hiff, h]

/-- Reversing rows and columns of `ruleMatrix m n bc w` yields
`ruleMatrix m n bc.rot180 w.rot180`. -/
theorem ruleMatrix_rot180 {R : Type*} [CommSemiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) :
    (ruleMatrix m n bc w).submatrix Fin.rev Fin.rev = ruleMatrix m n bc.rot180 w.rot180 := by
  ext k l
  obtain ⟨⟨bi, ri⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨bj, rj⟩, rfl⟩ := finProdFinEquiv.surjective l
  rw [Matrix.submatrix_apply, ← finProdFinEquiv_rev, ← finProdFinEquiv_rev,
    ruleMatrix_entry, ruleMatrix_entry]
  change gridRot180 (mooreStep m n bc w (Matrix.single bj.rev rj.rev 1)) bi ri = _
  rw [← mooreStep_gridRot180, gridRot180_single, Fin.rev_rev, Fin.rev_rev]

/-- Conjugacy between `ruleMatrix m n phiBC w.rot180` and `ruleMatrix m n phi180BC w`. -/
theorem ruleMatrix_phi180BC_eq_rot180_phiBC {R : Type*} [CommSemiring R] (m n : ℕ)
    (w : MooreRule R) :
    (ruleMatrix m n phiBC w.rot180).submatrix Fin.rev Fin.rev = ruleMatrix m n phi180BC w := by
  rw [ruleMatrix_rot180, BoundaryConfig.rot180_phiBC, MooreRule.rot180_rot180]

/-- Conjugacy between `ruleMatrix m n phi90BC w.rot180` and `ruleMatrix m n phi270BC w`. -/
theorem ruleMatrix_phi270BC_eq_rot180_phi90BC {R : Type*} [CommSemiring R] (m n : ℕ)
    (w : MooreRule R) :
    (ruleMatrix m n phi90BC w.rot180).submatrix Fin.rev Fin.rev = ruleMatrix m n phi270BC w := by
  have hbc : phi90BC.rot180 = phi270BC := by
    rw [← BoundaryConfig.rot90_rot90, BoundaryConfig.rot90_phi90BC, BoundaryConfig.rot90_phi180BC]
  rw [ruleMatrix_rot180, hbc, MooreRule.rot180_rot180]

private theorem blockTridiagBlocks_rev {R : Type*} [Zero R] {m n : ℕ} (hm : 2 ≤ m)
    (tD tS mSub mD mSup bS bD cTR cBL : Matrix (Fin n) (Fin n) R) (bi bj : Fin m) :
    rot180Mat (blockTridiagBlocks m n tD tS mSub mD mSup bS bD cTR cBL bi.rev bj.rev) =
      blockTridiagBlocks m n (rot180Mat bD) (rot180Mat bS) (rot180Mat mSup) (rot180Mat mD)
        (rot180Mat mSub) (rot180Mat tS) (rot180Mat tD) (rot180Mat cBL) (rot180Mat cTR) bi bj := by
  have hbi := bi.isLt; have hbj := bj.isLt
  rw [blockTridiagBlocks_def, blockTridiagBlocks_def]
  by_cases h0 : bi.1 = 0
  · have hr1 : bi.rev.1 ≠ 0 := by simp [Fin.val_rev]; omega
    have hr2 : bi.rev.1 + 1 = m := by simp [Fin.val_rev]; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr1), ite_eq_left_iff.mpr (fun h ↦ absurd hr2 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
    split_ifs <;> first | rfl | (exfalso; simp only [Fin.val_rev] at *; omega)
  · by_cases hm' : bi.1 + 1 = m
    · have hr1 : bi.rev.1 = 0 := by simp [Fin.val_rev]; omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr1 h), ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_left_iff.mpr (fun h ↦ absurd hm' h)]
      split_ifs <;> first | rfl | (exfalso; simp only [Fin.val_rev] at *; omega)
    · have hr1 : bi.rev.1 ≠ 0 := by simp [Fin.val_rev]; omega
      have hr2 : bi.rev.1 + 1 ≠ m := by simp [Fin.val_rev]; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hr2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h0), ite_eq_right_iff.mpr (fun h ↦ absurd h hm')]
      split_ifs <;> first | rfl | (exfalso; simp only [Fin.val_rev] at *; omega)

/-- Reversing rows and columns of a `blockTridiagCorner` matrix reverses block positions and
applies `rot180Mat` to every `n × n` block. -/
theorem blockTridiagCorner_submatrix_rev {R : Type*} [Zero R] {m n : ℕ} (hm : 2 ≤ m)
    (topDiag topSup midSub midDiag midSup botSub botDiag cornerTR cornerBL :
      Matrix (Fin n) (Fin n) R) :
    (blockTridiagCorner m n topDiag topSup midSub midDiag midSup botSub botDiag
        cornerTR cornerBL).submatrix Fin.rev Fin.rev =
      blockTridiagCorner m n
        (rot180Mat botDiag) (rot180Mat botSub) (rot180Mat midSup) (rot180Mat midDiag)
        (rot180Mat midSub) (rot180Mat topSup) (rot180Mat topDiag)
        (rot180Mat cornerBL) (rot180Mat cornerTR) := by
  ext k l
  obtain ⟨⟨bi, ri⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨bj, rj⟩, rfl⟩ := finProdFinEquiv.surjective l
  rw [Matrix.submatrix_apply, ← finProdFinEquiv_rev, ← finProdFinEquiv_rev,
    blockTridiagCorner_apply_prod, blockTridiagCorner_apply_prod,
    ← blockTridiagBlocks_rev hm, rot180Mat_apply]

end RotationIdentities

end Papers.arxiv_2406_06195
