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

public import Papers.arxiv_2411_04931.RandomWalk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Boolean Oracles `F_f^t` and `G_f^t`

This module formalizes Section 4.1 (`sec:full-oracle-replacement`) of David Rasmussen Lolck,
Laura Mančinska, and Manaswi Paraashar, *Quantum Advantage with Faulty Oracle*
(`arXiv:2411.04931`):

- Circuit `F_f^t` (`alg:robust-0-oracle`, `robustZeroOracleUnitary`) and its action on
  `f(z) = 0` (Lemma 4.8, `lem:z-0-gives-identity`) and `f(z) = 1` (Lemma 4.10,
  `lem:modify-only-output`).
- Concentration bounds for `F_f^t` on basis states `|z, 0⟩` (Lemma 4.9,
  `lem:robust-0-oracle-concentration`) and on arbitrary states `|φ, 0⟩` (Lemma 4.11,
  `lem:robust-0-oracle-concentration-all`), together with an auxiliary-register version.
- Circuit `G_f^t` (`alg:robust-full-oracle`, `robustFullOracleUnitary`) and
  Theorem 4.12 (`thm:bound-full-state`, `prob_norm_robustFullOracle_sub_le`), plus the
  single-qubit `f(z) = 1` block unitary `twoQubitRobustTrueUnitary` reused for multi-bit
  functions.
-/

public section

namespace Papers.arxiv_2411_04931

open Cslib.Quantum Matrix
open scoped Kronecker

/-! ### Generic unitary lifts and `F_f^t` (`alg:robust-0-oracle`) -/

/-- Lift a unitary `U` on `ι` to `U ⊗ I_κ` on `ι × κ`. -/
def liftLeftUnitary (κ : Type*) [Fintype κ] [DecidableEq κ]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (U : unitaryGroup ι ℂ) :
    unitaryGroup (ι × κ) ℂ :=
  ⟨(U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    have hU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    rw [hU, one_kronecker_one]⟩

@[simp]
theorem coe_liftLeftUnitary (κ : Type*) [Fintype κ] [DecidableEq κ]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (U : unitaryGroup ι ℂ) :
    (liftLeftUnitary κ U : Matrix (ι × κ) (ι × κ) ℂ) =
      (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ) := by rfl

theorem unitaryEquiv_liftLeftUnitary_prodState {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    unitaryEquiv (liftLeftUnitary κ U) (prodState ψ φ) = prodState (unitaryEquiv U ψ) φ := by
  ext ⟨i, k⟩
  rw [unitaryEquiv_apply, coe_liftLeftUnitary, kronecker_mulVec_prodState, Matrix.one_mulVec,
    prodState_apply, unitaryEquiv_apply]

/-- Single-qubit unitary `V(c) = R_{-π/4} · (∏ (R_{π/(2t)} X^{c_k})) · R_{-π/4}` describing the
action of `F_f^t(c)` on the output qubit whenever `f(z) = 1`. -/
noncomputable def oneQubitRobustZeroUnitary (t : ℕ) (c : Fin t → Bool) :
    unitaryGroup Bool ℂ :=
  rotUnitary (-(Real.pi / 4)) *
    oneQubitCoinsUnitaryWithAngle (Real.pi / (2 * (t : ℝ))) c *
    rotUnitary (-(Real.pi / 4))

/-- The pure output-register state `|ψ(c)⟩ = V(c) |0⟩` produced by `F_f^t(c)` on `|z, 0⟩`
whenever `f(z) = 1`, depending only on `t` and the randomness `c` (`main.tex:806-811`). -/
noncomputable def oneQubitRobustZeroKet (t : ℕ) (c : Fin t → Bool) :
    EuclideanSpace ℂ Bool :=
  unitaryEquiv (oneQubitRobustZeroUnitary t c) (ket false)

theorem norm_oneQubitRobustZeroKet (t : ℕ) (c : Fin t → Bool) :
    ‖oneQubitRobustZeroKet t c‖ = 1 := by
  rw [oneQubitRobustZeroKet, LinearIsometryEquiv.norm_map, norm_ket]

/-- Deterministic error bound on the single-qubit output state `|ψ(c)⟩`:
`‖|ψ(c)⟩ - |1⟩‖ ≤ |signedAngleStep c| * (π / (2t))`. -/
theorem norm_oneQubitRobustZeroKet_sub_ket_true_le {t : ℕ} (ht : 0 < t) (c : Fin t → Bool) :
    ‖oneQubitRobustZeroKet t c - ket true‖ ≤
      |(signedAngleStep c : ℝ)| * (Real.pi / (2 * (t : ℝ))) := by
  rw [oneQubitRobustZeroKet, oneQubitRobustZeroUnitary, unitaryEquiv_mul, unitaryEquiv_mul,
    ← rotOp_eq_unitaryEquiv, rotOp_ket_false, ← rotOp_ketPlus, ← map_sub,
    LinearIsometryEquiv.norm_map, oneQubitCoinsUnitaryWithAngle_ketPlus]
  refine (norm_sub_le_absAngleDiff (norm_angleState _) norm_ketPlus).trans ?_
  rw [← angleState_zero]
  have hβ : 0 < Real.pi / (2 * (t : ℝ)) := by
    have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    positivity
  have habs_le : |(signedAngleStep c : ℝ) * (Real.pi / (2 * (t : ℝ))) - 0| ≤ Real.pi := by
    rw [sub_zero, abs_mul, abs_of_pos hβ]
    have hstep : |(signedAngleStep c : ℝ)| ≤ (t : ℝ) := by
      exact_mod_cast abs_signedAngleStep_le c
    have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    calc |(signedAngleStep c : ℝ)| * (Real.pi / (2 * (t : ℝ)))
        ≤ (t : ℝ) * (Real.pi / (2 * (t : ℝ))) := by gcongr
      _ = Real.pi / 2 := by field_simp
      _ ≤ Real.pi := by linarith [Real.pi_pos]
  rw [absAngleDiff_angleState habs_le, sub_zero, abs_mul, abs_of_pos hβ]

/-- **Circuit `F_f^t` (`alg:robust-0-oracle`, `main.tex:590-603`)**:
`F_f^t(c) = (I_Z ⊗ R_{-π/4}) · U(c) · (I_Z ⊗ R_{-π/4})`. -/
noncomputable def robustZeroOracleUnitary {n : ℕ} (f : (Fin n → Bool) → Bool) (t : ℕ)
    (c : Fin t → Bool) : unitaryGroup ((Fin n → Bool) × Bool) ℂ :=
  liftRightUnitary (Fin n → Bool) (rotUnitary (-(Real.pi / 4))) *
    coinsUnitary f t c *
    liftRightUnitary (Fin n → Bool) (rotUnitary (-(Real.pi / 4)))

/-- Circuit `F_f^t(c)` as a linear isometry equivalence. -/
noncomputable def robustZeroOracleOp {n : ℕ} (f : (Fin n → Bool) → Bool) (t : ℕ)
    (c : Fin t → Bool) :
    EuclideanSpace ℂ ((Fin n → Bool) × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((Fin n → Bool) × Bool) :=
  unitaryEquiv (robustZeroOracleUnitary f t c)

/-- **Lemma 4.8 (`lem:z-0-gives-identity`, `main.tex:770-777`)**:
For `t ≥ 1`, any `z ∈ {0, 1}^n` with `f(z) = 0`, any qubit state `|ψ⟩`, and every realization `c`,
`F_f^t(c) |z, ψ⟩ = O_f |z, ψ⟩ = |z, ψ⟩`. -/
theorem robustZeroOracleOp_apply_of_eval_false {n : ℕ} (f : (Fin n → Bool) → Bool)
    {t : ℕ} (ht : 0 < t) (c : Fin t → Bool) {z : Fin n → Bool} (hf : f z = false)
    (ψ : EuclideanSpace ℂ Bool) :
    robustZeroOracleOp f t c (prodState (ket z) ψ) =
      boolOracleOp f (prodState (ket z) ψ) := by
  rw [boolOracleOp_prodState_ket, hf, ite_eq_right Bool.false_ne_true]
  rw [robustZeroOracleOp, robustZeroOracleUnitary, unitaryEquiv_mul, unitaryEquiv_mul,
    unitaryEquiv_liftRightUnitary_prodState, coinsUnitary_eq,
    coinsUnitaryWithAngle_prodState_ket_of_false f _ c hf,
    unitaryEquiv_liftRightUnitary_prodState]
  congr 1
  simp only [← rotOp_eq_unitaryEquiv, rotOp_comp]
  have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
  have hsum : -(Real.pi / 4) + ((t : ℝ) * (Real.pi / (2 * (t : ℝ))) + -(Real.pi / 4)) = 0 := by
    field_simp
    ring
  rw [hsum, rotOp_zero]

/-- Exact action of `F_f^t(c)` on `|z, φ⟩` when `f(z) = 1`: it applies
`oneQubitRobustZeroUnitary t c` to the output qubit without affecting `z`. -/
theorem robustZeroOracleOp_prodState_of_eval_true {n : ℕ} (f : (Fin n → Bool) → Bool)
    (t : ℕ) (c : Fin t → Bool) {z : Fin n → Bool} (hf : f z = true)
    (φ : EuclideanSpace ℂ Bool) :
    robustZeroOracleOp f t c (prodState (ket z) φ) =
      prodState (ket z) (unitaryEquiv (oneQubitRobustZeroUnitary t c) φ) := by
  rw [robustZeroOracleOp, robustZeroOracleUnitary, unitaryEquiv_mul, unitaryEquiv_mul,
    unitaryEquiv_liftRightUnitary_prodState, coinsUnitary_eq,
    coinsUnitaryWithAngle_prodState_ket_of_true f _ c hf,
    unitaryEquiv_liftRightUnitary_prodState]
  simp only [oneQubitRobustZeroUnitary, unitaryEquiv_mul]

/-- **Lemma 4.10 (`lem:modify-only-output`, `main.tex:805-811`)**:
For any realization `c` of `F_f^t`, there exists a normalized state `|ψ⟩` (namely
`oneQubitRobustZeroKet t c`, depending only on `t` and `c`) such that `F_f^t(c) |z, 0⟩ = |z, ψ⟩`
for every `z` with `f(z) = 1`. -/
theorem robustZeroOracleOp_eq_prodState_of_eval_true {n : ℕ} (f : (Fin n → Bool) → Bool)
    (t : ℕ) (c : Fin t → Bool) :
    ∃ ψ : EuclideanSpace ℂ Bool, ‖ψ‖ = 1 ∧
      ∀ z : Fin n → Bool, f z = true →
        robustZeroOracleOp f t c (prodState (ket z) (ket false)) = prodState (ket z) ψ :=
  ⟨oneQubitRobustZeroKet t c, norm_oneQubitRobustZeroKet t c,
    fun _ hf => robustZeroOracleOp_prodState_of_eval_true f t c hf (ket false)⟩

/-- **Lemma 4.9 (`lem:robust-0-oracle-concentration`, `main.tex:783-801`)**:
For `t ≥ (3/2) π² ln(2 δ⁻¹) / γ²` (`γ > 0`, `0 < δ ≤ 1`), with probability at least `1 - δ`,
simultaneously for all `z ∈ {0, 1}^n` with `f(z) = 1`, `‖(F_f^t - O_f) |z, 0⟩‖ ≤ γ`. -/
theorem prob_norm_robustZeroOracle_sub_ket_le {n : ℕ} (f : (Fin n → Bool) → Bool)
    {t : ℕ} {γ δ : ℝ} (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ht_bound : (3 / 2 : ℝ) * Real.pi ^ 2 * Real.log (2 * δ⁻¹) / γ ^ 2 ≤ (t : ℝ)) :
    1 - δ ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toOuterMeasure
      {c : Fin t → Bool |
        ∀ z : Fin n → Bool, f z = true →
          ‖robustZeroOracleOp f t c (prodState (ket z) (ket false)) -
            boolOracleOp f (prodState (ket z) (ket false))‖ ≤ γ}).toReal := by
  have hlog_pos : 0 < Real.log (2 * δ⁻¹) := by
    apply Real.log_pos
    have : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
    linarith
  have ht : 0 < t := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) ht_bound)
  refine (prob_goodCoins hγ hδ0 hδ1 ht_bound).trans ?_
  apply ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
  apply MeasureTheory.OuterMeasure.mono
  intro c hc z hf
  simp only [Set.mem_ofPred_eq] at hc
  rw [robustZeroOracleOp_prodState_of_eval_true f t c hf,
    boolOracleOp_prodState_ket, hf, ite_eq_left rfl, pauliXOp_ket, Bool.not_false]
  change ‖prodState (ket z) (oneQubitRobustZeroKet t c) - prodState (ket z) (ket true)‖ ≤ γ
  have hsub : prodState (ket z) (oneQubitRobustZeroKet t c) - prodState (ket z) (ket true) =
      prodState (ket z) (oneQubitRobustZeroKet t c - ket true) := by
    ext ⟨z', b⟩
    simp only [PiLp.sub_apply, prodState_apply, mul_sub]
  rw [hsub, norm_prodState, norm_ket, one_mul]
  exact (norm_oneQubitRobustZeroKet_sub_ket_true_le ht c).trans hc.le

/-! ### Auxiliary-register lifts for `(Z, W, S)` and Lemma 4.11 -/

/-- Apply a block-diagonal `Z`-controlled single-qubit unitary `V : (Fin n → Bool) → U(2)`
on registers `(Z, S)` and identity on an auxiliary register `W`, as a unitary on `((Z × W) × S)`. -/
def zControlledSUnitary {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (V : (Fin n → Bool) → unitaryGroup Bool ℂ) :
    unitaryGroup (((Fin n → Bool) × W) × Bool) ℂ :=
  ⟨Matrix.of fun p q =>
      if p.1 = q.1 then (V p.1.1 : Matrix Bool Bool ℂ) p.2 q.2 else 0, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext ⟨⟨z₁, w₁⟩, s₁⟩ ⟨⟨z₂, w₂⟩, s₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single (z₁, w₁)]
    · by_cases hzw : z₁ = z₂ ∧ w₁ = w₂
      · obtain ⟨rfl, rfl⟩ := hzw
        have hV : (V z₁ : Matrix Bool Bool ℂ) * (V z₁ : Matrix Bool Bool ℂ)ᴴ = 1 :=
          Matrix.mem_unitaryGroup_iff.mp (V z₁).2
        have hentry := congrFun (congrFun hV s₁) s₂
        simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
          true_and] using hentry
      · have hzw' : (z₂, w₂) ≠ (z₁, w₁) := fun h =>
          hzw ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
        simp [hzw, hzw']
    · intro zw _ hne
      have hne' : (z₁, w₁) ≠ zw := Ne.symm hne
      simp [hne']
    · intro h
      exact absurd (Finset.mem_univ _) h⟩

theorem unitaryEquiv_zControlledSUnitary_apply {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (V : (Fin n → Bool) → unitaryGroup Bool ℂ)
    (Ψ : EuclideanSpace ℂ (((Fin n → Bool) × W) × Bool))
    (z : Fin n → Bool) (w : W) (s : Bool) :
    (unitaryEquiv (zControlledSUnitary V) Ψ).ofLp ((z, w), s) =
      (unitaryEquiv (V z) (WithLp.toLp 2 fun s' => Ψ.ofLp ((z, w), s'))).ofLp s := by
  rw [unitaryEquiv_apply, unitaryEquiv_apply]
  change ((Matrix.of fun p q =>
      if p.1 = q.1 then (V p.1.1 : Matrix Bool Bool ℂ) p.2 q.2 else 0) *ᵥ Ψ.ofLp) ((z, w), s) = _
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (z, w)]
  · simp [mulVec, dotProduct]
  · intro zw _ hne
    have hne' : (z, w) ≠ zw := Ne.symm hne
    simp [hne']
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Single-qubit block family for `F_f^t(c)`: `oneQubitRobustZeroUnitary t c` when `f(z) = 1`
and `I` when `f(z) = 0`. -/
noncomputable def robustZeroBlock {n : ℕ} (f : (Fin n → Bool) → Bool) (t : ℕ)
    (c : Fin t → Bool) (z : Fin n → Bool) : unitaryGroup Bool ℂ :=
  if f z then oneQubitRobustZeroUnitary t c else
    rotUnitary (-(Real.pi / 4)) * rotUnitary ((t : ℝ) * (Real.pi / (2 * (t : ℝ)))) *
      rotUnitary (-(Real.pi / 4))

theorem robustZeroBlock_eq_true {n : ℕ} (f : (Fin n → Bool) → Bool) (t : ℕ)
    (c : Fin t → Bool) {z : Fin n → Bool} (hf : f z = true) :
    robustZeroBlock f t c z =
      rotUnitary (-(Real.pi / 4)) *
        oneQubitCoinsUnitaryWithAngle (Real.pi / (2 * (t : ℝ))) c *
        rotUnitary (-(Real.pi / 4)) := by
  rw [robustZeroBlock, hf, ite_eq_left rfl, oneQubitRobustZeroUnitary]

theorem robustZeroBlock_eq_oneQubitRobustZero {n : ℕ} (f : (Fin n → Bool) → Bool) (t : ℕ)
    (c : Fin t → Bool) {z : Fin n → Bool} (hf : f z = true) :
    robustZeroBlock f t c z = oneQubitRobustZeroUnitary t c := by
  rw [robustZeroBlock, hf, ite_eq_left rfl]

theorem robustZeroBlock_eq_false {n : ℕ} (f : (Fin n → Bool) → Bool) (t : ℕ)
    (c : Fin t → Bool) {z : Fin n → Bool} (hf : f z = false) :
    robustZeroBlock f t c z =
      rotUnitary (-(Real.pi / 4)) * rotUnitary ((t : ℝ) * (Real.pi / (2 * (t : ℝ)))) *
        rotUnitary (-(Real.pi / 4)) := by
  rw [robustZeroBlock, hf, ite_eq_right Bool.false_ne_true]

theorem robustZeroBlock_of_false {n : ℕ} (f : (Fin n → Bool) → Bool)
    {t : ℕ} (ht : 0 < t) (c : Fin t → Bool) {z : Fin n → Bool} (hf : f z = false) :
    robustZeroBlock f t c z = 1 := by
  rw [robustZeroBlock, hf, ite_eq_right Bool.false_ne_true, rotUnitary_mul, rotUnitary_mul]
  have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
  have hsum : -(Real.pi / 4) + (t : ℝ) * (Real.pi / (2 * (t : ℝ))) + -(Real.pi / 4) = 0 := by
    field_simp
    ring
  rw [hsum, rotUnitary_zero]

/-- Single-qubit block family for the ideal Boolean oracle `O_f`:
`X` when `f(z) = 1` and `I` when `f(z) = 0`. -/
def boolOracleBlock {n : ℕ} (f : (Fin n → Bool) → Bool) (z : Fin n → Bool) :
    unitaryGroup Bool ℂ :=
  if f z then pauliXUnitary else 1

/-- Coordinate-level characterization of `robustZeroOracleOp f t c` via `robustZeroBlock`. -/
theorem robustZeroOracleOp_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (t : ℕ)
    (c : Fin t → Bool) (Ψ : EuclideanSpace ℂ ((Fin n → Bool) × Bool))
    (z : Fin n → Bool) (s : Bool) :
    (robustZeroOracleOp f t c Ψ).ofLp (z, s) =
      (unitaryEquiv (robustZeroBlock f t c z) (WithLp.toLp 2 fun s' => Ψ.ofLp (z, s'))).ofLp s := by
  have hdecomp : Ψ = ∑ z' : Fin n → Bool,
      prodState (ket z') (WithLp.toLp 2 fun s' => Ψ.ofLp (z', s')) := by
    ext ⟨z₀, s₀⟩
    simp only [WithLp.ofLp_sum, Finset.sum_apply, prodState_apply, ket_apply]
    rw [Finset.sum_eq_single z₀]
    · simp
    · intro z' _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hdecomp]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  have hterm : ∀ z' : Fin n → Bool,
      robustZeroOracleOp f t c (prodState (ket z') (WithLp.toLp 2 fun s' => Ψ.ofLp (z', s'))) =
        prodState (ket z')
          (unitaryEquiv (robustZeroBlock f t c z') (WithLp.toLp 2 fun s' => Ψ.ofLp (z', s'))) := by
    intro z'
    cases hf : f z'
    · rw [robustZeroBlock, hf, ite_eq_right Bool.false_ne_true,
        robustZeroOracleOp, robustZeroOracleUnitary, unitaryEquiv_mul, unitaryEquiv_mul,
        unitaryEquiv_liftRightUnitary_prodState, coinsUnitary_eq,
        coinsUnitaryWithAngle_prodState_ket_of_false f _ c hf,
        unitaryEquiv_liftRightUnitary_prodState]
      simp only [rotOp_eq_unitaryEquiv, unitaryEquiv_mul]
    · rw [robustZeroBlock, hf, ite_eq_left rfl]
      exact robustZeroOracleOp_prodState_of_eval_true f t c hf _
  simp only [hterm, prodState_apply, ket_apply]
  rw [Finset.sum_eq_single z]
  · simp
  · intro z' _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Deterministic auxiliary-register concentration lemma for `F_f^t`:
whenever `0 < t` and `GoodCoins t γ c`, for any auxiliary register `W` and any vector
`Φ : EuclideanSpace ℂ ((Fin n → Bool) × W)` with `‖Φ‖ ≤ 1`,
`‖((F_f^t(c))_{ZS} ⊗ I_W - (O_f)_{ZS} ⊗ I_W) (|Φ⟩_{ZW} ⊗ |0⟩_S)‖ ≤ γ`. -/
theorem norm_zControlledS_robustZero_sub_le {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (f : (Fin n → Bool) → Bool) {t : ℕ} (ht : 0 < t) {γ : ℝ} (hγ : 0 ≤ γ)
    {c : Fin t → Bool} (hc : GoodCoins t γ c)
    {Φ : EuclideanSpace ℂ ((Fin n → Bool) × W)} (hΦ : ‖Φ‖ ≤ 1) :
    ‖unitaryEquiv (zControlledSUnitary (W := W) (robustZeroBlock f t c)) (prodState Φ (ket false)) -
      unitaryEquiv (zControlledSUnitary (W := W) (boolOracleBlock f))
        (prodState Φ (ket false))‖ ≤ γ := by
  set d := oneQubitRobustZeroKet t c - ket true
  have hd_le : ‖d‖ ≤ γ := (norm_oneQubitRobustZeroKet_sub_ket_true_le ht c).trans hc.le
  have hsq : ‖unitaryEquiv (zControlledSUnitary (W := W) (robustZeroBlock f t c))
        (prodState Φ (ket false)) -
      unitaryEquiv (zControlledSUnitary (W := W) (boolOracleBlock f))
        (prodState Φ (ket false))‖ ^ 2 ≤ ‖Φ‖ ^ 2 * ‖d‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type]
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun zw _ => ?_
    obtain ⟨z, w⟩ := zw
    have hslice : (WithLp.toLp 2 fun s' => (prodState Φ (ket false)).ofLp ((z, w), s')) =
        Φ.ofLp (z, w) • ket false := by
      ext s'
      simp [prodState_apply]
    cases hf : f z
    · have hzero : ∀ s : Bool,
          (unitaryEquiv (zControlledSUnitary (W := W) (robustZeroBlock f t c))
              (prodState Φ (ket false)) -
            unitaryEquiv (zControlledSUnitary (W := W) (boolOracleBlock f))
              (prodState Φ (ket false))).ofLp ((z, w), s) = 0 := by
        intro s
        rw [PiLp.sub_apply, unitaryEquiv_zControlledSUnitary_apply,
          unitaryEquiv_zControlledSUnitary_apply, robustZeroBlock_of_false f ht c hf,
          boolOracleBlock, hf, ite_eq_right Bool.false_ne_true, sub_self]
      simp only [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
      positivity
    · have hval : ∀ s : Bool,
          (unitaryEquiv (zControlledSUnitary (W := W) (robustZeroBlock f t c))
              (prodState Φ (ket false)) -
            unitaryEquiv (zControlledSUnitary (W := W) (boolOracleBlock f))
              (prodState Φ (ket false))).ofLp ((z, w), s) =
          Φ.ofLp (z, w) * d.ofLp s := by
        intro s
        rw [PiLp.sub_apply, unitaryEquiv_zControlledSUnitary_apply,
          unitaryEquiv_zControlledSUnitary_apply, hslice, map_smul, map_smul,
          robustZeroBlock, boolOracleBlock, hf, ite_eq_left rfl, ite_eq_left rfl,
          ← pauliXOp_eq_unitaryEquiv, pauliXOp_ket, Bool.not_false]
        change (Φ.ofLp (z, w) • oneQubitRobustZeroKet t c).ofLp s -
            (Φ.ofLp (z, w) • ket true).ofLp s = _
        simp only [PiLp.smul_apply, smul_eq_mul, d, PiLp.sub_apply]
        ring
      simp only [hval, norm_mul, mul_pow, ← Finset.mul_sum]
      exact le_rfl
  have hle_sq : ‖unitaryEquiv (zControlledSUnitary (W := W) (robustZeroBlock f t c))
        (prodState Φ (ket false)) -
      unitaryEquiv (zControlledSUnitary (W := W) (boolOracleBlock f))
        (prodState Φ (ket false))‖ ^ 2 ≤ γ ^ 2 := by
    have hΦsq : ‖Φ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg Φ]
    have hdsq : ‖d‖ ^ 2 ≤ γ ^ 2 := by nlinarith [norm_nonneg d]
    nlinarith [sq_nonneg ‖d‖]
  nlinarith [norm_nonneg (unitaryEquiv (zControlledSUnitary (W := W) (robustZeroBlock f t c))
      (prodState Φ (ket false)) -
    unitaryEquiv (zControlledSUnitary (W := W) (boolOracleBlock f))
      (prodState Φ (ket false)))]

/-- Deterministic version of Lemma 4.11 on `(Z × S)` for any subnormalized `|φ⟩_Z`. -/
theorem norm_robustZeroOracle_sub_le_of_good {n : ℕ} (f : (Fin n → Bool) → Bool)
    {t : ℕ} (ht : 0 < t) {γ : ℝ} (hγ : 0 ≤ γ)
    {c : Fin t → Bool} (hc : GoodCoins t γ c)
    {φ : EuclideanSpace ℂ (Fin n → Bool)} (hφ : ‖φ‖ ≤ 1) :
    ‖robustZeroOracleOp f t c (prodState φ (ket false)) -
      boolOracleOp f (prodState φ (ket false))‖ ≤ γ := by
  let Φ : EuclideanSpace ℂ ((Fin n → Bool) × Unit) := WithLp.toLp 2 fun zw => φ.ofLp zw.1
  have hΦ_norm : ‖Φ‖ = ‖φ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    simp [Φ]
  have hmain := norm_zControlledS_robustZero_sub_le (W := Unit) f ht hγ hc (hΦ_norm ▸ hφ)
  have hnorm_eq :
      ‖robustZeroOracleOp f t c (prodState φ (ket false)) -
        boolOracleOp f (prodState φ (ket false))‖ =
      ‖unitaryEquiv (zControlledSUnitary (W := Unit) (robustZeroBlock f t c))
          (prodState Φ (ket false)) -
        unitaryEquiv (zControlledSUnitary (W := Unit) (boolOracleBlock f))
          (prodState Φ (ket false))‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    congr 1
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun s _ => ?_
    congr 2
    rw [PiLp.sub_apply, PiLp.sub_apply, robustZeroOracleOp_apply,
      unitaryEquiv_zControlledSUnitary_apply, unitaryEquiv_zControlledSUnitary_apply,
      boolOracleOp_apply]
    have hslice_eq : (WithLp.toLp 2 fun s' => (prodState φ (ket false)).ofLp (z, s')) =
        (WithLp.toLp 2 fun s' => (prodState Φ (ket false)).ofLp ((z, ()), s')) := by
      ext s'; simp [prodState_apply, Φ]
    rw [hslice_eq]
    congr 1
    have hbool : (prodState φ (ket false)).ofLp (z, xor s (f z)) =
        (unitaryEquiv (boolOracleBlock f z)
          (WithLp.toLp 2 fun s' => (prodState Φ (ket false)).ofLp ((z, ()), s'))).ofLp s := by
      cases hf : f z
      · simp [boolOracleBlock, hf, unitaryEquiv_one, prodState_apply, Φ]
      · rw [boolOracleBlock, hf, ite_eq_left rfl, ← pauliXOp_eq_unitaryEquiv, pauliXOp_apply]
        simp [prodState_apply, Φ]
    exact hbool
  rw [hnorm_eq]
  exact hmain

/-- **Lemma 4.11 (`lem:robust-0-oracle-concentration-all`, `main.tex:814-839`)**:
Let `t ≥ (3/2) π² ln(2 δ⁻¹) / γ²` with `γ > 0` and `0 < δ ≤ 1`. Then with probability at least
`1 - δ`, simultaneously for every quantum state `|φ⟩` (`‖φ‖ ≤ 1`),
`‖(F_f^t - O_f) |φ, 0⟩‖ ≤ γ`. -/
theorem prob_norm_robustZeroOracle_sub_le {n : ℕ} (f : (Fin n → Bool) → Bool)
    {t : ℕ} {γ δ : ℝ} (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ht_bound : (3 / 2 : ℝ) * Real.pi ^ 2 * Real.log (2 * δ⁻¹) / γ ^ 2 ≤ (t : ℝ)) :
    1 - δ ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toOuterMeasure
      {c : Fin t → Bool |
        ∀ φ : EuclideanSpace ℂ (Fin n → Bool), ‖φ‖ ≤ 1 →
          ‖robustZeroOracleOp f t c (prodState φ (ket false)) -
            boolOracleOp f (prodState φ (ket false))‖ ≤ γ}).toReal := by
  have hlog_pos : 0 < Real.log (2 * δ⁻¹) := by
    apply Real.log_pos
    have : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
    linarith
  have ht : 0 < t := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) ht_bound)
  refine (prob_goodCoins hγ hδ0 hδ1 ht_bound).trans ?_
  apply ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
  apply MeasureTheory.OuterMeasure.mono
  intro c hc φ hφ
  exact norm_robustZeroOracle_sub_le_of_good f ht (le_of_lt hγ) hc hφ

/-! ### Circuit `G_f^t` (`alg:robust-full-oracle`) and Theorem 4.12 (`thm:bound-full-state`) -/

/-- Two-qubit CNOT unitary on `(B × S)` controlled by `S` with target `B`:
`|b, s⟩ ↦ |b ⊕ s, s⟩`. -/
def cnotBSUnitary : unitaryGroup (Bool × Bool) ℂ :=
  ⟨Matrix.of fun p q => if p.1 = xor q.1 q.2 ∧ p.2 = q.2 then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext ⟨b₁, s₁⟩ ⟨b₂, s₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
      Fintype.sum_bool]
    cases b₁ <;> cases s₁ <;> cases b₂ <;> cases s₂ <;> simp⟩

theorem unitaryEquiv_cnotBSUnitary_apply (ψ : EuclideanSpace ℂ (Bool × Bool)) (b s : Bool) :
    (unitaryEquiv cnotBSUnitary ψ).ofLp (b, s) = ψ.ofLp (xor b s, s) := by
  rw [unitaryEquiv_apply]
  change ((Matrix.of fun p q => if p.1 = xor q.1 q.2 ∧ p.2 = q.2 then 1 else 0) *ᵥ ψ.ofLp)
    (b, s) = _
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  cases b <;> cases s <;> simp

/-- Two-qubit unitary `R M L K` on `(B × S)` describing the action of `G_f^t(c₁, c₂)` on the
`(B, S)` pair whenever `f(z) = 1`:
`(I_B ⊗ X_S) · (I_B ⊗ F_1(c₂)) · (I_B ⊗ X_S) · CNOT_{S → B} · (I_B ⊗ F_1(c₁))`. -/
noncomputable def twoQubitRobustTrueUnitary (t : ℕ) (c₁ c₂ : Fin t → Bool) :
    unitaryGroup (Bool × Bool) ℂ :=
  liftRightUnitary Bool pauliXUnitary *
    liftRightUnitary Bool (oneQubitRobustZeroUnitary t c₂) *
    liftRightUnitary Bool pauliXUnitary *
    cnotBSUnitary *
    liftRightUnitary Bool (oneQubitRobustZeroUnitary t c₁)

/-- Single-qubit-pair block of `G_f^t(c₁, c₂)` at a given `f(z) ∈ Bool`:
when `f(z) = true`, it applies `twoQubitRobustTrueUnitary t c₁ c₂`; when `f(z) = false`, it
applies the same circuit with `F_0(c)` (which equals `1` for `t ≥ 1`). -/
noncomputable def twoQubitRobustBlock (t : ℕ) (c₁ c₂ : Fin t → Bool) (bit : Bool) :
    unitaryGroup (Bool × Bool) ℂ :=
  let F0 := rotUnitary (-(Real.pi / 4)) * rotUnitary ((t : ℝ) * (Real.pi / (2 * (t : ℝ)))) *
    rotUnitary (-(Real.pi / 4))
  if bit then twoQubitRobustTrueUnitary t c₁ c₂
  else
    liftRightUnitary Bool pauliXUnitary *
      liftRightUnitary Bool F0 *
      liftRightUnitary Bool pauliXUnitary *
      cnotBSUnitary *
      liftRightUnitary Bool F0

theorem twoQubitRobustBlock_true (t : ℕ) (c₁ c₂ : Fin t → Bool) :
    twoQubitRobustBlock t c₁ c₂ true = twoQubitRobustTrueUnitary t c₁ c₂ := by rfl

theorem twoQubitRobustTrueUnitary_eq (t : ℕ) (c₁ c₂ : Fin t → Bool) :
    twoQubitRobustTrueUnitary t c₁ c₂ =
      liftRightUnitary Bool pauliXUnitary *
        liftRightUnitary Bool (oneQubitRobustZeroUnitary t c₂) *
        liftRightUnitary Bool pauliXUnitary *
        cnotBSUnitary *
        liftRightUnitary Bool (oneQubitRobustZeroUnitary t c₁) := by rfl

theorem twoQubitRobustBlock_false_eq (t : ℕ) (c₁ c₂ : Fin t → Bool) :
    let F0 := rotUnitary (-(Real.pi / 4)) * rotUnitary ((t : ℝ) * (Real.pi / (2 * (t : ℝ)))) *
      rotUnitary (-(Real.pi / 4))
    twoQubitRobustBlock t c₁ c₂ false =
      liftRightUnitary Bool pauliXUnitary *
        liftRightUnitary Bool F0 *
        liftRightUnitary Bool pauliXUnitary *
        cnotBSUnitary *
        liftRightUnitary Bool F0 := by rfl

theorem twoQubitRobustBlock_false {t : ℕ} (ht : 0 < t) (c₁ c₂ : Fin t → Bool) :
    twoQubitRobustBlock t c₁ c₂ false = cnotBSUnitary := by
  -- Note: on |b, 0⟩, CNOT_{S→B} acts as identity! Wait: check `G_f^t` for f(z) = 0!
  -- When f(z) = 0, F_f^t = I, so G_f^t = X_S · I · X_S · CNOT_{S→B} · I = CNOT_{S→B}!
  -- And on |b, 0⟩_BS, CNOT_{S→B} |b, 0⟩ = |b ⊕ 0, 0⟩ = |b, 0⟩ = (O_f ⊗ I_S) |b, 0⟩!
  rw [twoQubitRobustBlock, ite_eq_right Bool.false_ne_true]
  have hF0 : rotUnitary (-(Real.pi / 4)) * rotUnitary ((t : ℝ) * (Real.pi / (2 * (t : ℝ)))) *
      rotUnitary (-(Real.pi / 4)) = 1 := by
    rw [rotUnitary_mul, rotUnitary_mul]
    have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
    have hsum : -(Real.pi / 4) + (t : ℝ) * (Real.pi / (2 * (t : ℝ))) + -(Real.pi / 4) = 0 := by
      field_simp
      ring
    rw [hsum, rotUnitary_zero]
  rw [hF0, liftRightUnitary_one, mul_one, mul_one, liftRightUnitary_mul,
    pauliXUnitary_mul_self, liftRightUnitary_one, one_mul]

/-- Exact error bound on the 2-qubit block `twoQubitRobustTrueUnitary t c₁ c₂` acting on
`|ψ⟩_B ⊗ |0⟩_S`: if `GoodCoins t (γ/2) c₁` and `GoodCoins t (γ/2) c₂`, then
`‖twoQubitRobustTrueUnitary t c₁ c₂ (|ψ⟩ ⊗ |0⟩) - (X |ψ⟩ ⊗ |0⟩)‖ ≤ γ * ‖ψ‖`. -/
theorem norm_twoQubitRobustTrue_sub_le {t : ℕ} (ht : 0 < t) {γ : ℝ}
    {c₁ c₂ : Fin t → Bool} (hc₁ : GoodCoins t (γ / 2) c₁) (hc₂ : GoodCoins t (γ / 2) c₂)
    (ψ : EuclideanSpace ℂ Bool) :
    ‖unitaryEquiv (twoQubitRobustTrueUnitary t c₁ c₂) (prodState ψ (ket false)) -
      prodState (pauliXOp ψ) (ket false)‖ ≤ γ * ‖ψ‖ := by
  let K := liftRightUnitary Bool (oneQubitRobustZeroUnitary t c₁)
  let K0 := liftRightUnitary Bool pauliXUnitary
  let L := cnotBSUnitary
  let X_S := liftRightUnitary Bool pauliXUnitary
  let M := liftRightUnitary Bool (oneQubitRobustZeroUnitary t c₂) * X_S
  let M0 := liftRightUnitary Bool pauliXUnitary * X_S
  let R := X_S
  have hG : twoQubitRobustTrueUnitary t c₁ c₂ = R * M * L * K := by
    simp only [twoQubitRobustTrueUnitary, R, M, L, K, X_S, mul_assoc]
  have hideal : unitaryEquiv (R * M0 * L * K0) (prodState ψ (ket false)) =
      prodState (pauliXOp ψ) (ket false) := by
    have hM0 : M0 = 1 := by
      simp only [M0, X_S, liftRightUnitary_mul, pauliXUnitary_mul_self, liftRightUnitary_one]
    rw [hM0, mul_one, unitaryEquiv_mul, unitaryEquiv_mul,
      unitaryEquiv_liftRightUnitary_prodState, ← pauliXOp_eq_unitaryEquiv, pauliXOp_ket,
      Bool.not_false]
    have hL : unitaryEquiv L (prodState ψ (ket true)) = prodState (pauliXOp ψ) (ket true) := by
      ext ⟨b, s⟩
      rw [unitaryEquiv_cnotBSUnitary_apply, prodState_apply, prodState_apply, pauliXOp_apply]
      cases s <;> simp [ket_apply]
    rw [hL, unitaryEquiv_liftRightUnitary_prodState, ← pauliXOp_eq_unitaryEquiv, pauliXOp_ket,
      Bool.not_true]
  -- Telescope: R M L K - R M0 L K0 = R M L (K - K0) + R (M - M0) L K0
  have hterm1 : ‖unitaryEquiv (R * M * L * K) (prodState ψ (ket false)) -
      unitaryEquiv (R * M * L * K0) (prodState ψ (ket false))‖ ≤ (γ / 2) * ‖ψ‖ := by
    rw [unitaryEquiv_mul (R * M * L) K, unitaryEquiv_mul (R * M * L) K0, ← map_sub,
      LinearIsometryEquiv.norm_map, unitaryEquiv_liftRightUnitary_prodState,
      unitaryEquiv_liftRightUnitary_prodState, ← pauliXOp_eq_unitaryEquiv, pauliXOp_ket,
      Bool.not_false]
    change ‖prodState ψ (oneQubitRobustZeroKet t c₁) - prodState ψ (ket true)‖ ≤ _
    have hsub : prodState ψ (oneQubitRobustZeroKet t c₁) - prodState ψ (ket true) =
        prodState ψ (oneQubitRobustZeroKet t c₁ - ket true) := by
      ext ⟨b, s⟩; simp [prodState_apply, mul_sub]
    rw [hsub, norm_prodState, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((norm_oneQubitRobustZeroKet_sub_ket_true_le ht c₁).trans hc₁.le) (norm_nonneg ψ)
  have hterm2 : ‖unitaryEquiv (R * M * L * K0) (prodState ψ (ket false)) -
      unitaryEquiv (R * M0 * L * K0) (prodState ψ (ket false))‖ ≤ (γ / 2) * ‖ψ‖ := by
    have hLK0 : unitaryEquiv (L * K0) (prodState ψ (ket false)) =
        prodState (pauliXOp ψ) (ket true) := by
      rw [unitaryEquiv_mul, unitaryEquiv_liftRightUnitary_prodState, ← pauliXOp_eq_unitaryEquiv,
        pauliXOp_ket, Bool.not_false]
      ext ⟨b, s⟩
      rw [unitaryEquiv_cnotBSUnitary_apply, prodState_apply, prodState_apply, pauliXOp_apply]
      cases s <;> simp [ket_apply]
    have hrew1 : R * M * L * K0 = R * (M * (L * K0)) := by simp [mul_assoc]
    have hrew2 : R * M0 * L * K0 = R * (M0 * (L * K0)) := by simp [mul_assoc]
    rw [hrew1, hrew2, unitaryEquiv_mul R (M * (L * K0)), unitaryEquiv_mul R (M0 * (L * K0)),
      ← map_sub, LinearIsometryEquiv.norm_map, unitaryEquiv_mul M (L * K0),
      unitaryEquiv_mul M0 (L * K0), hLK0]
    simp only [M, M0, X_S, unitaryEquiv_mul, unitaryEquiv_liftRightUnitary_prodState,
      ← pauliXOp_eq_unitaryEquiv, pauliXOp_ket, Bool.not_true, Bool.not_false]
    change ‖prodState (pauliXOp ψ) (oneQubitRobustZeroKet t c₂) -
      prodState (pauliXOp ψ) (ket true)‖ ≤ _
    have hsub : prodState (pauliXOp ψ) (oneQubitRobustZeroKet t c₂) -
        prodState (pauliXOp ψ) (ket true) =
        prodState (pauliXOp ψ) (oneQubitRobustZeroKet t c₂ - ket true) := by
      ext ⟨b, s⟩; simp [prodState_apply, mul_sub]
    rw [hsub, norm_prodState, LinearIsometryEquiv.norm_map, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((norm_oneQubitRobustZeroKet_sub_ket_true_le ht c₂).trans hc₂.le) (norm_nonneg ψ)
  rw [hG, ← hideal]
  calc ‖unitaryEquiv (R * M * L * K) (prodState ψ (ket false)) -
          unitaryEquiv (R * M0 * L * K0) (prodState ψ (ket false))‖
      = ‖(unitaryEquiv (R * M * L * K) (prodState ψ (ket false)) -
            unitaryEquiv (R * M * L * K0) (prodState ψ (ket false))) +
          (unitaryEquiv (R * M * L * K0) (prodState ψ (ket false)) -
            unitaryEquiv (R * M0 * L * K0) (prodState ψ (ket false)))‖ := by abel_nf
    _ ≤ ‖unitaryEquiv (R * M * L * K) (prodState ψ (ket false)) -
            unitaryEquiv (R * M * L * K0) (prodState ψ (ket false))‖ +
          ‖unitaryEquiv (R * M * L * K0) (prodState ψ (ket false)) -
            unitaryEquiv (R * M0 * L * K0) (prodState ψ (ket false))‖ := norm_add_le _ _
    _ ≤ (γ / 2) * ‖ψ‖ + (γ / 2) * ‖ψ‖ := add_le_add hterm1 hterm2
    _ = γ * ‖ψ‖ := by ring

/-- **Circuit `G_f^t` for Boolean functions (`alg:robust-full-oracle`, `main.tex:605-619, 850`)**:
acts on `((Z × B) × S)` by applying `twoQubitRobustBlock t c₁ c₂ (f z)` to `(B, S)` controlled
by `z ∈ Z`. -/
noncomputable def robustFullOracleUnitary {n : ℕ} (f : (Fin n → Bool) → Bool)
    (t : ℕ) (c₁ c₂ : Fin t → Bool) :
    unitaryGroup (((Fin n → Bool) × Bool) × Bool) ℂ :=
  ⟨Matrix.of fun p q =>
      if p.1.1 = q.1.1 then
        (twoQubitRobustBlock t c₁ c₂ (f p.1.1) : Matrix (Bool × Bool) (Bool × Bool) ℂ)
          (p.1.2, p.2) (q.1.2, q.2)
      else 0, by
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
        have hU : (twoQubitRobustBlock t c₁ c₂ (f z₁) : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
            (twoQubitRobustBlock t c₁ c₂ (f z₁) : Matrix (Bool × Bool) (Bool × Bool) ℂ)ᴴ = 1 :=
          Matrix.mem_unitaryGroup_iff.mp (twoQubitRobustBlock t c₁ c₂ (f z₁)).2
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

/-- Circuit `G_f^t(c₁, c₂)` as a linear isometry equivalence on `((Z × B) × S)`. -/
noncomputable def robustFullOracleOp {n : ℕ} (f : (Fin n → Bool) → Bool)
    (t : ℕ) (c₁ c₂ : Fin t → Bool) :
    EuclideanSpace ℂ (((Fin n → Bool) × Bool) × Bool) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (((Fin n → Bool) × Bool) × Bool) :=
  unitaryEquiv (robustFullOracleUnitary f t c₁ c₂)

theorem robustFullOracleOp_apply {n : ℕ} (f : (Fin n → Bool) → Bool)
    (t : ℕ) (c₁ c₂ : Fin t → Bool)
    (Ψ : EuclideanSpace ℂ (((Fin n → Bool) × Bool) × Bool))
    (z : Fin n → Bool) (b s : Bool) :
    (robustFullOracleOp f t c₁ c₂ Ψ).ofLp ((z, b), s) =
      (unitaryEquiv (twoQubitRobustBlock t c₁ c₂ (f z))
        (WithLp.toLp 2 fun bs => Ψ.ofLp ((z, bs.1), bs.2))).ofLp (b, s) := by
  rw [robustFullOracleOp, unitaryEquiv_apply, unitaryEquiv_apply]
  change ((Matrix.of fun p q =>
      if p.1.1 = q.1.1 then
        (twoQubitRobustBlock t c₁ c₂ (f p.1.1) : Matrix (Bool × Bool) (Bool × Bool) ℂ)
          (p.1.2, p.2) (q.1.2, q.2)
      else 0) *ᵥ Ψ.ofLp) ((z, b), s) = _
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext s'
    rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_comm]
    simp [mulVec, dotProduct, Fintype.sum_prod_type]
  · intro z' _ hne
    have hne' : z ≠ z' := Ne.symm hne
    simp [hne']
  · intro h
    exact absurd (Finset.mem_univ z) h

/-- `zControlledSUnitary (robustZeroBlock f t c)` acts on registers `(Z, S)` identically to
`robustZeroOracleOp f t c` (and as identity on the `B` register). -/
theorem zControlledSUnitary_robustZeroBlock_eq_robustZeroOracleOp {n : ℕ}
    (f : (Fin n → Bool) → Bool) (t : ℕ) (c : Fin t → Bool)
    (Ψ : EuclideanSpace ℂ (((Fin n → Bool) × Bool) × Bool))
    (z : Fin n → Bool) (b s : Bool) :
    (unitaryEquiv (zControlledSUnitary (W := Bool) (robustZeroBlock f t c)) Ψ).ofLp ((z, b), s) =
      (robustZeroOracleOp f t c
        (WithLp.toLp 2 fun zs => Ψ.ofLp ((zs.1, b), zs.2))).ofLp (z, s) := by
  rw [unitaryEquiv_zControlledSUnitary_apply, robustZeroOracleOp_apply]

/-- Gate-level circuit decomposition of `G_f^t` (`alg:robust-full-oracle`, `main.tex:605-619`):
`G_f^t(c₁, c₂)` equals `(I_{ZB} ⊗ X_S) · ((F_f^t(c₂))_{ZS} ⊗ I_B) · (I_{ZB} ⊗ X_S) ·
(I_Z ⊗ CNOT_{S → B}) · ((F_f^t(c₁))_{ZS} ⊗ I_B)`. -/
theorem robustFullOracleOp_eq_circuit {n : ℕ} (f : (Fin n → Bool) → Bool)
    (t : ℕ) (c₁ c₂ : Fin t → Bool)
    (Ψ : EuclideanSpace ℂ (((Fin n → Bool) × Bool) × Bool)) :
    let xS := unitaryEquiv (liftRightUnitary ((Fin n → Bool) × Bool) pauliXUnitary)
    let f1 := unitaryEquiv (zControlledSUnitary (W := Bool) (robustZeroBlock f t c₁))
    let f2 := unitaryEquiv (zControlledSUnitary (W := Bool) (robustZeroBlock f t c₂))
    let cnot : EuclideanSpace ℂ (((Fin n → Bool) × Bool) × Bool) →
        EuclideanSpace ℂ (((Fin n → Bool) × Bool) × Bool) :=
      fun Φ => WithLp.toLp 2 fun p => Φ.ofLp ((p.1.1, xor p.1.2 p.2), p.2)
    robustFullOracleOp f t c₁ c₂ Ψ = xS (f2 (xS (cnot (f1 Ψ)))) := by
  intro xS f1 f2 cnot
  have hliftRight : ∀ (U : unitaryGroup Bool ℂ)
      (Φ : EuclideanSpace ℂ (((Fin n → Bool) × Bool) × Bool)) (z : Fin n → Bool) (b s : Bool),
      (unitaryEquiv (liftRightUnitary ((Fin n → Bool) × Bool) U) Φ).ofLp ((z, b), s) =
        (unitaryEquiv (liftRightUnitary Bool U)
          (WithLp.toLp 2 fun bs => Φ.ofLp ((z, bs.1), bs.2))).ofLp (b, s) := by
    intro U Φ z b s
    rw [unitaryEquiv_apply, unitaryEquiv_apply, coe_liftRightUnitary, coe_liftRightUnitary,
      mulVec, dotProduct, mulVec, dotProduct]
    have hL : ∑ x : ((Fin n → Bool) × Bool) × Bool,
        ((1 : Matrix ((Fin n → Bool) × Bool) ((Fin n → Bool) × Bool) ℂ) ⊗ₖ
          (U : Matrix Bool Bool ℂ)) ((z, b), s) x * Φ.ofLp x =
        ∑ s' : Bool, (U : Matrix Bool Bool ℂ) s s' * Φ.ofLp ((z, b), s') := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (z, b)]
      · simp [Matrix.kroneckerMap_apply]
      · intro zb _ hzb; simp [Matrix.kroneckerMap_apply, Ne.symm hzb]
      · intro h; exact absurd (Finset.mem_univ (z, b)) h
    have hR : ∑ x : Bool × Bool,
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ (U : Matrix Bool Bool ℂ)) (b, s) x *
          Φ.ofLp ((z, x.1), x.2) =
        ∑ s' : Bool, (U : Matrix Bool Bool ℂ) s s' * Φ.ofLp ((z, b), s') := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
      · simp [Matrix.kroneckerMap_apply]
      · intro b' _ hb; simp [Matrix.kroneckerMap_apply, Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ b) h
    exact hL.trans hR.symm
  have hfiber_z : ∀ (V : (Fin n → Bool) → unitaryGroup Bool ℂ)
      (Φ : EuclideanSpace ℂ (((Fin n → Bool) × Bool) × Bool)) (z : Fin n → Bool) (b s : Bool),
      (unitaryEquiv (zControlledSUnitary (W := Bool) V) Φ).ofLp ((z, b), s) =
        (unitaryEquiv (liftRightUnitary Bool (V z))
          (WithLp.toLp 2 fun bs => Φ.ofLp ((z, bs.1), bs.2))).ofLp (b, s) := by
    intro V Φ z b s
    rw [unitaryEquiv_zControlledSUnitary_apply, unitaryEquiv_apply, unitaryEquiv_apply,
      coe_liftRightUnitary, mulVec, dotProduct, mulVec, dotProduct]
    symm
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
    · simp [Matrix.kroneckerMap_apply]
    · intro b' _ hb; simp [Matrix.kroneckerMap_apply, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ b) h
  have hcnot_z : ∀ (Φ : EuclideanSpace ℂ (((Fin n → Bool) × Bool) × Bool))
      (z : Fin n → Bool) (b s : Bool),
      (cnot Φ).ofLp ((z, b), s) =
        (unitaryEquiv cnotBSUnitary
          (WithLp.toLp 2 fun bs => Φ.ofLp ((z, bs.1), bs.2))).ofLp (b, s) := by
    intro Φ z b s
    rw [unitaryEquiv_cnotBSUnitary_apply]
  ext ⟨⟨z, b⟩, s⟩
  rw [robustFullOracleOp_apply]
  have hblock : twoQubitRobustBlock t c₁ c₂ (f z) =
      liftRightUnitary Bool pauliXUnitary *
        liftRightUnitary Bool (robustZeroBlock f t c₂ z) *
        liftRightUnitary Bool pauliXUnitary *
        cnotBSUnitary *
        liftRightUnitary Bool (robustZeroBlock f t c₁ z) := by
    cases hfz : f z
    · rw [twoQubitRobustBlock_false_eq, robustZeroBlock_eq_false f t c₁ hfz,
        robustZeroBlock_eq_false f t c₂ hfz]
    · rw [twoQubitRobustBlock_true, twoQubitRobustTrueUnitary_eq,
        robustZeroBlock_eq_oneQubitRobustZero f t c₁ hfz,
        robustZeroBlock_eq_oneQubitRobustZero f t c₂ hfz]
  rw [hblock]
  simp only [unitaryEquiv_mul, xS, f1, f2]
  rw [hliftRight]
  refine congrArg (fun v => (unitaryEquiv (liftRightUnitary Bool pauliXUnitary) v).ofLp (b, s)) ?_
  ext ⟨b₁, s₁⟩
  rw [hfiber_z]
  refine congrArg (fun v =>
    (unitaryEquiv (liftRightUnitary Bool (robustZeroBlock f t c₂ z)) v).ofLp (b₁, s₁)) ?_
  ext ⟨b₂, s₂⟩
  rw [hliftRight]
  refine congrArg (fun v =>
    (unitaryEquiv (liftRightUnitary Bool pauliXUnitary) v).ofLp (b₂, s₂)) ?_
  ext ⟨b₃, s₃⟩
  rw [hcnot_z]
  refine congrArg (fun v => (unitaryEquiv cnotBSUnitary v).ofLp (b₃, s₃)) ?_
  ext ⟨b₄, s₄⟩
  rw [hfiber_z]

/-- Deterministic version of Theorem 4.12 (`thm:bound-full-state`): whenever `0 < t` and both
coin sequences `c₁, c₂` satisfy `GoodCoins t (γ / 2)`, for every `|φ⟩_{ZB}` with `‖φ‖ ≤ 1`,
`‖(G_f^t(c₁, c₂) - ((O_f)_{ZB} ⊗ I_S)) (|φ⟩_{ZB} ⊗ |0⟩_S)‖ ≤ γ`. -/
theorem norm_robustFullOracle_sub_le_of_good {n : ℕ} (f : (Fin n → Bool) → Bool)
    {t : ℕ} (ht : 0 < t) {γ : ℝ} (hγ : 0 ≤ γ)
    {c₁ c₂ : Fin t → Bool} (hc₁ : GoodCoins t (γ / 2) c₁) (hc₂ : GoodCoins t (γ / 2) c₂)
    {φ : EuclideanSpace ℂ ((Fin n → Bool) × Bool)} (hφ : ‖φ‖ ≤ 1) :
    ‖robustFullOracleOp f t c₁ c₂ (prodState φ (ket false)) -
      unitaryEquiv (liftLeftUnitary Bool (boolOracleUnitary f)) (prodState φ (ket false))‖ ≤ γ := by
  have hsq : ‖robustFullOracleOp f t c₁ c₂ (prodState φ (ket false)) -
      unitaryEquiv (liftLeftUnitary Bool (boolOracleUnitary f)) (prodState φ (ket false))‖ ^ 2 ≤
      γ ^ 2 * ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    let ψz : EuclideanSpace ℂ Bool := WithLp.toLp 2 fun b => φ.ofLp (z, b)
    have hslice : (WithLp.toLp 2 fun bs : Bool × Bool =>
        (prodState φ (ket false)).ofLp ((z, bs.1), bs.2)) = prodState ψz (ket false) := by
      ext ⟨b, s⟩
      simp [prodState_apply, ψz]
    have hnorm_ψz : ∑ b : Bool, ‖φ.ofLp (z, b)‖ ^ 2 = ‖ψz‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    rw [hnorm_ψz]
    cases hf : f z
    · have hzero : ∀ (b s : Bool),
          (robustFullOracleOp f t c₁ c₂ (prodState φ (ket false)) -
            unitaryEquiv (liftLeftUnitary Bool (boolOracleUnitary f))
              (prodState φ (ket false))).ofLp ((z, b), s) = 0 := by
        intro b s
        rw [PiLp.sub_apply, robustFullOracleOp_apply, hslice, hf,
          twoQubitRobustBlock_false ht c₁ c₂, unitaryEquiv_cnotBSUnitary_apply,
          unitaryEquiv_liftLeftUnitary_prodState, prodState_apply, prodState_apply,
          ← boolOracleOp_eq_unitaryEquiv, boolOracleOp_apply, hf, Bool.xor_false]
        cases s <;> simp [ket_apply, ψz]
      simp only [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
      positivity
    · have hterm : ∀ (b s : Bool),
          (robustFullOracleOp f t c₁ c₂ (prodState φ (ket false)) -
            unitaryEquiv (liftLeftUnitary Bool (boolOracleUnitary f))
              (prodState φ (ket false))).ofLp ((z, b), s) =
          (unitaryEquiv (twoQubitRobustTrueUnitary t c₁ c₂) (prodState ψz (ket false)) -
            prodState (pauliXOp ψz) (ket false)).ofLp (b, s) := by
        intro b s
        rw [PiLp.sub_apply, PiLp.sub_apply, robustFullOracleOp_apply, hslice, hf,
          twoQubitRobustBlock, ite_eq_left rfl, unitaryEquiv_liftLeftUnitary_prodState,
          prodState_apply, prodState_apply, ← boolOracleOp_eq_unitaryEquiv, boolOracleOp_apply,
          hf, Bool.xor_true, pauliXOp_apply]
      simp only [hterm]
      have hsum_eq : ∑ b : Bool, ∑ s : Bool,
          ‖(unitaryEquiv (twoQubitRobustTrueUnitary t c₁ c₂) (prodState ψz (ket false)) -
            prodState (pauliXOp ψz) (ket false)).ofLp (b, s)‖ ^ 2 =
          ‖unitaryEquiv (twoQubitRobustTrueUnitary t c₁ c₂) (prodState ψz (ket false)) -
            prodState (pauliXOp ψz) (ket false)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [hsum_eq]
      have hb := norm_twoQubitRobustTrue_sub_le ht hc₁ hc₂ ψz
      have hsq' : (γ * ‖ψz‖) ^ 2 = γ ^ 2 * ‖ψz‖ ^ 2 := mul_pow γ ‖ψz‖ 2
      nlinarith [norm_nonneg (unitaryEquiv (twoQubitRobustTrueUnitary t c₁ c₂)
        (prodState ψz (ket false)) - prodState (pauliXOp ψz) (ket false)),
        mul_nonneg hγ (norm_nonneg ψz)]
  have hΦsq : ‖φ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg φ]
  have hle_sq : ‖robustFullOracleOp f t c₁ c₂ (prodState φ (ket false)) -
      unitaryEquiv (liftLeftUnitary Bool (boolOracleUnitary f)) (prodState φ (ket false))‖ ^ 2 ≤
      γ ^ 2 := by
    nlinarith [sq_nonneg γ]
  nlinarith [norm_nonneg (robustFullOracleOp f t c₁ c₂ (prodState φ (ket false)) -
    unitaryEquiv (liftLeftUnitary Bool (boolOracleUnitary f)) (prodState φ (ket false)))]

/-- **Theorem 4.12 (`thm:bound-full-state`, `main.tex:844-903`)**:
Let `t ≥ 6 π² ln(4 δ⁻¹) / γ²` (`γ > 0`, `0 < δ ≤ 1`). Over two independent uniform coin
sequences `(c₁, c₂) ∈ {0, 1}^t × {0, 1}^t` (making `2t` calls to `O_{f,1/2}`), with probability
at least `1 - δ`, simultaneously for every state `|φ⟩_{ZB}` (`‖φ‖ ≤ 1`),
`‖(G_f^t(c₁, c₂) - ((O_f)_{ZB} ⊗ I_S)) (|φ⟩_{ZB} ⊗ |0⟩_S)‖ ≤ γ`. -/
theorem prob_norm_robustFullOracle_sub_le {n : ℕ} (f : (Fin n → Bool) → Bool)
    {t : ℕ} {γ δ : ℝ} (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ht_bound : 6 * Real.pi ^ 2 * Real.log (4 * δ⁻¹) / γ ^ 2 ≤ (t : ℝ)) :
    1 - δ ≤ ((Cslib.Probability.PMF.uniformOfFintype
        ((Fin t → Bool) × (Fin t → Bool))).toOuterMeasure
      {p : (Fin t → Bool) × (Fin t → Bool) |
        ∀ φ : EuclideanSpace ℂ ((Fin n → Bool) × Bool), ‖φ‖ ≤ 1 →
          ‖robustFullOracleOp f t p.1 p.2 (prodState φ (ket false)) -
            unitaryEquiv (liftLeftUnitary Bool (boolOracleUnitary f))
              (prodState φ (ket false))‖ ≤ γ}).toReal := by
  have hγ2 : 0 < γ / 2 := by positivity
  have hδ2_pos : 0 < δ / 2 := by positivity
  have hδ2_le : δ / 2 ≤ 1 := by linarith
  have ht_half : (3 / 2 : ℝ) * Real.pi ^ 2 * Real.log (2 * (δ / 2)⁻¹) / (γ / 2) ^ 2 ≤ (t : ℝ) := by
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
  -- Union bound over the two independent runs `c₁` and `c₂`.
  let μ := Cslib.Probability.PMF.uniformOfFintype ((Fin t → Bool) × (Fin t → Bool))
  let E₁ : Set ((Fin t → Bool) × (Fin t → Bool)) := {p | GoodCoins t (γ / 2) p.1}
  let E₂ : Set ((Fin t → Bool) × (Fin t → Bool)) := {p | GoodCoins t (γ / 2) p.2}
  have hgood_single := prob_goodCoins hγ2 hδ2_pos hδ2_le ht_half
  have hE1 : (μ.toOuterMeasure E₁ᶜ).toReal ≤ δ / 2 := by
    have hmap : μ.toOuterMeasure E₁ =
        (Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toOuterMeasure
          {c | GoodCoins t (γ / 2) c} := by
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
          {c | GoodCoins t (γ / 2) c} := by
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
  exact norm_robustFullOracle_sub_le_of_good f ht (le_of_lt hγ) hp1 hp2 hφ

end Papers.arxiv_2411_04931
