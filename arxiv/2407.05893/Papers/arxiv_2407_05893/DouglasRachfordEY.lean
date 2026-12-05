module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, Dirk A. Lorenz, Emanuele
   Naldi, "A general framework for inexact splitting algorithms with relative errors and
   applications to Chambolle-Pock and Davis-Yin methods", arXiv:2407.05893,
   https://arxiv.org/abs/2407.05893. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05893.DegenerateHPE

import Mathlib.Tactic.FinCases

/-!
# Inexact Douglas–Rachford (Eckstein–Yao) Splitting via Degenerate HPE

Formalization of Section 3.1 of Alves–Lorenz–Naldi (`arXiv:2407.05893`), lines 728–826:

- Block monotone operator `drBlockOp` and skew-symmetric linear part `drSkewCLM`, maximal
  monotonicity (`isMaximalMonotone_drBlockOp`), and equivalence of its zero set with
  `zeroSet (opAdd A₁ A₂)` (`mem_zeroSet_drBlockOp_iff`,
  `exists_mem_zeroSet_drBlockOp_of_mem_zeroSet_opAdd`, `\eqref{eq:2op_problem}`).
- Factorization operator `drFactorC`, its adjoint `drFactorC_adjoint`, injectivity, adjoint
  surjectivity, and unconditional proofs under standard Lean axioms of admissibility
  (`isAdmissiblePreconditioner_drBlock`) and Lipschitz invertibility
  (`isSingleValuedInvOn_drBlock`) for `\eqref{eq:A_block_DR}`.
- `EcksteinYaoIter`, resolvent and difference-update equivalences,
  exact reduction `EcksteinYaoIter.toReducedHPEIter` to `ReducedHPEIter`, and weak convergence
  `thm_eckstein_yao_weak_conv` of both `x₁Tilde` and `x₂Tilde` to a shared zero of `A₁ + A₂`.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2407_05893

/-! ### Block Douglas–Rachford Operator and Admissible Preconditioner -/

section DRBlock

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "H₃" => PiLp 2 (fun _ : Fin 3 ↦ H)

/-- Skew-symmetric continuous linear map on $H^3$ mapping $(x_1, x_2, q) \mapsto
(x_2 - q, -x_1 + q, x_1 - x_2)$. -/
noncomputable def drSkewCLM : H₃ →L[ℝ] H₃ where
  toFun x := WithLp.toLp 2 ![x 1 - x 2, -x 0 + x 2, x 0 - x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> abel
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [smul_sub, smul_add]
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ H)).comp <| continuous_pi fun i ↦ by
    fin_cases i
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ H) 1).sub
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ H) 2)
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ H) 0).neg.add
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ H) 2)
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ H) 0).sub
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ H) 1)

/-- Definitional unfolding of `drSkewCLM`. -/
theorem drSkewCLM_def (x : H₃) :
    drSkewCLM x = WithLp.toLp 2 ![x 1 - x 2, -x 0 + x 2, x 0 - x 1] :=
  rfl

/-- First coordinate of `drSkewCLM x`. -/
@[simp, grind =]
theorem drSkewCLM_apply_zero (x : H₃) : drSkewCLM x 0 = x 1 - x 2 :=
  rfl

/-- Second coordinate of `drSkewCLM x`. -/
@[simp, grind =]
theorem drSkewCLM_apply_one (x : H₃) : drSkewCLM x 1 = -x 0 + x 2 :=
  rfl

/-- Third coordinate of `drSkewCLM x`. -/
@[simp, grind =]
theorem drSkewCLM_apply_two (x : H₃) : drSkewCLM x 2 = x 0 - x 1 :=
  rfl

/-- Explicit tuple formula for `drSkewCLM x`. -/
theorem drSkewCLM_apply (x : H₃) :
    drSkewCLM x = WithLp.toLp 2 ![x 1 - x 2, -x 0 + x 2, x 0 - x 1] :=
  rfl

/-- Skew-symmetry of `drSkewCLM`: $\langle x, S x \rangle = 0$ for all $x \in H^3$. -/
theorem inner_drSkewCLM_self (x : H₃) : ⟪x, drSkewCLM x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, drSkewCLM_apply_zero, drSkewCLM_apply_one, drSkewCLM_apply_two,
    inner_sub_right, inner_add_right, inner_neg_right]
  rw [real_inner_comm (x 1) (x 0), real_inner_comm (x 2) (x 0), real_inner_comm (x 2) (x 1)]
  ring

/-- The block monotone operator on $H^3$ associated with Douglas–Rachford splitting for `A₁`, `A₂`
with step parameter `τ`:
$(x_1, x_2, q) \mapsto (\tau A_1 x_1 + x_2 - q, -x_1 + \tau A_2 x_2 + q, x_1 - x_2)$. -/
noncomputable def drBlockOp (τ : ℝ) (A₁ A₂ : H → Set H) : H₃ → Set H₃ :=
  MonotoneOperator.opAdd
    (MonotoneOperator.prodOp
      ![MonotoneOperator.opSmul τ A₁, MonotoneOperator.opSmul τ A₂, MonotoneOperator.ofFun 0])
    (MonotoneOperator.ofFun drSkewCLM)

/-- Definitional unfolding of `drBlockOp`. -/
theorem drBlockOp_def (τ : ℝ) (A₁ A₂ : H → Set H) :
    drBlockOp τ A₁ A₂ =
      MonotoneOperator.opAdd
        (MonotoneOperator.prodOp
          ![MonotoneOperator.opSmul τ A₁, MonotoneOperator.opSmul τ A₂, MonotoneOperator.ofFun 0])
        (MonotoneOperator.ofFun drSkewCLM) :=
  rfl

/-- Coordinatewise membership characterization of `drBlockOp τ A₁ A₂`. -/
@[simp, grind =]
theorem mem_drBlockOp_iff {τ : ℝ} {A₁ A₂ : H → Set H} {u y : H₃} :
    y ∈ drBlockOp τ A₁ A₂ u ↔
      (∃ v₁ ∈ A₁ (u 0), τ • v₁ + (u 1 - u 2) = y 0) ∧
      (∃ v₂ ∈ A₂ (u 1), τ • v₂ + (-u 0 + u 2) = y 1) ∧
      u 0 - u 1 = y 2 := by
  simp only [drBlockOp_def, MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_prodOp_iff,
    MonotoneOperator.mem_ofFun_iff]
  constructor
  · rintro ⟨w, hw, s, rfl, hy⟩
    have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      MonotoneOperator.mem_opSmul_iff, MonotoneOperator.mem_ofFun_iff, Pi.zero_apply] at h0 h1 h2
    obtain ⟨v₁, hv₁, hw0⟩ := h0
    obtain ⟨v₂, hv₂, hw1⟩ := h1
    rw [← hy]
    refine ⟨⟨v₁, hv₁, ?_⟩, ⟨v₂, hv₂, ?_⟩, ?_⟩
    · simp [PiLp.add_apply, hw0]
    · simp [PiLp.add_apply, hw1]
    · simp [PiLp.add_apply, h2]
  · rintro ⟨⟨v₁, hv₁, hy0⟩, ⟨v₂, hv₂, hy1⟩, hy2⟩
    refine ⟨WithLp.toLp 2 ![τ • v₁, τ • v₂, (0 : H)], fun i ↦ ?_, drSkewCLM u, rfl, ?_⟩
    · fin_cases i
      · exact ⟨v₁, hv₁, rfl⟩
      · exact ⟨v₂, hv₂, rfl⟩
      · rfl
    · ext i
      fin_cases i <;> dsimp only
      · simpa [PiLp.add_apply] using hy0
      · simpa [PiLp.add_apply] using hy1
      · simpa [PiLp.add_apply] using hy2

/-- Maximal monotonicity of the block Douglas–Rachford operator `drBlockOp τ A₁ A₂` when `τ > 0`
and `A₁`, `A₂` are maximally monotone on a real Hilbert space. -/
theorem isMaximalMonotone_drBlockOp [CompleteSpace H] {τ : ℝ} (hτ : 0 < τ)
    {A₁ A₂ : H → Set H} (hA₁ : MonotoneOperator.IsMaximalMonotone A₁)
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂) :
    MonotoneOperator.IsMaximalMonotone (drBlockOp τ A₁ A₂) := by
  have hprod : MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.prodOp
        ![MonotoneOperator.opSmul τ A₁, MonotoneOperator.opSmul τ A₂,
          MonotoneOperator.ofFun 0]) := by
    refine MonotoneOperator.IsMaximalMonotone.prodOp fun i ↦ ?_
    fin_cases i
    · exact hA₁.opSmul hτ
    · exact hA₂.opSmul hτ
    · exact MonotoneOperator.isMaximalMonotone_zero
  exact hprod.add_continuousLinearMap fun x ↦ (inner_drSkewCLM_self x).ge

/-- Characterization of zeros of `drBlockOp τ A₁ A₂` for `τ ≠ 0`. -/
theorem mem_zeroSet_drBlockOp_iff {τ : ℝ} (hτ : τ ≠ 0) {A₁ A₂ : H → Set H} {u : H₃} :
    u ∈ MonotoneOperator.zeroSet (drBlockOp τ A₁ A₂) ↔
      u 0 = u 1 ∧ ∃ v ∈ A₁ (u 0), -v ∈ A₂ (u 1) ∧ u 2 = u 0 + τ • v := by
  rw [MonotoneOperator.mem_zeroSet_iff, mem_drBlockOp_iff]
  simp only [PiLp.zero_apply]
  constructor
  · rintro ⟨⟨v₁, hv₁, h0⟩, ⟨v₂, hv₂, h1⟩, h2⟩
    have hu01 : u 0 = u 1 := sub_eq_zero.mp h2
    have hsum : τ • (v₁ + v₂) = 0 := by
      rw [smul_add]
      calc τ • v₁ + τ • v₂
          = (τ • v₁ + (u 1 - u 2)) + (τ • v₂ + (-u 0 + u 2)) := by rw [hu01]; abel
        _ = 0 + 0 := by rw [h0, h1]
        _ = 0 := add_zero 0
    have hv_sum : v₁ + v₂ = 0 := (smul_eq_zero.mp hsum).resolve_left hτ
    have hv₂_eq : v₂ = -v₁ := eq_neg_of_add_eq_zero_right hv_sum
    have hu2 : u 2 = u 0 + τ • v₁ := by
      rw [← hu01] at h0
      exact (sub_eq_zero.mp (by rw [← h0]; abel)).symm
    exact ⟨hu01, v₁, hv₁, hv₂_eq ▸ hv₂, hu2⟩
  · rintro ⟨hu01, v, hv₁, hv₂, hu2⟩
    refine ⟨⟨v, hv₁, ?_⟩, ⟨-v, hv₂, ?_⟩, sub_eq_zero.mpr hu01⟩
    · rw [← hu01, hu2]; abel
    · rw [hu2, smul_neg]; abel

/-- Any zero `u` of `drBlockOp τ A₁ A₂` (with `τ ≠ 0`) has `u 0 = u 1` solving `0 ∈ (A₁ + A₂) x`.
-/
theorem mem_zeroSet_opAdd_of_mem_zeroSet_drBlockOp {τ : ℝ} (hτ : τ ≠ 0)
    {A₁ A₂ : H → Set H} {u : H₃}
    (hu : u ∈ MonotoneOperator.zeroSet (drBlockOp τ A₁ A₂)) :
    u 0 = u 1 ∧ u 0 ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A₁ A₂) := by
  obtain ⟨hu01, v, hv₁, hv₂, _⟩ := (mem_zeroSet_drBlockOp_iff hτ).mp hu
  refine ⟨hu01, ?_⟩
  rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
  exact ⟨v, hv₁, -v, hu01 ▸ hv₂, add_neg_cancel v⟩

/-- Every solution `x` to `0 ∈ (A₁ + A₂) x` lifts to a zero `(x, x, q)` of `drBlockOp τ A₁ A₂`.
-/
theorem exists_mem_zeroSet_drBlockOp_of_mem_zeroSet_opAdd (τ : ℝ)
    {A₁ A₂ : H → Set H} {x : H}
    (hx : x ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A₁ A₂)) :
    ∃ q : H, WithLp.toLp 2 ![x, x, q] ∈ MonotoneOperator.zeroSet (drBlockOp τ A₁ A₂) := by
  rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff] at hx
  obtain ⟨v₁, hv₁, v₂, hv₂, hv_sum⟩ := hx
  refine ⟨x + τ • v₁, ?_⟩
  rw [MonotoneOperator.mem_zeroSet_iff, mem_drBlockOp_iff]
  have hv₂_eq : v₂ = -v₁ := eq_neg_of_add_eq_zero_right hv_sum
  refine ⟨⟨v₁, hv₁, ?_⟩, ⟨v₂, hv₂, ?_⟩, ?_⟩ <;>
    simp [hv₂_eq, smul_neg]

/-- Equivalence of nonemptiness between the zero sets of `drBlockOp τ A₁ A₂` and `opAdd A₁ A₂`
when `τ ≠ 0`. -/
theorem nonempty_zeroSet_drBlockOp_iff {τ : ℝ} (hτ : τ ≠ 0) {A₁ A₂ : H → Set H} :
    (MonotoneOperator.zeroSet (drBlockOp τ A₁ A₂)).Nonempty ↔
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A₁ A₂)).Nonempty := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u 0, (mem_zeroSet_opAdd_of_mem_zeroSet_drBlockOp hτ hu).2⟩
  · rintro ⟨x, hx⟩
    obtain ⟨q, hq⟩ := exists_mem_zeroSet_drBlockOp_of_mem_zeroSet_opAdd τ hx
    exact ⟨WithLp.toLp 2 ![x, x, q], hq⟩

/-- The bounded linear factorization operator $\mathcal{C} : H \to_L H^3$,
$z \mapsto (z, -z, z)$. -/
noncomputable def drFactorC : H →L[ℝ] H₃ where
  toFun z := WithLp.toLp 2 ![z, -z, z]
  map_add' z₁ z₂ := by
    ext i
    fin_cases i <;> simp; abel
  map_smul' c z := by
    ext i
    fin_cases i <;> simp [smul_neg]
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ H)).comp <| continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_id
    · exact continuous_neg
    · exact continuous_id

/-- Definitional unfolding of `drFactorC`. -/
theorem drFactorC_def (z : H) : drFactorC z = WithLp.toLp 2 ![z, -z, z] :=
  rfl

/-- First coordinate of `drFactorC z`. -/
@[simp, grind =]
theorem drFactorC_apply_zero (z : H) : drFactorC z 0 = z :=
  rfl

/-- Second coordinate of `drFactorC z`. -/
@[simp, grind =]
theorem drFactorC_apply_one (z : H) : drFactorC z 1 = -z :=
  rfl

/-- Third coordinate of `drFactorC z`. -/
@[simp, grind =]
theorem drFactorC_apply_two (z : H) : drFactorC z 2 = z :=
  rfl

/-- Explicit tuple formula for `drFactorC z`. -/
theorem drFactorC_apply (z : H) : drFactorC z = WithLp.toLp 2 ![z, -z, z] :=
  rfl

/-- The factorization map `drFactorC : H →L[ℝ] H₃` is injective. -/
theorem injective_drFactorC : Function.Injective (drFactorC (H := H)) := by
  intro z₁ z₂ hz
  have h0 := congrArg (fun x : H₃ ↦ x 0) hz
  simpa using h0

section HilbertFactorC

variable [CompleteSpace H]

/-- Explicit formula for the adjoint of `drFactorC`:
$\mathcal{C}^*(x_1, x_2, q) = x_1 - x_2 + q$. -/
@[simp]
theorem drFactorC_adjoint (x : H₃) : (drFactorC (H := H)).adjoint x = x 0 - x 1 + x 2 := by
  let CAdj : H₃ →L[ℝ] H :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ H) 0 - PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ H) 1 +
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ H) 2
  have hAdj : (drFactorC (H := H)).adjoint = CAdj := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro u z
    change ⟪u 0 - u 1 + u 2, z⟫_ℝ = ⟪u, drFactorC z⟫_ℝ
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Fin.isValue, drFactorC_apply_zero, drFactorC_apply_one, drFactorC_apply_two,
      inner_add_left, inner_sub_left, inner_neg_right]
    ring
  rw [hAdj]
  rfl

/-- Surjectivity of $\mathcal{C}^*$. -/
theorem surjective_drFactorC_adjoint :
    Function.Surjective (drFactorC (H := H)).adjoint := by
  intro w
  refine ⟨WithLp.toLp 2 ![w, (0 : H), (0 : H)], ?_⟩
  simp

/-- Explicit formula for $\mathcal{M} = \mathcal{C}\mathcal{C}^*$ on $H^3$. -/
theorem drFactorC_comp_adjoint_apply (x : H₃) :
    (drFactorC.comp drFactorC.adjoint) x =
      WithLp.toLp 2 ![x 0 - x 1 + x 2, -(x 0 - x 1 + x 2), x 0 - x 1 + x 2] := by
  rw [ContinuousLinearMap.comp_apply, drFactorC_adjoint, drFactorC_apply]

/-- Triangular characterization of `precondMap` for $\mathcal{M} = \mathcal{C}\mathcal{C}^*$ and
`drBlockOp τ A₁ A₂`: $(\mathcal{M} + \mathcal{A})(x_1, x_2, q) =
(x_1 + \tau A_1 x_1, -2 x_1 + x_2 + \tau A_2 x_2, 2 x_1 - 2 x_2 + q)$. -/
theorem mem_precondMap_drBlockOp_iff {τ : ℝ} {A₁ A₂ : H → Set H} {y u : H₃} :
    y ∈ precondMap (drFactorC.comp drFactorC.adjoint) (drBlockOp τ A₁ A₂) u ↔
      (∃ v₁ ∈ A₁ (u 0), u 0 + τ • v₁ = y 0) ∧
      (∃ v₂ ∈ A₂ (u 1), u 1 + τ • v₂ = y 1 + (2 : ℝ) • u 0) ∧
      u 2 = y 2 - (2 : ℝ) • u 0 + (2 : ℝ) • u 1 := by
  rw [mem_precondMap_iff, mem_drBlockOp_iff]
  simp only [PiLp.sub_apply, drFactorC_comp_adjoint_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine exists_congr fun v₁ ↦ and_congr Iff.rfl ?_
    constructor <;> intro h
    · rw [eq_add_of_sub_eq h.symm]; abel
    · rw [← h]; abel
  · refine exists_congr fun v₂ ↦ and_congr Iff.rfl ?_
    have h2 : (2 : ℝ) • u 0 = u 0 + u 0 := two_smul ℝ (u 0)
    constructor <;> intro h
    · rw [eq_add_of_sub_eq h.symm, h2]; abel
    · have h' : y 1 = u 1 + τ • v₂ - (2 : ℝ) • u 0 := eq_sub_of_add_eq h.symm
      rw [h', h2]; abel
  · have h20 : (2 : ℝ) • u 0 = u 0 + u 0 := two_smul ℝ (u 0)
    have h21 : (2 : ℝ) • u 1 = u 1 + u 1 := two_smul ℝ (u 1)
    constructor <;> intro h
    · rw [eq_add_of_sub_eq h.symm, h20, h21]; abel
    · rw [h, h20, h21]; abel

/-- Resolvent characterization of the triangular system $(\mathcal{M} + \mathcal{A}) u \ni y$
when `τ > 0` and `A₁`, `A₂` are maximally monotone. -/
theorem mem_precondMap_drBlockOp_iff_resolvent {τ : ℝ} (hτ : 0 < τ)
    {A₁ A₂ : H → Set H} (hA₁ : MonotoneOperator.IsMaximalMonotone A₁)
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂) {y u : H₃} :
    y ∈ precondMap (drFactorC.comp drFactorC.adjoint) (drBlockOp τ A₁ A₂) u ↔
      u 0 = MonotoneOperator.resolvent A₁ τ (y 0) ∧
      u 1 = MonotoneOperator.resolvent A₂ τ (y 1 + (2 : ℝ) • u 0) ∧
      u 2 = y 2 - (2 : ℝ) • u 0 + (2 : ℝ) • u 1 := by
  rw [mem_precondMap_drBlockOp_iff]
  rw [← hA₁.eq_resolvent_iff hτ, ← hA₂.eq_resolvent_iff hτ]

/-- Unconditional admissibility of $\mathcal{M} = \mathcal{C}\mathcal{C}^*$ for
`drBlockOp τ A₁ A₂` whenever `τ > 0` and `A₁`, `A₂` are maximally monotone. -/
theorem isAdmissiblePreconditioner_drBlock {τ : ℝ} (hτ : 0 < τ)
    {A₁ A₂ : H → Set H} (hA₁ : MonotoneOperator.IsMaximalMonotone A₁)
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂) :
    IsAdmissiblePreconditioner (drFactorC.comp drFactorC.adjoint) (drBlockOp τ A₁ A₂) := by
  refine ⟨isPositive_comp_adjoint (drFactorC (H := H)), fun x ↦ ?_⟩
  let y : H₃ := (drFactorC.comp drFactorC.adjoint) x
  let u₀ : H := MonotoneOperator.resolvent A₁ τ (y 0)
  let u₁ : H := MonotoneOperator.resolvent A₂ τ (y 1 + (2 : ℝ) • u₀)
  let u₂ : H := y 2 - (2 : ℝ) • u₀ + (2 : ℝ) • u₁
  refine ⟨WithLp.toLp 2 ![u₀, u₁, u₂], ?_, ?_⟩
  · dsimp only
    rw [mem_precondMap_drBlockOp_iff_resolvent hτ hA₁ hA₂]
    exact ⟨rfl, rfl, rfl⟩
  · intro u' hu'
    rw [mem_precondMap_drBlockOp_iff_resolvent hτ hA₁ hA₂] at hu'
    obtain ⟨h0, h1, h2⟩ := hu'
    ext i
    fin_cases i
    · exact h0
    · change u' 1 = u₁
      rw [h1, h0]
    · change u' 2 = u₂
      rw [h2, h1, h0]

/-- Unconditional Lipschitz invertibility of $(\mathcal{M} + \mathcal{A})^{-1}$ on its domain
for `drBlockOp τ A₁ A₂` with $\mathcal{M} = \mathcal{C}\mathcal{C}^*$. -/
theorem isSingleValuedInvOn_drBlock {τ : ℝ} (hτ : 0 < τ)
    {A₁ A₂ : H → Set H} (hA₁ : MonotoneOperator.IsMaximalMonotone A₁)
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂) :
    ∃ L : ℝ≥0, IsSingleValuedInvOn (drFactorC.comp drFactorC.adjoint) (drBlockOp τ A₁ A₂) L := by
  refine ⟨10, fun y₁ y₂ u₁ u₂ hy₁ hy₂ ↦ ?_⟩
  rw [mem_precondMap_drBlockOp_iff_resolvent hτ hA₁ hA₂] at hy₁ hy₂
  obtain ⟨h10, h11, h12⟩ := hy₁
  obtain ⟨h20, h21, h22⟩ := hy₂
  have hJ₁ : LipschitzWith 1 (MonotoneOperator.resolvent A₁ τ) :=
    (hA₁.isFirmlyNonexpansive_resolvent hτ).lipschitzWith_one
  have hJ₂ : LipschitzWith 1 (MonotoneOperator.resolvent A₂ τ) :=
    (hA₂.isFirmlyNonexpansive_resolvent hτ).lipschitzWith_one
  have hy_comp : ∀ i : Fin 3, ‖y₁ i - y₂ i‖ ≤ ‖y₁ - y₂‖ := fun i ↦ by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y₁ - y₂) i
  have hbd0 : ‖u₁ 0 - u₂ 0‖ ≤ ‖y₁ - y₂‖ := by
    rw [h10, h20]
    have h := hJ₁.dist_le_mul (y₁ 0) (y₂ 0)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h
    exact h.trans (hy_comp 0)
  have hbd1 : ‖u₁ 1 - u₂ 1‖ ≤ 3 * ‖y₁ - y₂‖ := by
    rw [h11, h21]
    have h := hJ₂.dist_le_mul (y₁ 1 + (2 : ℝ) • u₁ 0) (y₂ 1 + (2 : ℝ) • u₂ 0)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h
    have hsplit : (y₁ 1 + (2 : ℝ) • u₁ 0) - (y₂ 1 + (2 : ℝ) • u₂ 0) =
        (y₁ 1 - y₂ 1) + (2 : ℝ) • (u₁ 0 - u₂ 0) := by
      rw [smul_sub]; abel
    rw [hsplit] at h
    have htri : ‖(y₁ 1 - y₂ 1) + (2 : ℝ) • (u₁ 0 - u₂ 0)‖ ≤
        ‖y₁ 1 - y₂ 1‖ + 2 * ‖u₁ 0 - u₂ 0‖ := by
      calc ‖(y₁ 1 - y₂ 1) + (2 : ℝ) • (u₁ 0 - u₂ 0)‖
          ≤ ‖y₁ 1 - y₂ 1‖ + ‖(2 : ℝ) • (u₁ 0 - u₂ 0)‖ := norm_add_le _ _
        _ = ‖y₁ 1 - y₂ 1‖ + 2 * ‖u₁ 0 - u₂ 0‖ := by rw [norm_smul, Real.norm_ofNat]
    linarith [hy_comp 1]
  have hbd2 : ‖u₁ 2 - u₂ 2‖ ≤ 9 * ‖y₁ - y₂‖ := by
    rw [h12, h22]
    have hsplit : (y₁ 2 - (2 : ℝ) • u₁ 0 + (2 : ℝ) • u₁ 1) -
        (y₂ 2 - (2 : ℝ) • u₂ 0 + (2 : ℝ) • u₂ 1) =
        (y₁ 2 - y₂ 2) - (2 : ℝ) • (u₁ 0 - u₂ 0) + (2 : ℝ) • (u₁ 1 - u₂ 1) := by
      rw [smul_sub, smul_sub]; abel
    rw [hsplit]
    calc ‖(y₁ 2 - y₂ 2) - (2 : ℝ) • (u₁ 0 - u₂ 0) + (2 : ℝ) • (u₁ 1 - u₂ 1)‖
        ≤ ‖(y₁ 2 - y₂ 2) - (2 : ℝ) • (u₁ 0 - u₂ 0)‖ + ‖(2 : ℝ) • (u₁ 1 - u₂ 1)‖ :=
            norm_add_le _ _
      _ ≤ (‖y₁ 2 - y₂ 2‖ + ‖(2 : ℝ) • (u₁ 0 - u₂ 0)‖) + ‖(2 : ℝ) • (u₁ 1 - u₂ 1)‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖y₁ 2 - y₂ 2‖ + 2 * ‖u₁ 0 - u₂ 0‖ + 2 * ‖u₁ 1 - u₂ 1‖ := by
            rw [norm_smul, norm_smul, Real.norm_ofNat]
      _ ≤ ‖y₁ - y₂‖ + 2 * ‖y₁ - y₂‖ + 2 * (3 * ‖y₁ - y₂‖) := by linarith [hy_comp 2]
      _ = 9 * ‖y₁ - y₂‖ := by ring
  have hsq : ‖u₁ - u₂‖ ^ 2 ≤ ((10 : ℝ) * ‖y₁ - y₂‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Fin.isValue, PiLp.sub_apply]
    have h0sq : ‖u₁ 0 - u₂ 0‖ ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd0 2
    have h1sq : ‖u₁ 1 - u₂ 1‖ ^ 2 ≤ (3 * ‖y₁ - y₂‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd1 2
    have h2sq : ‖u₁ 2 - u₂ 2‖ ^ 2 ≤ (9 * ‖y₁ - y₂‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd2 2
    nlinarith [sq_nonneg ‖y₁ - y₂‖]
  simpa using le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (norm_nonneg _))

end HilbertFactorC

end DRBlock

/-! ### Eckstein–Yao Inexact Douglas–Rachford Algorithm and Convergence -/

section EcksteinYao

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "H₃" => PiLp 2 (fun _ : Fin 3 ↦ H)

/-- The inexact Douglas–Rachford (Eckstein–Yao) iteration for operators `A₁`, `A₂`,
with state sequence `w`, approximate resolvent points `x₁Tilde`, `x₂Tilde`, operator selections
`a₁`, `a₂`, step parameter `τ > 0`, and relative tolerance `σ ∈ [0, 1)`. -/
structure EcksteinYaoIter (A₁ A₂ : H → Set H)
    (w x₁Tilde x₂Tilde a₁ a₂ : ℕ → H) (τ σ : ℝ) : Prop where
  tau_pos : 0 < τ
  sigma_nonneg : 0 ≤ σ
  sigma_lt_one : σ < 1
  a₁_mem : ∀ k : ℕ, a₁ (k + 1) ∈ A₁ (x₁Tilde (k + 1))
  a₂_mem : ∀ k : ℕ, a₂ (k + 1) ∈ A₂ (x₂Tilde (k + 1))
  x₂_resolvent : ∀ k : ℕ, x₂Tilde (k + 1) + τ • a₂ (k + 1) = x₁Tilde (k + 1) - τ • a₁ (k + 1)
  error_cond : ∀ k : ℕ,
    ‖x₁Tilde (k + 1) + τ • a₁ (k + 1) - w k‖ ≤ σ * ‖x₂Tilde (k + 1) + τ • a₁ (k + 1) - w k‖
  update : ∀ k : ℕ, w (k + 1) = w k - τ • (a₁ (k + 1) + a₂ (k + 1))

/-- Equivalence between the resolvent inclusion for `x₂Tilde (k + 1)` and evaluation of the
single-valued resolvent `MonotoneOperator.resolvent A₂ τ`. -/
theorem x₂_resolvent_iff_eq_resolvent [CompleteSpace H]
    {A₂ : H → Set H} (hA₂ : MonotoneOperator.IsMaximalMonotone A₂) {τ : ℝ} (hτ : 0 < τ)
    (x₁ x₂ a₁ : H) :
    (∃ a₂ ∈ A₂ x₂, x₂ + τ • a₂ = x₁ - τ • a₁) ↔
      x₂ = MonotoneOperator.resolvent A₂ τ (x₁ - τ • a₁) :=
  (hA₂.eq_resolvent_iff hτ).symm

/-- When `A₂` is maximally monotone, the second iterate in `EcksteinYaoIter` equals the exact
resolvent `J_{τ A₂}(x₁Tilde (k + 1) - τ • a₁ (k + 1))`. -/
theorem EcksteinYaoIter.x₂Tilde_eq_resolvent [CompleteSpace H]
    {A₁ A₂ : H → Set H} (hA₂ : MonotoneOperator.IsMaximalMonotone A₂)
    {w x₁Tilde x₂Tilde a₁ a₂ : ℕ → H} {τ σ : ℝ}
    (hEY : EcksteinYaoIter A₁ A₂ w x₁Tilde x₂Tilde a₁ a₂ τ σ) (k : ℕ) :
    x₂Tilde (k + 1) = MonotoneOperator.resolvent A₂ τ (x₁Tilde (k + 1) - τ • a₁ (k + 1)) :=
  (hA₂.eq_resolvent_iff hEY.tau_pos).mpr ⟨a₂ (k + 1), hEY.a₂_mem k, hEY.x₂_resolvent k⟩

/-- Explicit expression for `a₂ (k + 1)` in `EcksteinYaoIter`. -/
theorem EcksteinYaoIter.a₂_eq_sub
    {A₁ A₂ : H → Set H} {w x₁Tilde x₂Tilde a₁ a₂ : ℕ → H} {τ σ : ℝ}
    (hEY : EcksteinYaoIter A₁ A₂ w x₁Tilde x₂Tilde a₁ a₂ τ σ) (k : ℕ) :
    a₂ (k + 1) = τ⁻¹ • (x₁Tilde (k + 1) - τ • a₁ (k + 1) - x₂Tilde (k + 1)) := by
  have h := hEY.x₂_resolvent k
  have hsmul : τ • a₂ (k + 1) = x₁Tilde (k + 1) - τ • a₁ (k + 1) - x₂Tilde (k + 1) :=
    eq_sub_of_add_eq' h
  rw [← hsmul, inv_smul_smul₀ hEY.tau_pos.ne']

/-- Constructor for `EcksteinYaoIter` from the resolvent step
`x₂Tilde (k + 1) = J_{τ A₂}(x₁Tilde (k + 1) - τ • a₁ (k + 1))`. -/
theorem EcksteinYaoIter.of_resolvent [CompleteSpace H]
    {A₁ A₂ : H → Set H} (hA₂ : MonotoneOperator.IsMaximalMonotone A₂)
    {w x₁Tilde x₂Tilde a₁ : ℕ → H} {τ σ : ℝ}
    (hτ : 0 < τ) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    (ha₁ : ∀ k : ℕ, a₁ (k + 1) ∈ A₁ (x₁Tilde (k + 1)))
    (hx₂ : ∀ k : ℕ,
      x₂Tilde (k + 1) = MonotoneOperator.resolvent A₂ τ (x₁Tilde (k + 1) - τ • a₁ (k + 1)))
    (herr : ∀ k : ℕ,
      ‖x₁Tilde (k + 1) + τ • a₁ (k + 1) - w k‖ ≤ σ * ‖x₂Tilde (k + 1) + τ • a₁ (k + 1) - w k‖)
    (hupd : ∀ k : ℕ, w (k + 1) = w k + x₂Tilde (k + 1) - x₁Tilde (k + 1)) :
    EcksteinYaoIter A₁ A₂ w x₁Tilde x₂Tilde a₁
      (fun k ↦ τ⁻¹ • (x₁Tilde k - τ • a₁ k - x₂Tilde k)) τ σ := by
  refine ⟨hτ, hσ₀, hσ₁, ha₁, ?_, ?_, herr, ?_⟩
  · intro k
    rw [hx₂ k]
    exact hA₂.sub_resolvent_mem hτ (x₁Tilde (k + 1) - τ • a₁ (k + 1))
  · intro k
    rw [smul_inv_smul₀ hτ.ne']
    abel
  · intro k
    rw [smul_add, smul_inv_smul₀ hτ.ne', hupd k]
    abel

/-- Difference form of the `w`-update in `EcksteinYaoIter`:
$w^{k+1} = w^k + \tilde{x}_2^{k+1} - \tilde{x}_1^{k+1}$. -/
theorem EcksteinYaoIter.update_eq_diff
    {A₁ A₂ : H → Set H} {w x₁Tilde x₂Tilde a₁ a₂ : ℕ → H} {τ σ : ℝ}
    (hEY : EcksteinYaoIter A₁ A₂ w x₁Tilde x₂Tilde a₁ a₂ τ σ) (k : ℕ) :
    w (k + 1) = w k + x₂Tilde (k + 1) - x₁Tilde (k + 1) := by
  have hupd := hEY.update k
  have hres := hEY.x₂_resolvent k
  have hsum : τ • (a₁ (k + 1) + a₂ (k + 1)) = x₁Tilde (k + 1) - x₂Tilde (k + 1) := by
    rw [smul_add]
    calc τ • a₁ (k + 1) + τ • a₂ (k + 1)
        = (x₂Tilde (k + 1) + τ • a₂ (k + 1)) + τ • a₁ (k + 1) - x₂Tilde (k + 1) := by abel
      _ = (x₁Tilde (k + 1) - τ • a₁ (k + 1)) + τ • a₁ (k + 1) - x₂Tilde (k + 1) := by rw [hres]
      _ = x₁Tilde (k + 1) - x₂Tilde (k + 1) := by abel
  rw [hupd, hsum]
  abel

/-- Reduction of `EcksteinYaoIter` to a `ReducedHPEIter` for `drFactorC` and `drBlockOp τ A₁ A₂`
with constant stepsizes `lam = fun _ ↦ 1`. -/
theorem EcksteinYaoIter.toReducedHPEIter [CompleteSpace H]
    {A₁ A₂ : H → Set H} {w x₁Tilde x₂Tilde a₁ a₂ : ℕ → H} {τ σ : ℝ}
    (hEY : EcksteinYaoIter A₁ A₂ w x₁Tilde x₂Tilde a₁ a₂ τ σ) :
    ReducedHPEIter drFactorC (drBlockOp τ A₁ A₂) w
      (fun k ↦ x₁Tilde k - x₂Tilde k)
      (fun k ↦ WithLp.toLp 2 ![x₁Tilde k, x₂Tilde k, τ • a₁ k + 2 • x₂Tilde k - x₁Tilde k])
      (fun _ ↦ 1) σ := by
  refine ⟨fun _ ↦ zero_lt_one, hEY.sigma_nonneg, hEY.sigma_lt_one, ?_, ?_, ?_⟩
  · intro k
    rw [drFactorC_apply, mem_drBlockOp_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, and_true]
    refine ⟨⟨a₁ (k + 1), hEY.a₁_mem k, ?_⟩, ⟨a₂ (k + 1), hEY.a₂_mem k, ?_⟩⟩
    · rw [two_smul]
      abel
    · have hres := hEY.x₂_resolvent k
      have ha₂ : τ • a₂ (k + 1) = x₁Tilde (k + 1) - τ • a₁ (k + 1) - x₂Tilde (k + 1) :=
        eq_sub_of_add_eq' hres
      rw [ha₂, two_smul]
      abel
  · intro k
    have hadj : drFactorC.adjoint
        (WithLp.toLp 2
          ![x₁Tilde (k + 1), x₂Tilde (k + 1),
            τ • a₁ (k + 1) + 2 • x₂Tilde (k + 1) - x₁Tilde (k + 1)]) =
        x₂Tilde (k + 1) + τ • a₁ (k + 1) := by
      rw [drFactorC_adjoint]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [two_smul]
      abel
    rw [one_smul, hadj]
    have hlhs : (x₁Tilde (k + 1) - x₂Tilde (k + 1)) + (x₂Tilde (k + 1) + τ • a₁ (k + 1)) - w k =
        x₁Tilde (k + 1) + τ • a₁ (k + 1) - w k := by
      abel
    rw [hlhs]
    exact hEY.error_cond k
  · intro k
    rw [one_smul, hEY.update_eq_diff k]
    abel

/-- Weak convergence of the Eckstein–Yao inexact Douglas–Rachford method:
if `A₁` and `A₂` are maximally monotone on a real Hilbert space `H` with `zeroSet (A₁ + A₂)`
nonempty, then both sequences `x₁Tilde` and `x₂Tilde` generated by `EcksteinYaoIter` converge
weakly to the same solution `xStar` of `0 ∈ A₁ x + A₂ x`. -/
theorem thm_eckstein_yao_weak_conv [CompleteSpace H]
    {A₁ A₂ : H → Set H}
    (hA₁ : MonotoneOperator.IsMaximalMonotone A₁)
    (hA₂ : MonotoneOperator.IsMaximalMonotone A₂)
    (hne : (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A₁ A₂)).Nonempty)
    {w x₁Tilde x₂Tilde a₁ a₂ : ℕ → H} {τ σ : ℝ}
    (hEY : EcksteinYaoIter A₁ A₂ w x₁Tilde x₂Tilde a₁ a₂ τ σ) :
    ∃ xStar : H, xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A₁ A₂) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x₁Tilde k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x₂Tilde k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hA_max : MonotoneOperator.IsMaximalMonotone (drBlockOp τ A₁ A₂) :=
    isMaximalMonotone_drBlockOp hEY.tau_pos hA₁ hA₂
  have hA_ne : (MonotoneOperator.zeroSet (drBlockOp τ A₁ A₂)).Nonempty :=
    (nonempty_zeroSet_drBlockOp_iff hEY.tau_pos.ne').mpr hne
  have hAdm : IsAdmissiblePreconditioner (drFactorC.comp drFactorC.adjoint) (drBlockOp τ A₁ A₂) :=
    isAdmissiblePreconditioner_drBlock hEY.tau_pos hA₁ hA₂
  obtain ⟨L, hLip⟩ := isSingleValuedInvOn_drBlock hEY.tau_pos hA₁ hA₂
  obtain ⟨wStar, -, -, -, huStar_zero, hu_conv⟩ :=
    thm_convergence_reduced_HPE hA_max hA_ne injective_drFactorC surjective_drFactorC_adjoint
      hAdm hEY.toReducedHPEIter ⟨1, zero_lt_one, fun _ ↦ le_rfl⟩
  let uStar : H₃ := precondInvOp (drFactorC.comp drFactorC.adjoint) (drBlockOp τ A₁ A₂)
    (drFactorC wStar)
  have huTilde_weak :
      Tendsto (fun k ↦ toWeakSpace ℝ H₃
        (WithLp.toLp 2 ![x₁Tilde k, x₂Tilde k, τ • a₁ k + 2 • x₂Tilde k - x₁Tilde k]))
        atTop (𝓝 (toWeakSpace ℝ H₃ uStar)) :=
    hu_conv L hLip
  obtain ⟨hu01, hxStar⟩ := mem_zeroSet_opAdd_of_mem_zeroSet_drBlockOp hEY.tau_pos.ne' huStar_zero
  have hx1 : Tendsto (fun k ↦ toWeakSpace ℝ H (x₁Tilde k)) atTop
      (𝓝 (toWeakSpace ℝ H (uStar 0))) := by
    simpa using tendsto_toWeakSpace_clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ H) 0) huTilde_weak
  have hx2 : Tendsto (fun k ↦ toWeakSpace ℝ H (x₂Tilde k)) atTop
      (𝓝 (toWeakSpace ℝ H (uStar 1))) := by
    simpa using tendsto_toWeakSpace_clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ H) 1) huTilde_weak
  rw [← hu01] at hx2
  exact ⟨uStar 0, hxStar, hx1, hx2⟩

end EcksteinYao

end Papers.arxiv_2407_05893

end
