module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Radvand, Alireza Talebpour, Homa
   Khosravian, "A Quantum Optimization Algorithm for Optimal Electric Vehicle Charging Station
   Placement for Intercity Trips", arXiv:2410.16231 (v3), https://arxiv.org/abs/2410.16231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Papers.arxiv_2410_16231.Corridor

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Validity Circuits for Single Corridors and Multi-Path Networks

Formalizes Section 6.1 (`sec:path`, `main.tex` lines 242–385) of Tina Radvand, Alireza Talebpour,
and Homa Khosravian, *"A Quantum Optimization Algorithm for Optimal Electric Vehicle Charging
Station Placement for Intercity Trips"* (`arXiv:2410.16231v3`), under standard Lean axioms.

## Main declarations

- **Reversible permutation unitaries**: `permQubitUnitary`, `permQubitUnitary_ket`,
  `permQubitUnitary_symm`, `permQubitUnitary_trans`, `RegSpace`, `regKet`, `permRegUnitary`,
  `regQubitEquiv`, `flipWiresPerm`, `mcnotPerm`, `seqPerm`.
- **Single-path initialization (Section 5.1.1, Fig. 10, Eq. (29))**: `SinglePathWire`,
  `card_singlePathWire`, `initPathWire`, `regHadamardWire`, `singlePathInitUnitary`,
  `singlePathInitUnitary_ket_zero`, `singlePathInitUnitary_four_ket_zero`.
- **Isolated-station detection, labeling, and ancilla restoration (Sections 5.1.2–5.1.4,
  Figs. 11–14)**: `not_mem_accessibleFinset_self`, `isolatedNodeBool`, `tripValidBool`,
  `detectNodeIsolationPerm`, `detectNodeIsolationPerm_mul_self`, `isolatedDetectionUnitary`,
  `labelingUnitary`, `restorationUnitary`, `restorationUnitary_eq_symm`, `singlePathValidCircuit`,
  `singlePathValidCircuit_ket`, `corridor_singlePathValidCircuit_marks_optimal`.
- **Multi-path network validity circuit (Section 5.1.4, Fig. 15, line 877)**:
  `NetworkValidWire`, `networkValid_qubitCount`, `feasiblePlacementBool`, `networkInitWire`,
  `networkValidUnitary`, `networkValidUnitary_symm`, `networkValidUnitary_ket`.

## Source correspondence

- `main.tex`, Section 6.1 (`sec:path`, lines 242–385):
  - Initialization (`fig:initial`): `singlePathInitUnitary`, `singlePathInitUnitary_ket_zero`,
    `singlePathInitUnitary_four_ket_zero`.
  - Isolated station detection (`fig:isolated`): `detectNodeIsolationPerm`,
    `isolatedDetectionUnitary`.
  - Labeling (`fig:labeling`): `labelingUnitary`.
  - Restoration & network validity (`fig:restoration`, `fig:Measuring`, `fig:NetworkValid`):
    `restorationUnitary`, `singlePathValidCircuit`, `networkValid_qubitCount`,
    `networkValidUnitary`, `networkValidUnitary_ket`.
-/

public section

namespace Papers.arxiv_2410_16231

open scoped BigOperators InnerProductSpace
open QuantumInformation

/-! ### Section 1: Reversible Permutation Unitaries and Multi-Wire Register Spaces -/

/-- Unitary operator on `QubitSpace m` induced by `π : Equiv.Perm (Fin m → Bool)`. -/
noncomputable def permQubitUnitary {m : ℕ} (π : Equiv.Perm (Fin m → Bool)) :
    QubitSpace m ≃ₗᵢ[ℂ] QubitSpace m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ π

lemma permQubitUnitary_def {m : ℕ} (π : Equiv.Perm (Fin m → Bool)) :
    permQubitUnitary π = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ π := by rfl

@[simp]
lemma permQubitUnitary_apply {m : ℕ} (π : Equiv.Perm (Fin m → Bool)) (ψ : QubitSpace m)
    (x : Fin m → Bool) : (permQubitUnitary π ψ).ofLp x = ψ.ofLp (π.symm x) := by rfl

/-- Action of `permQubitUnitary π` on a computational basis ket `ket x`. -/
@[simp]
theorem permQubitUnitary_ket {m : ℕ} (π : Equiv.Perm (Fin m → Bool)) (x : Fin m → Bool) :
    permQubitUnitary π (ket x) = ket (π x) := by
  ext y; simp [ket_apply, Equiv.symm_apply_eq]

/-- Adjoint/inverse of `permQubitUnitary π` equals `permQubitUnitary π.symm`. -/
@[simp]
theorem permQubitUnitary_symm {m : ℕ} (π : Equiv.Perm (Fin m → Bool)) :
    (permQubitUnitary π).symm = permQubitUnitary π.symm := by
  rw [permQubitUnitary_def, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl

/-- Sequential composition of classical permutations induces sequential composition of unitaries. -/
theorem permQubitUnitary_trans {m : ℕ} (π₁ π₂ : Equiv.Perm (Fin m → Bool)) :
    permQubitUnitary (π₁.trans π₂) = (permQubitUnitary π₁).trans (permQubitUnitary π₂) := by
  ext ψ x; rfl

/-- Multi-qubit Hilbert space $\ell^2(\alpha \to \mathrm{Bool}, \mathbb{C})$ over wire type `α`. -/
abbrev RegSpace (α : Type*) : Type _ :=
  EuclideanSpace ℂ (α → Bool)

/-- Computational basis ket $|x\rangle \in \mathrm{RegSpace}(\alpha)$ for `x : α → Bool`. -/
noncomputable def regKet {α : Type*} [Fintype α] (x : α → Bool) : RegSpace α :=
  EuclideanSpace.single x 1

lemma regKet_def {α : Type*} [Fintype α] (x : α → Bool) :
    regKet x = EuclideanSpace.single x 1 := by rfl

@[simp]
lemma regKet_apply {α : Type*} [Fintype α] (x y : α → Bool) :
    (regKet x).ofLp y = if y = x then 1 else 0 := by simp [regKet_def]

@[simp]
lemma norm_regKet {α : Type*} [Fintype α] [DecidableEq α] (x : α → Bool) : ‖regKet x‖ = 1 := by
  simp [regKet_def]

/-- Reversible permutation unitary on `RegSpace α` induced by `π : Equiv.Perm (α → Bool)`. -/
noncomputable def permRegUnitary {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm (α → Bool)) : RegSpace α ≃ₗᵢ[ℂ] RegSpace α :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ π

lemma permRegUnitary_def {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm (α → Bool)) :
    permRegUnitary π = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ π := by rfl

@[simp]
lemma permRegUnitary_apply {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm (α → Bool))
    (ψ : RegSpace α) (x : α → Bool) : (permRegUnitary π ψ).ofLp x = ψ.ofLp (π.symm x) := by rfl

@[simp]
theorem permRegUnitary_regKet {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm (α → Bool))
    (x : α → Bool) : permRegUnitary π (regKet x) = regKet (π x) := by
  ext y; simp [regKet_apply, Equiv.symm_apply_eq]

@[simp]
theorem permRegUnitary_symm {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm (α → Bool)) :
    (permRegUnitary π).symm = permRegUnitary π.symm := by
  rw [permRegUnitary_def, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl

theorem permRegUnitary_trans {α : Type*} [Fintype α] [DecidableEq α]
    (π₁ π₂ : Equiv.Perm (α → Bool)) :
    permRegUnitary (π₁.trans π₂) = (permRegUnitary π₁).trans (permRegUnitary π₂) := by
  ext ψ x; rfl

/-- Canonical unitary identification between `RegSpace α` and `QubitSpace m` via `e : α ≃ Fin m`. -/
noncomputable def regQubitEquiv {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (e : α ≃ Fin m) :
    RegSpace α ≃ₗᵢ[ℂ] QubitSpace m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr e (Equiv.refl Bool))

@[simp]
lemma regQubitEquiv_apply {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (e : α ≃ Fin m)
    (ψ : RegSpace α) (y : Fin m → Bool) : (regQubitEquiv e ψ).ofLp y = ψ.ofLp (y ∘ e) := by rfl

@[simp]
theorem regQubitEquiv_regKet {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (e : α ≃ Fin m)
    (x : α → Bool) : regQubitEquiv e (regKet x) = ket (x ∘ e.symm) := by
  ext y
  have heq : (y ∘ e = x) ↔ (y = x ∘ e.symm) :=
    ⟨fun h ↦ by subst h; funext i; simp, fun h ↦ by subst h; funext a; simp⟩
  rw [regQubitEquiv_apply, regKet_apply, ket_apply]
  simp only [heq]

private lemma flipWiresAux_involutive {α : Type*} [DecidableEq α] (s : Finset α) :
    Function.Involutive (fun (x : α → Bool) a ↦ if a ∈ s then !x a else x a) := by
  intro x; funext a; by_cases h : a ∈ s <;> simp [h]

/-- Parallel Pauli-$X$ permutation flipping every wire in `s : Finset α`. -/
def flipWiresPerm {α : Type*} [DecidableEq α] (s : Finset α) : Equiv.Perm (α → Bool) :=
  (flipWiresAux_involutive s).toPerm

@[simp]
lemma flipWiresPerm_apply {α : Type*} [DecidableEq α] (s : Finset α) (x : α → Bool) (a : α) :
    flipWiresPerm s x a = if a ∈ s then !x a else x a := by simp [flipWiresPerm]

@[simp]
lemma flipWiresPerm_symm {α : Type*} [DecidableEq α] (s : Finset α) :
    (flipWiresPerm s).symm = flipWiresPerm s :=
  Function.Involutive.toPerm_symm (flipWiresAux_involutive s)

private def allCtrlTrue {α : Type*} (ctrls : Finset α) (x : α → Bool) : Bool :=
  decide (∀ c ∈ ctrls, x c = true)

@[simp]
private lemma allCtrlTrue_eq_true_iff {α : Type*} (ctrls : Finset α) (x : α → Bool) :
    allCtrlTrue ctrls x = true ↔ ∀ c ∈ ctrls, x c = true := by simp [allCtrlTrue]

private lemma mcnotAux_involutive {α : Type*} [DecidableEq α] (ctrls : Finset α) (targ : α)
    (htarg : targ ∉ ctrls) :
    Function.Involutive (fun x : α → Bool ↦
      Function.update x targ (x targ ^^ allCtrlTrue ctrls x)) := by
  intro x
  have hctrl : allCtrlTrue ctrls (Function.update x targ (x targ ^^ allCtrlTrue ctrls x)) =
      allCtrlTrue ctrls x := by
    apply Bool.eq_iff_iff.mpr; simp only [allCtrlTrue_eq_true_iff]
    refine forall₂_congr fun c hc ↦ ?_
    rw [Function.update_of_ne (fun h ↦ htarg (by subst h; exact hc))]
  funext a
  by_cases ha : a = targ
  · subst ha; simp only [Function.update_self, hctrl, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp [Function.update_of_ne ha]

/-- Multi-controlled NOT (`MCX`) permutation with active-high controls `ctrls` and target
`targ ∉ ctrls`. -/
def mcnotPerm {α : Type*} [DecidableEq α] (ctrls : Finset α) (targ : α) (htarg : targ ∉ ctrls) :
    Equiv.Perm (α → Bool) :=
  (mcnotAux_involutive ctrls targ htarg).toPerm

private lemma mcnotPerm_apply_allCtrlTrue {α : Type*} [DecidableEq α] (ctrls : Finset α) (targ : α)
    (htarg : targ ∉ ctrls) (x : α → Bool) :
    mcnotPerm ctrls targ htarg x = Function.update x targ (x targ ^^ allCtrlTrue ctrls x) := by
  simp [mcnotPerm]

@[simp]
lemma mcnotPerm_symm {α : Type*} [DecidableEq α] (ctrls : Finset α) (targ : α)
    (htarg : targ ∉ ctrls) : (mcnotPerm ctrls targ htarg).symm = mcnotPerm ctrls targ htarg :=
  Function.Involutive.toPerm_symm (mcnotAux_involutive ctrls targ htarg)

/-- Left-to-right sequential composition of a list of reversible permutations. -/
def seqPerm {α : Type*} (gates : List (Equiv.Perm (α → Bool))) : Equiv.Perm (α → Bool) :=
  gates.foldr Equiv.trans (Equiv.refl (α → Bool))

@[simp]
lemma seqPerm_nil {α : Type*} : seqPerm ([] : List (Equiv.Perm (α → Bool))) = Equiv.refl _ := by rfl

@[simp]
lemma seqPerm_cons {α : Type*} (g : Equiv.Perm (α → Bool)) (gs : List (Equiv.Perm (α → Bool))) :
    seqPerm (g :: gs) = g.trans (seqPerm gs) := by rfl

lemma seqPerm_append {α : Type*} (gs₁ gs₂ : List (Equiv.Perm (α → Bool))) :
    seqPerm (gs₁ ++ gs₂) = (seqPerm gs₁).trans (seqPerm gs₂) := by
  induction gs₁ with
  | nil => ext x; rfl
  | cons g gs ih => simp only [List.cons_append, seqPerm_cons, ih]; rfl

/-- Reversing the order of self-inverse gates computes the exact inverse permutation. -/
theorem seqPerm_reverse_eq_symm {α : Type*} (gates : List (Equiv.Perm (α → Bool)))
    (hinv : ∀ g ∈ gates, g.symm = g) :
    seqPerm gates.reverse = (seqPerm gates).symm := by
  induction gates with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, seqPerm_append, seqPerm_cons, seqPerm_nil,
      ih (fun h hh ↦ hinv h (List.mem_cons_of_mem g hh))]
    have hg : g = g.symm := (hinv g List.mem_cons_self).symm
    apply Equiv.ext; intro x
    change (g.trans (Equiv.refl _)) ((seqPerm gs).symm x) = (g.trans (seqPerm gs)).symm x
    simp only [Equiv.trans_refl, Equiv.symm_trans_apply]
    exact congrFun (congrArg DFunLike.coe hg) _

/-! ### Section 2: Single-Path Initialization (Section 5.1.1, Fig. 10, Eq. (29)) -/

/-- Wire index type for the single-corridor validity circuit with `n` candidate nodes: `n + 2`
extended node wires `ExtNode (Fin n)`, `n + 1` ancillas `Fin (n + 1)`, and `1` validity wire. -/
abbrev SinglePathWire (n : ℕ) : Type := ExtNode (Fin n) ⊕ Fin (n + 1) ⊕ Unit

/-- Total qubit count `2 * n + 4` of the single-corridor register (`12` qubits for `n = 4`). -/
theorem card_singlePathWire (n : ℕ) : Fintype.card (SinglePathWire n) = 2 * n + 4 := by
  simp only [Fintype.card_sum, card_extNode, Fintype.card_fin, Fintype.card_unit]; omega

/-- Single-corridor basis wire assignment extending `S : Fin n → Bool` by `S_O = S_D = 1` and
setting all `n + 1` ancilla wires and `v₁` to `0`. -/
def initPathWire {n : ℕ} (S : Fin n → Bool) : SinglePathWire n → Bool
  | .inl e => extPlacement S e
  | .inr _ => false

private def regZLinear {α : Type*} (w : α) :
    RegSpace α →ₗ[ℂ] RegSpace α where
  toFun ψ := WithLp.toLp 2 (fun x ↦ (bitSpin (x w) : ℂ) * ψ.ofLp x)
  map_add' _ _ := by ext x; simp [mul_add]
  map_smul' _ _ := by ext x; simp [mul_left_comm]

private def regXLinear {α : Type*} [DecidableEq α] (w : α) :
    RegSpace α →ₗ[ℂ] RegSpace α where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (flipWiresPerm {w} x))
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

private noncomputable def regHadamardLinear {α : Type*} [DecidableEq α] (w : α) :
    RegSpace α →ₗ[ℂ] RegSpace α :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (regZLinear w + regXLinear w)

private lemma regHadamardLinear_apply {α : Type*} [DecidableEq α] (w : α)
    (ψ : RegSpace α) (x : α → Bool) :
    (regHadamardLinear w ψ).ofLp x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update x w false) +
          (if x w then -1 else 1) * ψ.ofLp (Function.update x w true)) := by
  have hflip : flipWiresPerm ({w} : Finset α) x = Function.update x w (!x w) := by
    funext a; by_cases ha : a = w <;> simp [ha]
  have hself : x = Function.update x w (x w) := (Function.update_eq_self w x).symm
  change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((bitSpin (x w) : ℂ) * ψ.ofLp x + ψ.ofLp (flipWiresPerm {w} x)) = _
  rw [hflip]
  cases hxw : x w
  · have hx0 : x = Function.update x w false := hself.trans (by rw [hxw])
    simp only [bitSpin_false, Complex.ofReal_one, one_mul, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte]
    rw [← hx0]
  · have hx1 : x = Function.update x w true := hself.trans (by rw [hxw])
    simp only [bitSpin_true, Complex.ofReal_neg, Complex.ofReal_one, Bool.not_true, ↓reduceIte]
    rw [← hx1]; ring

private lemma regHadamardLinear_involutive {α : Type*} [DecidableEq α] (w : α) :
    Function.Involutive (regHadamardLinear w) := by
  intro ψ
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, hr, Complex.ofReal_inv, Complex.ofReal_ofNat]
  ext x
  rw [regHadamardLinear_apply, regHadamardLinear_apply, regHadamardLinear_apply]
  simp only [Function.update_self, Function.update_idem, Bool.false_eq_true, ↓reduceIte]
  have hself : Function.update x w (x w) = x := Function.update_eq_self w x
  cases hxw : x w
  · have hx0 : Function.update x w false = x := hxw ▸ hself
    simp only [Bool.false_eq_true, ↓reduceIte, hx0]; linear_combination (2 * ψ.ofLp x) * hs2
  · have hx1 : Function.update x w true = x := hxw ▸ hself
    simp only [↓reduceIte, hx1]; linear_combination (2 * ψ.ofLp x) * hs2

private lemma isSymmetric_regHadamardLinear {α : Type*} [Fintype α] [DecidableEq α] (w : α) :
    (regHadamardLinear w).IsSymmetric := by
  intro ψ φ
  have hZ : (regZLinear w).IsSymmetric := fun u v ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change v.ofLp x * starRingEnd ℂ ((bitSpin (x w) : ℂ) * u.ofLp x) =
      ((bitSpin (x w) : ℂ) * v.ofLp x) * starRingEnd ℂ (u.ofLp x)
    rw [map_mul, Complex.conj_ofReal]
    ring
  have hX : (regXLinear w).IsSymmetric := fun u v ↦ by
    simp only [regXLinear, PiLp.inner_apply, RCLike.inner_apply]
    exact Finset.sum_equiv (flipWiresPerm {w}) (fun _ ↦ by simp) fun x _ ↦ by
      have hxx : flipWiresPerm ({w} : Finset α) (flipWiresPerm {w} x) = x :=
        flipWiresAux_involutive {w} x
      simp [hxx]
  simp only [regHadamardLinear, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left,
    inner_smul_right, inner_add_left, inner_add_right, Complex.conj_ofReal, hZ ψ φ, hX ψ φ]

/-- Single-wire Hadamard unitary $H_w$ on `RegSpace α`. -/
noncomputable def regHadamardWire {α : Type*} [Fintype α] [DecidableEq α] (w : α) :
    RegSpace α ≃ₗᵢ[ℂ] RegSpace α where
  toLinearEquiv := LinearEquiv.ofInvolutive (regHadamardLinear w) (regHadamardLinear_involutive w)
  norm_map' ψ := by
    change ‖regHadamardLinear w ψ‖ = ‖ψ‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),
      ← isSymmetric_regHadamardLinear w (regHadamardLinear w ψ) ψ,
      regHadamardLinear_involutive w ψ, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

lemma regHadamardWire_apply {α : Type*} [Fintype α] [DecidableEq α] (w : α) (ψ : RegSpace α)
    (x : α → Bool) :
    (regHadamardWire w ψ).ofLp x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update x w false) +
          (if x w then -1 else 1) * ψ.ofLp (Function.update x w true)) :=
  regHadamardLinear_apply w ψ x

private lemma regHadamardWire_regKet_false {α : Type*} [Fintype α] [DecidableEq α] (w : α)
    {x : α → Bool} (hx : x w = false) :
    regHadamardWire w (regKet x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (regKet x + regKet (Function.update x w true)) := by
  ext y
  rw [regHadamardWire_apply]
  simp only [PiLp.smul_apply, PiLp.add_apply, regKet_apply, smul_eq_mul]
  have hne1 : Function.update y w true ≠ x := fun h ↦ by
    have := congrFun h w; rw [Function.update_self, hx] at this; exact Bool.noConfusion this
  simp only [hne1, ↓reduceIte, mul_zero, add_zero]
  by_cases hy : Function.update y w false = x
  · cases hyw : y w
    · have hyx : y = x := by rw [← hy, ← hyw, Function.update_eq_self]
      have hne2 : x ≠ Function.update x w true := fun h ↦ by
        have := congrFun h w; rw [hx, Function.update_self] at this; exact Bool.noConfusion this
      simp [hyx, hx, hne2]
    · have hyx1 : y = Function.update x w true := by
        rw [← hy, Function.update_idem]
        exact (Function.update_eq_self w y).symm.trans (by rw [hyw])
      have hne0 : Function.update x w true ≠ x := fun h ↦ by
        have := congrFun h w; rw [Function.update_self, hx] at this; exact Bool.noConfusion this
      simp [hyx1, hx, hne0]
  · have hne0 : y ≠ x := fun h ↦ hy (by subst h; rw [← hx, Function.update_eq_self])
    have hne1' : y ≠ Function.update x w true := fun h ↦ hy (by
      subst h; rw [Function.update_idem, ← hx, Function.update_eq_self])
    simp [hy, hne0, hne1']

/-- Single-path initialization unitary $X_O \otimes H^{\otimes n} \otimes X_D \otimes I^{\otimes
(n+2)}$ of Section 5.1.1 (`\label{fig:initial}`). -/
noncomputable def singlePathInitUnitary (n : ℕ) :
    RegSpace (SinglePathWire n) ≃ₗᵢ[ℂ] RegSpace (SinglePathWire n) :=
  (permRegUnitary (flipWiresPerm {.inl .origin, .inl .dest})).trans
    (((List.finRange n).map (fun i ↦ regHadamardWire (.inl (.net i)))).foldr
      LinearIsometryEquiv.trans (LinearIsometryEquiv.refl ℂ (RegSpace (SinglePathWire n))))

private lemma foldr_hadamard_initPathWire (n : ℕ) :
    ∀ (L : List (Fin n)), L.Nodup → ∀ (S₀ : Fin n → Bool), (∀ i ∈ L, S₀ i = false) →
      ((L.map (fun i ↦ regHadamardWire (.inl (.net i)))).foldr
        LinearIsometryEquiv.trans (LinearIsometryEquiv.refl ℂ (RegSpace (SinglePathWire n))))
          (regKet (initPathWire S₀)) =
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ L.length) •
          ∑ S ∈ Finset.univ.filter (fun S : Fin n → Bool ↦ ∀ j ∉ L, S j = S₀ j),
            regKet (initPathWire S)
  | [], _, S₀, _ => by
    have hfilt : (Finset.univ.filter fun S : Fin n → Bool ↦ ∀ j ∉ ([] : List (Fin n)), S j = S₀ j)
        = {S₀} := by
      ext S; simp [funext_iff]
    rw [List.map_nil, List.foldr_nil, List.length_nil, pow_zero, one_smul, hfilt,
      Finset.sum_singleton]
    rfl
  | i :: is, hnd, S₀, hS₀ => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.foldr_cons, LinearIsometryEquiv.trans_apply, List.length_cons]
    have hi0 : initPathWire S₀ (.inl (.net i)) = false := hS₀ i List.mem_cons_self
    have hupd : Function.update (initPathWire S₀) (.inl (.net i)) true =
        initPathWire (Function.update S₀ i true) := by
      funext w; rcases w with (_ | j | _) | _
      · rfl
      · by_cases hij : j = i
        · subst hij; simp [initPathWire]
        · have hne : (Sum.inl (.net j) : SinglePathWire n) ≠ .inl (.net i) :=
            fun h ↦ hij (by cases h; rfl)
          rw [Function.update_of_ne hne]; simp [initPathWire, Function.update_of_ne hij]
      · rfl
      · rfl
    rw [regHadamardWire_regKet_false _ hi0, hupd, map_smul, map_add,
      foldr_hadamard_initPathWire n is hnd.2 S₀ (fun j hj ↦ hS₀ j (List.mem_cons_of_mem i hj)),
      foldr_hadamard_initPathWire n is hnd.2 (Function.update S₀ i true) (fun j hj ↦ by
        rw [Function.update_of_ne (fun h ↦ hnd.1 (by subst h; exact hj))]
        exact hS₀ j (List.mem_cons_of_mem i hj)),
      ← smul_add, smul_smul, pow_succ']
    congr 1
    let F := Finset.univ.filter (fun S : Fin n → Bool ↦ ∀ j ∉ i :: is, S j = S₀ j)
    have hF0 : (Finset.univ.filter fun S : Fin n → Bool ↦ ∀ j ∉ is, S j = S₀ j) =
        F.filter (fun S ↦ S i = false) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, not_or, F]
      exact ⟨fun h ↦ ⟨fun j hj ↦ h j hj.2, (h i hnd.1).trans (hS₀ i List.mem_cons_self)⟩,
        fun ⟨h1, h2⟩ j hj ↦ by
          by_cases hji : j = i
          · subst hji; exact h2.trans (hS₀ j List.mem_cons_self).symm
          · exact h1 j ⟨hji, hj⟩⟩
    have hF1 : (Finset.univ.filter fun S : Fin n → Bool ↦
        ∀ j ∉ is, S j = Function.update S₀ i true j) = F.filter (fun S ↦ S i = true) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, not_or, F]
      exact ⟨fun h ↦ ⟨fun j hj ↦ by simpa [Function.update_of_ne hj.1] using h j hj.2,
          by simpa using h i hnd.1⟩,
        fun ⟨h1, h2⟩ j hj ↦ by
          by_cases hji : j = i
          · subst hji; simpa using h2
          · simpa [Function.update_of_ne hji] using h1 j ⟨hji, hj⟩⟩
    rw [hF0, hF1]
    have hnot : F.filter (fun S ↦ ¬ S i = false) = F.filter (fun S ↦ S i = true) := by
      ext S; simp
    rw [← hnot]
    exact Finset.sum_filter_add_sum_filter_not F (fun S ↦ S i = false)
      (fun S ↦ regKet (initPathWire S))

/-- **Single-Path Initialization Theorem (Section 5.1.1, Equation (29))**: applying
`singlePathInitUnitary n` to $|0\rangle^{\otimes (2n + 4)}$ yields the uniform superposition
$\frac{1}{\sqrt{2^n}} \sum_{S \in \{0,1\}^n} |1\rangle|S\rangle|1\rangle
|0\rangle^{\otimes (n+2)}$. -/
theorem singlePathInitUnitary_ket_zero (n : ℕ) :
    singlePathInitUnitary n (regKet (fun _ ↦ false)) =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) • ∑ S : Fin n → Bool, regKet (initPathWire S) := by
  have hpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
    have hr : ((Real.sqrt 2)⁻¹) ^ n = (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, pow_succ, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ m), mul_inv]
    exact_mod_cast hr
  have hflip : flipWiresPerm {.inl .origin, .inl .dest} (fun _ : SinglePathWire n ↦ false) =
      initPathWire (fun _ ↦ false) := by
    funext w; rcases w with (_ | _ | _) | _ <;> simp [initPathWire]
  dsimp only [singlePathInitUnitary]
  rw [LinearIsometryEquiv.trans_apply, permRegUnitary_regKet, hflip,
    foldr_hadamard_initPathWire n (List.finRange n) (List.nodup_finRange n) _ (fun _ _ ↦ rfl),
    List.length_finRange, hpow]
  congr 1
  have huniv : (Finset.univ.filter fun S : Fin n → Bool ↦
      ∀ j ∉ List.finRange n, S j = false) = Finset.univ := by
    ext S; simp [List.mem_finRange]
  rw [huniv]

/-- Twelve-qubit specialization of Equation (29) on the four-node corridor register. -/
theorem singlePathInitUnitary_four_ket_zero :
    Fintype.card (SinglePathWire 4) = 12 ∧
    singlePathInitUnitary 4 (regKet (fun _ ↦ false)) =
      (((Real.sqrt (2 ^ 4 : ℝ))⁻¹ : ℝ) : ℂ) • ∑ S : Fin 4 → Bool, regKet (initPathWire S) :=
  ⟨card_singlePathWire 4, singlePathInitUnitary_ket_zero 4⟩

/-! ### Section 3: Isolated-Station Detection, Labeling, and Restoration (Figs. 11–14) -/

/-- No node lies in its own accessible set ($i \notin A_i^q$). -/
theorem not_mem_accessibleFinset_self {V Q : Type*} [Fintype V] [DecidableEq V]
    (N : TransportationNetwork V Q) (q : Q) (i : ExtNode V) :
    i ∉ accessibleFinset N q i := by
  rw [mem_accessibleFinset_iff, mem_accessibleSet_iff, appearsAfter_iff]
  rintro ⟨⟨_, _, hlt⟩, _⟩; exact Nat.lt_irrefl _ hlt

/-- Boolean indicator of `IsIsolatedNode N q S_ext i`. -/
noncomputable def isolatedNodeBool {V Q : Type*} [DecidableEq V]
    (N : TransportationNetwork V Q) (q : Q) (S_ext : ExtNode V → Bool) (i : ExtNode V) : Bool := by
  classical exact decide (IsIsolatedNode N q S_ext i)

@[simp]
theorem isolatedNodeBool_eq_true_iff {V Q : Type*} [DecidableEq V]
    {N : TransportationNetwork V Q} {q : Q} {S_ext : ExtNode V → Bool} {i : ExtNode V} :
    isolatedNodeBool N q S_ext i = true ↔ IsIsolatedNode N q S_ext i := by
  classical simp only [isolatedNodeBool, decide_eq_true_eq]

@[simp]
theorem isolatedNodeBool_eq_false_iff {V Q : Type*} [DecidableEq V]
    {N : TransportationNetwork V Q} {q : Q} {S_ext : ExtNode V → Bool} {i : ExtNode V} :
    isolatedNodeBool N q S_ext i = false ↔ ¬ IsIsolatedNode N q S_ext i := by
  classical simp only [isolatedNodeBool, decide_eq_false_iff_not]

/-- Boolean indicator that every checked node along trip `q` is non-isolated under `S_ext`. -/
noncomputable def tripValidBool {V Q : Type*} [DecidableEq V]
    (N : TransportationNetwork V Q) (q : Q) (S_ext : ExtNode V → Bool) : Bool := by
  classical exact decide (∀ i ∈ (N.trips q).checkNodes, ¬ IsIsolatedNode N q S_ext i)

@[simp]
theorem tripValidBool_eq_true_iff {V Q : Type*} [DecidableEq V]
    {N : TransportationNetwork V Q} {q : Q} {S_ext : ExtNode V → Bool} :
    tripValidBool N q S_ext = true ↔
      ∀ i ∈ (N.trips q).checkNodes, ¬ IsIsolatedNode N q S_ext i := by
  classical simp only [tripValidBool, decide_eq_true_eq]

@[simp]
theorem tripValidBool_eq_false_iff {V Q : Type*} [DecidableEq V]
    {N : TransportationNetwork V Q} {q : Q} {S_ext : ExtNode V → Bool} :
    tripValidBool N q S_ext = false ↔
      ¬ (∀ i ∈ (N.trips q).checkNodes, ¬ IsIsolatedNode N q S_ext i) := by
  classical simp only [tripValidBool, decide_eq_false_iff_not]

private noncomputable def accWires {Q : Type*} {n : ℕ} (N : TransportationNetwork (Fin n) Q)
    (q : Q) (i : ExtNode (Fin n)) : Finset (SinglePathWire n) :=
  (accessibleFinset N q i).image Sum.inl

private noncomputable def isoCtrlWires {Q : Type*} {n : ℕ} (N : TransportationNetwork (Fin n) Q)
    (q : Q) (i : ExtNode (Fin n)) : Finset (SinglePathWire n) :=
  insert (.inl i) (accWires N q i)

private lemma anc_not_mem_isoCtrlWires {Q : Type*} {n : ℕ} (N : TransportationNetwork (Fin n) Q)
    (q : Q) (i : ExtNode (Fin n)) (k : Fin (n + 1)) :
    (Sum.inr (Sum.inl k) : SinglePathWire n) ∉ isoCtrlWires N q i := by
  simp [isoCtrlWires, accWires]

/-- `X`-conjugated multi-controlled NOT gate (Section 5.1.2, Figure `\label{fig:isolated}`)
testing whether checked node `i` on trip `q` is isolated and recording the result in ancilla `k`. -/
noncomputable def detectNodeIsolationPerm {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) (i : ExtNode (Fin n)) (k : Fin (n + 1)) :
    Equiv.Perm (SinglePathWire n → Bool) :=
  (flipWiresPerm (accWires N q i)).trans
    ((mcnotPerm (isoCtrlWires N q i) (.inr (.inl k))
      (anc_not_mem_isoCtrlWires N q i k)).trans
      (flipWiresPerm (accWires N q i)))

/-- Exact wirewise action of `detectNodeIsolationPerm`: restores `S_ext` unchanged via the pair of
`X` layers and XORs `anc_k` with `isolatedNodeBool N q S_ext i`. -/
theorem detectNodeIsolationPerm_apply {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) (i : ExtNode (Fin n)) (k : Fin (n + 1))
    (x : SinglePathWire n → Bool) :
    detectNodeIsolationPerm N q i k x =
      Function.update x (.inr (.inl k))
        (x (.inr (.inl k)) ^^ isolatedNodeBool N q (fun e ↦ x (.inl e)) i) := by
  let y := flipWiresPerm (accWires N q i) x
  have hnot_i : (Sum.inl i : SinglePathWire n) ∉ accWires N q i := by
    simp only [accWires, Finset.mem_image, Sum.inl.injEq, exists_eq_right]
    exact not_mem_accessibleFinset_self N q i
  have hctrl : allCtrlTrue (isoCtrlWires N q i) y =
      isolatedNodeBool N q (fun e ↦ x (.inl e)) i := by
    apply Bool.eq_iff_iff.mpr
    rw [allCtrlTrue_eq_true_iff, isolatedNodeBool_eq_true_iff, isIsolatedNode_iff]
    constructor
    · intro hall
      refine ⟨?_, fun j hj ↦ ?_⟩
      · have hi := hall (.inl i) (Finset.mem_insert_self _ _)
        simpa [y, hnot_i] using hi
      · have hj_in : (Sum.inl j : SinglePathWire n) ∈ accWires N q i :=
          Finset.mem_image_of_mem _ (mem_accessibleFinset_iff.mpr hj)
        have hj' := hall (.inl j) (Finset.mem_insert_of_mem hj_in)
        simpa [y, hj_in] using hj'
    · rintro ⟨hxi, hall⟩ c hc
      rcases Finset.mem_insert.mp hc with rfl | hc_acc
      · simp [y, hnot_i, hxi]
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc_acc
        have hj_in : (Sum.inl j : SinglePathWire n) ∈ accWires N q i :=
          Finset.mem_image_of_mem _ hj
        simp [y, hj_in, hall j (mem_accessibleFinset_iff.mp hj)]
  funext w
  dsimp only [detectNodeIsolationPerm]
  rw [Equiv.trans_apply, Equiv.trans_apply, mcnotPerm_apply_allCtrlTrue]
  change flipWiresPerm (accWires N q i)
    (Function.update y (.inr (.inl k))
      (y (.inr (.inl k)) ^^ allCtrlTrue (isoCtrlWires N q i) y)) w = _
  rw [hctrl]
  by_cases hw : w = .inr (.inl k)
  · subst hw
    have hnot_anc : (Sum.inr (Sum.inl k) : SinglePathWire n) ∉ accWires N q i := by simp [accWires]
    simp [y, hnot_anc]
  · rw [flipWiresPerm_apply, Function.update_of_ne hw, Function.update_of_ne hw]
    dsimp only [y]; rw [flipWiresPerm_apply]
    by_cases hmem : w ∈ accWires N q i <;> simp [hmem]

@[simp]
theorem detectNodeIsolationPerm_symm {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) (i : ExtNode (Fin n)) (k : Fin (n + 1)) :
    (detectNodeIsolationPerm N q i k).symm = detectNodeIsolationPerm N q i k := by
  ext x w; simp [detectNodeIsolationPerm]

/-- Self-inverse property `detectNodeIsolationPerm * detectNodeIsolationPerm = 1`. -/
@[simp]
theorem detectNodeIsolationPerm_mul_self {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) (i : ExtNode (Fin n)) (k : Fin (n + 1)) :
    detectNodeIsolationPerm N q i k * detectNodeIsolationPerm N q i k = 1 := by
  ext x w
  change detectNodeIsolationPerm N q i k (detectNodeIsolationPerm N q i k x) w = x w
  rw [detectNodeIsolationPerm_apply, detectNodeIsolationPerm_apply]
  have hnode : (fun e ↦ Function.update x (.inr (.inl k))
      (x (.inr (.inl k)) ^^ isolatedNodeBool N q (fun e ↦ x (.inl e)) i) (.inl e)) =
      (fun e ↦ x (.inl e)) := by funext e; simp
  rw [hnode, Function.update_idem]
  by_cases hw : w = .inr (.inl k)
  · subst hw; simp
  · simp [Function.update_of_ne hw]

private noncomputable def singlePathIsoStepPerm {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) (k : Fin (n + 1)) :
    Equiv.Perm (SinglePathWire n → Bool) :=
  if hk : k.val < (N.trips q).checkNodes.length then
    detectNodeIsolationPerm N q ((N.trips q).checkNodes[k.val]'hk) k
  else Equiv.refl (SinglePathWire n → Bool)

private noncomputable def isolatedDetectionGates {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) :
    List (Equiv.Perm (SinglePathWire n → Bool)) :=
  (List.finRange (n + 1)).map (singlePathIsoStepPerm N q)

/-- Permutation composing `detectNodeIsolationPerm` across all checked nodes of trip `q`. -/
noncomputable def isolatedDetectionPerm {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) :
    Equiv.Perm (SinglePathWire n → Bool) :=
  seqPerm (isolatedDetectionGates N q)

/-- Unitary operator of Section 5.1.2 (`\label{fig:isolated}`) detecting isolated stations. -/
noncomputable def isolatedDetectionUnitary {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) :
    RegSpace (SinglePathWire n) ≃ₗᵢ[ℂ] RegSpace (SinglePathWire n) :=
  permRegUnitary (isolatedDetectionPerm N q)

private lemma fold_isoSteps_apply {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) :
    ∀ (ks : List (Fin (n + 1))), ks.Nodup → ∀ (x : SinglePathWire n → Bool),
      seqPerm (ks.map (singlePathIsoStepPerm N q)) x =
        fun w ↦ match w with
          | .inl e => x (.inl e)
          | .inr (.inr u) => x (.inr (.inr u))
          | .inr (.inl k) =>
            if k ∈ ks then
              if hk : k.val < (N.trips q).checkNodes.length then
                x (.inr (.inl k)) ^^
                  isolatedNodeBool N q (fun e ↦ x (.inl e)) ((N.trips q).checkNodes[k.val]'hk)
              else x (.inr (.inl k))
            else x (.inr (.inl k))
  | [], _, x => by funext w; rcases w with _ | (_ | _) <;> rfl
  | k :: ks, hnd, x => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, seqPerm_cons, Equiv.trans_apply]
    let x' := singlePathIsoStepPerm N q k x
    have hx'_inl : (fun e ↦ x' (.inl e)) = (fun e ↦ x (.inl e)) := by
      funext e; dsimp only [x', singlePathIsoStepPerm]
      split_ifs with hk; · rw [detectNodeIsolationPerm_apply]; simp
      · rfl
    rw [fold_isoSteps_apply N q ks hnd.2 x']
    funext w
    rcases w with e | (m | u)
    · exact congrFun hx'_inl e
    · simp only [hx'_inl, List.mem_cons]
      by_cases hmk : m = k
      · subst hmk; simp only [true_or, ↓reduceIte, hnd.1]
        dsimp only [x', singlePathIsoStepPerm]
        split_ifs with hk; · rw [detectNodeIsolationPerm_apply]; simp
        · rfl
      · simp only [hmk, false_or]
        have hx'm : x' (.inr (.inl m)) = x (.inr (.inl m)) := by
          dsimp only [x', singlePathIsoStepPerm]
          split_ifs with hk
          · rw [detectNodeIsolationPerm_apply]
            exact Function.update_of_ne (fun h ↦ hmk (by cases h; rfl)) _ _
          · rfl
        rw [hx'm]
    · dsimp only [x', singlePathIsoStepPerm]
      split_ifs with hk; · rw [detectNodeIsolationPerm_apply]; simp
      · rfl

theorem isolatedDetectionPerm_apply {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) (x : SinglePathWire n → Bool) :
    isolatedDetectionPerm N q x =
      fun w ↦ match w with
        | .inl e => x (.inl e)
        | .inr (.inr u) => x (.inr (.inr u))
        | .inr (.inl k) =>
          if hk : k.val < (N.trips q).checkNodes.length then
            x (.inr (.inl k)) ^^
              isolatedNodeBool N q (fun e ↦ x (.inl e)) ((N.trips q).checkNodes[k.val]'hk)
          else x (.inr (.inl k)) := by
  unfold isolatedDetectionPerm isolatedDetectionGates
  rw [fold_isoSteps_apply N q (List.finRange (n + 1)) (List.nodup_finRange (n + 1)) x]
  funext w; rcases w with _ | (k | _) <;> simp [List.mem_finRange]

/-- Starting from `anc = 0`, `isolatedDetectionUnitary N q` sets `anc_k = true` if and only if
checked node `i_k` is isolated on trip `q`. -/
theorem isolatedDetectionUnitary_anc_eq_true_iff {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) (x : SinglePathWire n → Bool)
    (hanc : ∀ k : Fin (n + 1), x (.inr (.inl k)) = false) (k : Fin (n + 1))
    (hk : k.val < (N.trips q).checkNodes.length) :
    ∃ y : SinglePathWire n → Bool,
      isolatedDetectionUnitary N q (regKet x) = regKet y ∧
      (∀ e, y (.inl e) = x (.inl e)) ∧
      (y (.inr (.inl k)) = true ↔
        IsIsolatedNode N q (fun e ↦ x (.inl e)) ((N.trips q).checkNodes[k.val]'hk)) := by
  refine ⟨isolatedDetectionPerm N q x, permRegUnitary_regKet _ x, fun _ ↦ ?_, ?_⟩
  · rw [isolatedDetectionPerm_apply]
  · rw [isolatedDetectionPerm_apply]; simp [hk, hanc k]

private def allAncWires (n : ℕ) : Finset (SinglePathWire n) :=
  Finset.univ.image (fun k : Fin (n + 1) ↦ (Sum.inr (Sum.inl k) : SinglePathWire n))

private lemma valWire_not_mem_allAncWires (n : ℕ) :
    (Sum.inr (Sum.inr ()) : SinglePathWire n) ∉ allAncWires n := by simp [allAncWires]

/-- `X^{\otimes (n+1)}`-conjugated multi-controlled NOT permutation of Section 5.1.3
(Figure `\label{fig:labeling}`) flipping `v₁` iff all `n + 1` ancillas are `false`. -/
def labelingPerm (n : ℕ) : Equiv.Perm (SinglePathWire n → Bool) :=
  (flipWiresPerm (allAncWires n)).trans
    ((mcnotPerm (allAncWires n) (.inr (.inr ())) (valWire_not_mem_allAncWires n)).trans
      (flipWiresPerm (allAncWires n)))

/-- Unitary operator of Section 5.1.3 (`\label{fig:labeling}`) labeling valid placements in `v₁`. -/
noncomputable def labelingUnitary (n : ℕ) :
    RegSpace (SinglePathWire n) ≃ₗᵢ[ℂ] RegSpace (SinglePathWire n) :=
  permRegUnitary (labelingPerm n)

/-- `labelingPerm` flips `v₁` iff `∀ k, anc_k = false` and restores every node and ancilla wire. -/
theorem labelingPerm_apply (n : ℕ) (x : SinglePathWire n → Bool) :
    labelingPerm n x =
      Function.update x (.inr (.inr ()))
        (x (.inr (.inr ())) ^^ decide (∀ k : Fin (n + 1), x (.inr (.inl k)) = false)) := by
  let y := flipWiresPerm (allAncWires n) x
  have hctrl : allCtrlTrue (allAncWires n) y =
      decide (∀ k : Fin (n + 1), x (.inr (.inl k)) = false) := by
    apply Bool.eq_iff_iff.mpr; simp [allAncWires, y]
  funext w
  dsimp only [labelingPerm]
  rw [Equiv.trans_apply, Equiv.trans_apply, mcnotPerm_apply_allCtrlTrue]
  change flipWiresPerm (allAncWires n)
    (Function.update y (.inr (.inr ()))
      (y (.inr (.inr ())) ^^ allCtrlTrue (allAncWires n) y)) w = _
  rw [hctrl]
  by_cases hw : w = .inr (.inr ())
  · subst hw; simp [y, valWire_not_mem_allAncWires]
  · rw [flipWiresPerm_apply, Function.update_of_ne hw, Function.update_of_ne hw]
    dsimp only [y]; rw [flipWiresPerm_apply]
    by_cases hmem : w ∈ allAncWires n <;> simp [hmem]

@[simp]
theorem labelingUnitary_regKet (n : ℕ) (x : SinglePathWire n → Bool) :
    labelingUnitary n (regKet x) =
      regKet (Function.update x (.inr (.inr ()))
        (x (.inr (.inr ())) ^^ decide (∀ k : Fin (n + 1), x (.inr (.inl k)) = false))) := by
  rw [labelingUnitary, permRegUnitary_regKet, labelingPerm_apply]

/-- Ancilla-restoration permutation applying the `n + 1` isolation-detection gates in reverse
order (Section 5.1.4, Figure `\label{fig:restoration}`). -/
noncomputable def restorationPerm {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) :
    Equiv.Perm (SinglePathWire n → Bool) :=
  seqPerm (isolatedDetectionGates N q).reverse

/-- Ancilla-restoration unitary of Section 5.1.4 (Figure `\label{fig:restoration}`). -/
noncomputable def restorationUnitary {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) :
    RegSpace (SinglePathWire n) ≃ₗᵢ[ℂ] RegSpace (SinglePathWire n) :=
  permRegUnitary (restorationPerm N q)

theorem restorationPerm_eq_symm {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) :
    restorationPerm N q = (isolatedDetectionPerm N q).symm := by
  refine seqPerm_reverse_eq_symm (isolatedDetectionGates N q) fun g hg ↦ ?_
  simp only [isolatedDetectionGates, List.mem_map] at hg
  rcases hg with ⟨k, _, rfl⟩
  dsimp only [singlePathIsoStepPerm]
  split_ifs with hk
  · exact detectNodeIsolationPerm_symm N q _ k
  · rfl

/-- Reversing the `n + 1` isolation-detection gates (Figure `\label{fig:restoration}`) equals the
exact unitary inverse `isolatedDetectionUnitary.symm`. -/
theorem restorationUnitary_eq_symm {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) :
    restorationUnitary N q = (isolatedDetectionUnitary N q).symm := by
  unfold restorationUnitary isolatedDetectionUnitary
  rw [restorationPerm_eq_symm, permRegUnitary_symm]

/-- Full single-path validity circuit permutation (`isolatedDetection ∘ labeling ∘ restoration`). -/
noncomputable def singlePathValidPerm {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) :
    Equiv.Perm (SinglePathWire n → Bool) :=
  (isolatedDetectionPerm N q).trans ((labelingPerm n).trans (restorationPerm N q))

/-- Full single-path validity unitary (`isolatedDetectionUnitary ∘ labelingUnitary ∘
restorationUnitary`, Section 5.1.4, Figure `\label{fig:Measuring}`). -/
noncomputable def singlePathValidCircuit {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) :
    RegSpace (SinglePathWire n) ≃ₗᵢ[ℂ] RegSpace (SinglePathWire n) :=
  (isolatedDetectionUnitary N q).trans ((labelingUnitary n).trans (restorationUnitary N q))

private lemma checkNodes_length_le {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) :
    (N.trips q).checkNodes.length ≤ n + 1 := by
  rw [TripPath.checkNodes_def, List.length_cons, List.length_map]
  have hle : (N.trips q).nodes.length ≤ Fintype.card (Fin n) :=
    (N.trips q).nodup.length_le_card
  rw [Fintype.card_fin] at hle; omega

/-- Wire assignment on `SinglePathWire n` with `S_ext` on `ExtNode (Fin n)`, all `n + 1` ancillas
set to `false`, and validity bit `v₁ = b`. -/
def singlePathStateWire {n : ℕ} (S_ext : ExtNode (Fin n) → Bool) (b : Bool) :
    SinglePathWire n → Bool
  | .inl e => S_ext e
  | .inr (.inl _) => false
  | .inr (.inr ()) => b

theorem singlePathValidPerm_stateWire {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) (S_ext : ExtNode (Fin n) → Bool) (b : Bool) :
    singlePathValidPerm N q (singlePathStateWire S_ext b) =
      singlePathStateWire S_ext (b ^^ tripValidBool N q S_ext) := by
  let x₀ := singlePathStateWire S_ext b
  let x₁ := isolatedDetectionPerm N q x₀
  let b' := b ^^ tripValidBool N q S_ext
  have hlen : (N.trips q).checkNodes.length ≤ n + 1 := checkNodes_length_le N q
  have hdec : decide (∀ k : Fin (n + 1), x₁ (.inr (.inl k)) = false) = tripValidBool N q S_ext := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, tripValidBool_eq_true_iff]
    constructor
    · intro hall i hi
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hi
      have h1 := hall ⟨m, Nat.lt_of_lt_of_le hm hlen⟩
      dsimp only [x₁] at h1; rw [isolatedDetectionPerm_apply] at h1
      simpa [x₀, singlePathStateWire, hm] using h1
    · intro hno k
      dsimp only [x₁]; rw [isolatedDetectionPerm_apply]; simp only [x₀, singlePathStateWire]
      split_ifs with hk; · simpa using hno _ (List.getElem_mem hk)
      · rfl
  have hlabel : labelingPerm n x₁ = isolatedDetectionPerm N q (singlePathStateWire S_ext b') := by
    rw [labelingPerm_apply]
    have hx1_val : x₁ (.inr (.inr ())) = b := by
      dsimp only [x₁]; rw [isolatedDetectionPerm_apply]; rfl
    rw [hx1_val, hdec]
    funext w
    rcases w with _ | (_ | ⟨⟩)
    · rw [Function.update_of_ne (by rintro ⟨⟩)]
      dsimp only [x₁]; rw [isolatedDetectionPerm_apply, isolatedDetectionPerm_apply]; rfl
    · rw [Function.update_of_ne (by rintro ⟨⟩)]
      dsimp only [x₁]; rw [isolatedDetectionPerm_apply, isolatedDetectionPerm_apply]; rfl
    · rw [Function.update_self, isolatedDetectionPerm_apply]; rfl
  dsimp only [singlePathValidPerm]
  rw [Equiv.trans_apply, Equiv.trans_apply, restorationPerm_eq_symm]
  change (isolatedDetectionPerm N q).symm (labelingPerm n x₁) = _
  rw [hlabel, Equiv.symm_apply_apply]

/-- **Single-Path Validity Circuit Theorem (Section 5.1.4, Figure `\label{fig:Measuring}`)**: on
input `extPlacement S` with `anc = 0` and validity bit `b`, `singlePathValidCircuit N q` preserves
`extPlacement S`, restores all `n + 1` ancillas to `0`, and flips `v₁` to
`b ^^ tripValidBool N q (extPlacement S)`. -/
theorem singlePathValidCircuit_ket {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (q : Q) (S : Fin n → Bool) (b : Bool) :
    singlePathValidCircuit N q (regKet (singlePathStateWire (extPlacement S) b)) =
      regKet (singlePathStateWire (extPlacement S) (b ^^ tripValidBool N q (extPlacement S))) := by
  have heq : singlePathValidCircuit N q = permRegUnitary (singlePathValidPerm N q) := by
    unfold singlePathValidCircuit isolatedDetectionUnitary labelingUnitary restorationUnitary
      singlePathValidPerm
    rw [permRegUnitary_trans, permRegUnitary_trans]
  rw [heq, permRegUnitary_regKet, singlePathValidPerm_stateWire]

/-- Concrete benchmark verification on the four-node corridor (`corridorNetwork`). -/
theorem corridor_singlePathValidCircuit_marks_optimal :
    singlePathValidCircuit corridorNetwork ()
      (regKet (initPathWire ![false, true, true, false])) =
        regKet (singlePathStateWire (extPlacement ![false, true, true, false]) true) ∧
    singlePathValidCircuit corridorNetwork ()
      (regKet (initPathWire (fun _ : Fin 4 ↦ false))) =
        regKet (singlePathStateWire (extPlacement (fun _ : Fin 4 ↦ false)) false) := by
  have hinit : ∀ S : Fin 4 → Bool, initPathWire S = singlePathStateWire (extPlacement S) false := by
    intro S; funext w; rcases w with _ | (_ | _) <;> rfl
  have hfeas : IsFeasiblePlacement corridorNetwork ![false, true, true, false] :=
    (isOptimalPlacement_iff.mp corridor_optimal_stationCount_eq_two.1).1
  have hinfeas : ¬ IsFeasiblePlacement corridorNetwork (fun _ : Fin 4 ↦ false) :=
    corridor_literalPhaseOracleFormula_false_placement.2
  rw [isFeasiblePlacement_iff_no_isolated] at hfeas hinfeas
  constructor
  · rw [hinit, singlePathValidCircuit_ket]
    have ht : tripValidBool corridorNetwork () (extPlacement ![false, true, true, false]) = true :=
      tripValidBool_eq_true_iff.mpr (hfeas ())
    rw [ht]; rfl
  · rw [hinit, singlePathValidCircuit_ket]
    have hf : tripValidBool corridorNetwork () (extPlacement (fun _ : Fin 4 ↦ false)) = false :=
      tripValidBool_eq_false_iff.mpr (fun h ↦ hinfeas fun u ↦ by cases u; exact h)
    rw [hf]; rfl

/-! ### Section 4: Multi-Path Network Validity Circuit (Figure 15, line 877) -/

/-- Wire index type for the multi-path network validity circuit (`\label{fig:NetworkValid}`). -/
abbrev NetworkValidWire (Q : Type*) (n : ℕ) : Type _ :=
  ExtNode (Fin n) ⊕ (Q × (Fin (n + 1) ⊕ Unit)) ⊕ Unit

/-- **Multi-Path Qubit Count Formula (Section 5.1.4, line 877)**: the network validity register
over `n` candidate locations and `|Q|` O-D trips consists of $(|\mathcal{Q}| + 1)(n + 2) + 1$
qubits. -/
theorem networkValid_qubitCount (Q : Type*) [Fintype Q] (n : ℕ) :
    Fintype.card (NetworkValidWire Q n) = (Fintype.card Q + 1) * (n + 2) + 1 := by
  simp only [Fintype.card_sum, Fintype.card_prod, card_extNode, Fintype.card_fin, Fintype.card_unit]
  ring

/-- Boolean indicator of `IsFeasiblePlacement N S`. -/
noncomputable def feasiblePlacementBool {V Q : Type*} [Fintype V] [DecidableEq V]
    (N : TransportationNetwork V Q) (S : V → Bool) : Bool := by
  classical exact decide (IsFeasiblePlacement N S)

@[simp]
theorem feasiblePlacementBool_eq_true_iff {V Q : Type*} [Fintype V] [DecidableEq V]
    {N : TransportationNetwork V Q} {S : V → Bool} :
    feasiblePlacementBool N S = true ↔ IsFeasiblePlacement N S := by
  classical simp only [feasiblePlacementBool, decide_eq_true_eq]

@[simp]
theorem feasiblePlacementBool_eq_false_iff {V Q : Type*} [Fintype V] [DecidableEq V]
    {N : TransportationNetwork V Q} {S : V → Bool} :
    feasiblePlacementBool N S = false ↔ ¬ IsFeasiblePlacement N S := by
  classical simp only [feasiblePlacementBool, decide_eq_false_iff_not]

/-- Wire configuration on `NetworkValidWire Q n` with `extPlacement S` on `ExtNode (Fin n)`, all
`|Q|(n + 2)` ancilla/per-trip validity wires set to `false`, and `v_T = b`. -/
def networkInitWire {Q : Type*} {n : ℕ} (S : Fin n → Bool) (b : Bool) :
    NetworkValidWire Q n → Bool
  | .inl e => extPlacement S e
  | .inr (.inl _) => false
  | .inr (.inr ()) => b

@[simp]
lemma networkInitWire_inl {Q : Type*} {n : ℕ} (S : Fin n → Bool) (b : Bool)
    (e : ExtNode (Fin n)) :
    networkInitWire (Q := Q) S b (.inl e) = extPlacement S e := by rfl

@[simp]
lemma networkInitWire_inr_inl {Q : Type*} {n : ℕ} (S : Fin n → Bool) (b : Bool)
    (q : Q × (Fin (n + 1) ⊕ Unit)) :
    networkInitWire S b (.inr (.inl q)) = false := by rfl

@[simp]
lemma networkInitWire_inr_inr {Q : Type*} {n : ℕ} (S : Fin n → Bool) (b : Bool) :
    networkInitWire (Q := Q) S b (.inr (.inr ())) = b := by rfl

private def projectTripWire {Q : Type*} {n : ℕ} (q : Q)
    (x : NetworkValidWire Q n → Bool) : SinglePathWire n → Bool
  | .inl e => x (.inl e)
  | .inr z => x (.inr (.inl (q, z)))

private def liftSinglePathFun {Q : Type*} [DecidableEq Q] {n : ℕ} (q : Q)
    (f : (SinglePathWire n → Bool) → (SinglePathWire n → Bool))
    (x : NetworkValidWire Q n → Bool) : NetworkValidWire Q n → Bool
  | .inl e => f (projectTripWire q x) (.inl e)
  | .inr (.inl (q', z)) =>
    if q' = q then f (projectTripWire q x) (.inr z) else x (.inr (.inl (q', z)))
  | .inr (.inr ()) => x (.inr (.inr ()))

private lemma liftSinglePathFun_comp {Q : Type*} [DecidableEq Q] {n : ℕ} (q : Q)
    (f g : (SinglePathWire n → Bool) → (SinglePathWire n → Bool))
    (hfg : ∀ y, f (g y) = y) (x : NetworkValidWire Q n → Bool) :
    liftSinglePathFun q f (liftSinglePathFun q g x) = x := by
  have hproj : projectTripWire q (liftSinglePathFun q g x) = g (projectTripWire q x) := by
    funext u; rcases u with _ | _ <;> simp [projectTripWire, liftSinglePathFun]
  funext w
  rcases w with _ | (⟨q', _⟩ | ⟨⟩)
  · simp [projectTripWire, liftSinglePathFun, hproj, hfg]
  · by_cases hq : q' = q <;> simp [projectTripWire, liftSinglePathFun, hq, hproj, hfg]
  · rfl

private def liftSinglePathPerm {Q : Type*} [DecidableEq Q] {n : ℕ} (q : Q)
    (π : Equiv.Perm (SinglePathWire n → Bool)) :
    Equiv.Perm (NetworkValidWire Q n → Bool) where
  toFun := liftSinglePathFun q π
  invFun := liftSinglePathFun q π.symm
  left_inv := liftSinglePathFun_comp q π.symm π π.symm_apply_apply
  right_inv := liftSinglePathFun_comp q π π.symm π.apply_symm_apply

private def allTripValidityWires (Q : Type*) [Fintype Q] [DecidableEq Q] (n : ℕ) :
    Finset (NetworkValidWire Q n) :=
  Finset.univ.image (fun q : Q ↦ (Sum.inr (Sum.inl (q, Sum.inr ())) : NetworkValidWire Q n))

private lemma vT_not_mem_allTripValidityWires (Q : Type*) [Fintype Q] [DecidableEq Q] (n : ℕ) :
    (Sum.inr (Sum.inr ()) : NetworkValidWire Q n) ∉ allTripValidityWires Q n := by
  simp [allTripValidityWires]

private noncomputable def computeAllTripsPerm {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) :
    Equiv.Perm (NetworkValidWire Q n → Bool) :=
  seqPerm ((Finset.univ : Finset Q).toList.map
    fun q ↦ liftSinglePathPerm q (singlePathValidPerm N q))

/-- Compute–Toffoli–Uncompute classical permutation of the multi-path network validity circuit. -/
noncomputable def networkValidPerm {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) :
    Equiv.Perm (NetworkValidWire Q n → Bool) :=
  (computeAllTripsPerm N).trans
    ((mcnotPerm (allTripValidityWires Q n) (.inr (.inr ()))
      (vT_not_mem_allTripValidityWires Q n)).trans
      (computeAllTripsPerm N).symm)

/-- Unitary operator of the multi-path network validity circuit
(Figure `\label{fig:NetworkValid}`). -/
noncomputable def networkValidUnitary {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) :
    RegSpace (NetworkValidWire Q n) ≃ₗᵢ[ℂ] RegSpace (NetworkValidWire Q n) :=
  permRegUnitary (networkValidPerm N)

@[simp]
theorem networkValidPerm_symm {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) :
    (networkValidPerm N).symm = networkValidPerm N := by
  ext x w; simp [networkValidPerm]

/-- `networkValidUnitary N` is self-adjoint / self-inverse. -/
@[simp]
theorem networkValidUnitary_symm {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) :
    (networkValidUnitary N).symm = networkValidUnitary N := by
  rw [networkValidUnitary, permRegUnitary_symm, networkValidPerm_symm]

private lemma fold_trips_compute {Q : Type*} [DecidableEq Q] {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (S : Fin n → Bool) :
    ∀ (qs : List Q), qs.Nodup → ∀ (x : NetworkValidWire Q n → Bool),
      (∀ e, x (.inl e) = extPlacement S e) →
      (∀ q ∈ qs, ∀ k, x (.inr (.inl (q, .inl k))) = false) →
      seqPerm (qs.map fun q ↦ liftSinglePathPerm q (singlePathValidPerm N q)) x =
        fun w ↦ match w with
          | .inl e => extPlacement S e
          | .inr (.inl (q, .inl k)) => x (.inr (.inl (q, .inl k)))
          | .inr (.inl (q, .inr ())) =>
            if q ∈ qs then x (.inr (.inl (q, .inr ()))) ^^ tripValidBool N q (extPlacement S)
            else x (.inr (.inl (q, .inr ())))
          | .inr (.inr ()) => x (.inr (.inr ()))
  | [], _, x, hx_inl, _ => by
    funext w
    rcases w with e | (⟨_, _ | ⟨⟩⟩ | ⟨⟩)
    · exact hx_inl e
    · rfl
    · simp [seqPerm]
    · rfl
  | q :: qs, hnd, x, hx_inl, hx_anc => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, seqPerm_cons, Equiv.trans_apply]
    let x₁ := liftSinglePathPerm q (singlePathValidPerm N q) x
    have hproj : projectTripWire q x =
        singlePathStateWire (extPlacement S) (x (.inr (.inl (q, .inr ())))) := by
      funext u
      rcases u with e | (k | ⟨⟩)
      · exact hx_inl e
      · exact hx_anc q List.mem_cons_self k
      · rfl
    have hx1 : x₁ = fun w ↦ match w with
        | .inl e => extPlacement S e
        | .inr (.inl (q', .inl k)) => x (.inr (.inl (q', .inl k)))
        | .inr (.inl (q', .inr ())) =>
          if q' = q then x (.inr (.inl (q, .inr ()))) ^^ tripValidBool N q (extPlacement S)
          else x (.inr (.inl (q', .inr ())))
        | .inr (.inr ()) => x (.inr (.inr ())) := by
      funext w
      rcases w with e | (⟨q', k | ⟨⟩⟩ | ⟨⟩)
      · dsimp only [x₁, liftSinglePathPerm, liftSinglePathFun, Equiv.coe_fn_mk]
        rw [hproj, singlePathValidPerm_stateWire]; rfl
      · dsimp only [x₁, liftSinglePathPerm, liftSinglePathFun, Equiv.coe_fn_mk]
        split_ifs with hq
        · subst hq; rw [hproj, singlePathValidPerm_stateWire]
          exact (hx_anc q' List.mem_cons_self k).symm
        · rfl
      · dsimp only [x₁, liftSinglePathPerm, liftSinglePathFun, Equiv.coe_fn_mk]
        split_ifs with hq
        · subst hq; rw [hproj, singlePathValidPerm_stateWire]; rfl
        · rfl
      · rfl
    rw [fold_trips_compute N S qs hnd.2 x₁ (fun e ↦ by rw [hx1])
      (fun r hr k ↦ by rw [hx1]; exact hx_anc r (List.mem_cons_of_mem q hr) k)]
    funext w
    rcases w with _ | (⟨q', _ | ⟨⟩⟩ | ⟨⟩)
    · rfl
    · rw [hx1]
    · simp only [hx1, List.mem_cons]
      by_cases hq' : q' = q
      · subst hq'; simp [hnd.1]
      · simp [hq']
    · rw [hx1]

/-- **Multi-Path Network Validity Circuit Theorem (Section 5.1.4,
Figure `\label{fig:NetworkValid}`)**: on input `extPlacement S` with all `|Q|(n + 2)` ancilla and
per-trip validity qubits `0` and `v_T = b`, `networkValidUnitary N` preserves `extPlacement S`,
restores all `|Q|(n + 2)` ancilla and per-trip validity qubits to `0`, and flips `v_T` to
`b ^^ feasiblePlacementBool N S`. -/
theorem networkValidUnitary_ket {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (S : Fin n → Bool) (b : Bool) :
    networkValidUnitary N (regKet (networkInitWire S b)) =
      regKet (networkInitWire S (b ^^ feasiblePlacementBool N S)) := by
  rw [networkValidUnitary, permRegUnitary_regKet]
  congr 1
  let qs := (Finset.univ : Finset Q).toList
  have hnd : qs.Nodup := Finset.nodup_toList _
  have hmem_qs : ∀ q : Q, q ∈ qs := fun q ↦ Finset.mem_toList.mpr (Finset.mem_univ q)
  have hcomp : ∀ b₀ : Bool,
      computeAllTripsPerm N (networkInitWire S b₀) =
        fun w ↦ match w with
          | .inl e => extPlacement S e
          | .inr (.inl (_, .inl _)) => false
          | .inr (.inl (q, .inr ())) => tripValidBool N q (extPlacement S)
          | .inr (.inr ()) => b₀ := by
    intro b₀
    dsimp only [computeAllTripsPerm]
    rw [fold_trips_compute N S qs hnd (networkInitWire S b₀) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    funext w
    rcases w with _ | (⟨q, _ | ⟨⟩⟩ | ⟨⟩)
    · rfl
    · rfl
    · simp [networkInitWire, qs, hmem_qs q]
    · rfl
  let y := computeAllTripsPerm N (networkInitWire S b)
  let b' := b ^^ feasiblePlacementBool N S
  have hmc : mcnotPerm (allTripValidityWires Q n) (.inr (.inr ()))
      (vT_not_mem_allTripValidityWires Q n) y = computeAllTripsPerm N (networkInitWire S b') := by
    rw [mcnotPerm_apply_allCtrlTrue, hcomp b']
    have hy : y = computeAllTripsPerm N (networkInitWire S b) := rfl
    rw [hcomp b] at hy
    have hctrl : allCtrlTrue (allTripValidityWires Q n) y = feasiblePlacementBool N S := by
      apply Bool.eq_iff_iff.mpr
      rw [allCtrlTrue_eq_true_iff, feasiblePlacementBool_eq_true_iff,
        isFeasiblePlacement_iff_no_isolated]
      simp [allTripValidityWires, hy]
    have hyvT : y (.inr (.inr ())) = b := by simp [hy]
    funext w
    rcases w with _ | (⟨_, _ | ⟨⟩⟩ | ⟨⟩)
    · rw [Function.update_of_ne (by rintro ⟨⟩), hy]
    · rw [Function.update_of_ne (by rintro ⟨⟩), hy]
    · rw [Function.update_of_ne (by rintro ⟨⟩), hy]
    · rw [Function.update_self, hyvT, hctrl]
  dsimp only [networkValidPerm]
  rw [Equiv.trans_apply, Equiv.trans_apply]
  change (computeAllTripsPerm N).symm
    (mcnotPerm (allTripValidityWires Q n) (.inr (.inr ()))
      (vT_not_mem_allTripValidityWires Q n) y) = _
  rw [hmc, Equiv.symm_apply_apply]

end Papers.arxiv_2410_16231
