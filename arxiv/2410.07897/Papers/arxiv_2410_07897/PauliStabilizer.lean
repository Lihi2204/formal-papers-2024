module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evagoras Stylianou, Vladimir Sidorenko,
   Christian Deppe, Holger Boche, "Minimal Trellises for non-Degenerate and Degenerate Decoding
   of Quantum Stabilizer Codes", arXiv:2410.07897 (v1), https://arxiv.org/abs/2410.07897v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Hull
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Trace

/-!
# Effective Pauli Groups, Quantum Stabilizer Codes, and Memoryless Depolarizing Channels

Formalizes Sections 2.1, 3, and Example 1 (Section 5.2) of Stylianou, Sidorenko, Deppe, and Boche
(`arXiv:2410.07897v1`):
- `Pauli1`, `pauli1PhaseEquiv`, `phaseVecEquiv`, `pauli1Inner`, `pauliInner`,
  `pauliInner_eq_symplecticForm`: effective Pauli group $P_1^n \simeq \mathbb{F}_2^n \times
  \mathbb{F}_2^n$ and identification with `TauCeti.symplecticForm`.
- `pauliScalarCenter`, `effOfPauli`, `liftPauli`, `pauliQuotientEquiv`,
  `commute_iff_pauliInner_eq_zero`, `commute_or_anticommute`: quotient bridge from
  `QuantumInformation.pauliQubitGroup n` to $P_1^n$.
- `StabilizerCode`, `StabilizerCode.S_group`, `StabilizerCode.N_group`, `StabilizerCode.syndrome`,
  `StabilizerCode.codespace`, `StabilizerCode.finrank_codespace`: $[[n, k]]$ stabilizer codes,
  normalizer duality, cardinalities $|S|=2^{n-k}$, $|N|=2^{n+k}$, $|P_1^n/N|=2^{n-k}$,
  $|N/S|=2^{2k}$, syndrome cosets, and Hilbert codespace dimension $2^k$.
- `channelProb`, `depolarizingProb`, `sum_cosetMul_channelProb`: memoryless depolarizing channel
  and DML coset sum-product identity.
- `fourQubitCode`, `finrank_codespace_fourQubitCode`: canonical $[[4, 2, 2]]$ witness.
-/

@[expose] public section

namespace Papers.arxiv_2410_07897

open QuantumInformation

/-! ### 1. Effective Single-Qubit Pauli Group and Binary Phase Space -/

/-- Effective single-qubit Pauli group $P_1 = \mathcal{P}_1 / \{\pm I, \pm iI\}$. -/
inductive Pauli1 | I | X | Z | Y deriving DecidableEq, Repr
instance : Fintype Pauli1 where elems := {.I, .X, .Z, .Y}; complete a := by cases a <;> simp
@[simp] theorem fintype_card_pauli1 : Fintype.card Pauli1 = 4 := by decide

/-- Componentwise multiplication in the effective single-qubit Pauli group $P_1$. -/
def Pauli1.mul : Pauli1 → Pauli1 → Pauli1
  | .I, b => b | a, .I => a | .X, .X => .I | .Z, .Z => .I | .Y, .Y => .I
  | .X, .Z => .Y | .Z, .X => .Y | .X, .Y => .Z | .Y, .X => .Z | .Z, .Y => .X | .Y, .Z => .X

instance : CommGroup Pauli1 where
  mul := Pauli1.mul; one := .I; inv := id
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

theorem Pauli1.one_def : (1 : Pauli1) = .I := rfl
@[simp] theorem Pauli1.inv_eq_self (a : Pauli1) : a⁻¹ = a := rfl
@[simp] theorem Pauli1.mul_self (a : Pauli1) : a * a = 1 := by cases a <;> rfl
@[simp] theorem Pauli1.X_mul_Y : Pauli1.X * Pauli1.Y = Pauli1.Z := rfl
@[simp] theorem Pauli1.X_mul_Z : Pauli1.X * Pauli1.Z = Pauli1.Y := rfl
@[simp] theorem Pauli1.Y_mul_Z : Pauli1.Y * Pauli1.Z = Pauli1.X := rfl
@[simp] theorem Pauli1.Y_mul_X : Pauli1.Y * Pauli1.X = Pauli1.Z := rfl
@[simp] theorem Pauli1.Z_mul_X : Pauli1.Z * Pauli1.X = Pauli1.Y := rfl
@[simp] theorem Pauli1.Z_mul_Y : Pauli1.Z * Pauli1.Y = Pauli1.X := rfl
@[simp] theorem mul_self_effective {n : ℕ} (v : Fin n → Pauli1) : v * v = 1 :=
  funext fun i ↦ Pauli1.mul_self (v i)

/-- Conversion from `(x, z) : Bool × Bool` to `Pauli1`. -/
def Pauli1.ofBool : Bool → Bool → Pauli1
  | false, false => .I | true, false => .X | false, true => .Z | true, true => .Y
/-- Conversion from `Pauli1` to Boolean symplectic bits `(x, z) : Bool × Bool`. -/
def Pauli1.toBool : Pauli1 → Bool × Bool
  | .I => (false, false) | .X => (true, false) | .Z => (false, true) | .Y => (true, true)
@[simp] theorem Pauli1.ofBool_toBool (a : Pauli1) : Pauli1.ofBool a.toBool.1 a.toBool.2 = a := by
  cases a <;> rfl
@[simp] theorem Pauli1.toBool_ofBool (x z : Bool) : (Pauli1.ofBool x z).toBool = (x, z) := by
  cases x <;> cases z <;> rfl
@[simp] theorem Pauli1.ofBool_false_false : Pauli1.ofBool false false = 1 := rfl
@[simp] theorem Pauli1.ofBool_xor (x₁ z₁ x₂ z₂ : Bool) :
    Pauli1.ofBool (xor x₁ x₂) (xor z₁ z₂) = Pauli1.ofBool x₁ z₁ * Pauli1.ofBool x₂ z₂ := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;> rfl
@[simp] theorem Pauli1.ofBool_eq_one_iff (x z : Bool) :
    Pauli1.ofBool x z = 1 ↔ x = false ∧ z = false := by
  cases x <;> cases z <;> simp [Pauli1.ofBool, Pauli1.one_def]

private lemma zmod2_cases {P : ZMod 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ a : ZMod 2, P a
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1

/-- Bijection `Pauli1 ≃ (ZMod 2 × ZMod 2)` (`I ↦ (0,0), X ↦ (1,0), Z ↦ (0,1), Y ↦ (1,1)`). -/
def pauli1PhaseEquiv : Pauli1 ≃ (ZMod 2 × ZMod 2) where
  toFun | .I => (0, 0) | .X => (1, 0) | .Z => (0, 1) | .Y => (1, 1)
  invFun p := if p.1 = 0 then (if p.2 = 0 then .I else .Z) else (if p.2 = 0 then .X else .Y)
  left_inv a := by cases a <;> rfl
  right_inv p := by rcases p with ⟨x, z⟩; induction x using zmod2_cases <;>
    induction z using zmod2_cases <;> rfl
@[simp] theorem pauli1PhaseEquiv_one : pauli1PhaseEquiv 1 = 0 := rfl
@[simp] theorem pauli1PhaseEquiv_X : pauli1PhaseEquiv .X = (1, 0) := rfl
@[simp] theorem pauli1PhaseEquiv_Z : pauli1PhaseEquiv .Z = (0, 1) := rfl
@[simp] theorem pauli1PhaseEquiv_Y : pauli1PhaseEquiv .Y = (1, 1) := rfl
@[simp] theorem pauli1PhaseEquiv_symm_zero : pauli1PhaseEquiv.symm 0 = 1 := rfl
@[simp] theorem pauli1PhaseEquiv_mul (a b : Pauli1) :
    pauli1PhaseEquiv (a * b) = pauli1PhaseEquiv a + pauli1PhaseEquiv b := by
  cases a <;> cases b <;> decide
@[simp] theorem pauli1PhaseEquiv_symm_add (u v : ZMod 2 × ZMod 2) :
    pauli1PhaseEquiv.symm (u + v) = pauli1PhaseEquiv.symm u * pauli1PhaseEquiv.symm v :=
  pauli1PhaseEquiv.injective (by simp)

/-- Canonical bijection `(Fin n → Pauli1) ≃ ((Fin n → ZMod 2) × (Fin n → ZMod 2))`. -/
def phaseVecEquiv (n : ℕ) : (Fin n → Pauli1) ≃ ((Fin n → ZMod 2) × (Fin n → ZMod 2)) where
  toFun v := (fun i ↦ (pauli1PhaseEquiv (v i)).1, fun i ↦ (pauli1PhaseEquiv (v i)).2)
  invFun p i := pauli1PhaseEquiv.symm (p.1 i, p.2 i)
  left_inv v := funext fun i ↦ pauli1PhaseEquiv.left_inv (v i)
  right_inv p := Prod.ext
    (funext fun i ↦ congrArg Prod.fst (pauli1PhaseEquiv.right_inv (p.1 i, p.2 i)))
    (funext fun i ↦ congrArg Prod.snd (pauli1PhaseEquiv.right_inv (p.1 i, p.2 i)))
theorem phaseVecEquiv_apply {n : ℕ} (v : Fin n → Pauli1) : phaseVecEquiv n v =
    (fun i ↦ (pauli1PhaseEquiv (v i)).1, fun i ↦ (pauli1PhaseEquiv (v i)).2) := rfl
@[simp] theorem phaseVecEquiv_symm_apply {n : ℕ} (p : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (i : Fin n) : (phaseVecEquiv n).symm p i = pauli1PhaseEquiv.symm (p.1 i, p.2 i) := rfl
@[simp] theorem phaseVecEquiv_one (n : ℕ) : phaseVecEquiv n 1 = 0 := by ext i <;> rfl
@[simp] theorem phaseVecEquiv_mul {n : ℕ} (u v : Fin n → Pauli1) :
    phaseVecEquiv n (u * v) = phaseVecEquiv n u + phaseVecEquiv n v := by
  ext i <;> simp [phaseVecEquiv_apply]
@[simp] theorem phaseVecEquiv_inv {n : ℕ} (u : Fin n → Pauli1) :
    phaseVecEquiv n u⁻¹ = phaseVecEquiv n u := by ext i <;> simp [phaseVecEquiv_apply]
@[simp] theorem phaseVecEquiv_symm_zero (n : ℕ) : (phaseVecEquiv n).symm 0 = 1 := by ext i; rfl
@[simp] theorem phaseVecEquiv_symm_add {n : ℕ} (p q : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (phaseVecEquiv n).symm (p + q) = (phaseVecEquiv n).symm p * (phaseVecEquiv n).symm q :=
  funext fun i ↦ pauli1PhaseEquiv_symm_add (p.1 i, p.2 i) (q.1 i, q.2 i)

/-- The $\mathbb{F}_2$-subspace of `(Fin n → ZMod 2) × (Fin n → ZMod 2)` for `G ≤ P_1^n`. -/
def phaseSubmodule {n : ℕ} (G : Subgroup (Fin n → Pauli1)) :
    Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) where
  carrier := {p | (phaseVecEquiv n).symm p ∈ G}; zero_mem' := by simp [G.one_mem]
  add_mem' ha hb := by simpa using G.mul_mem ha hb
  smul_mem' c _ hp := by induction c using zmod2_cases; exacts [by simp [G.one_mem], by simpa]
/-- The subgroup of `Fin n → Pauli1` for an $\mathbb{F}_2$-subspace of binary phase space. -/
def pauliSubgroup {n : ℕ} (V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    Subgroup (Fin n → Pauli1) where
  carrier := {v | phaseVecEquiv n v ∈ V}; one_mem' := by simp
  mul_mem' ha hb := by
    change phaseVecEquiv n (_ * _) ∈ V; rw [phaseVecEquiv_mul]; exact V.add_mem ha hb
  inv_mem' ha := by change phaseVecEquiv n _⁻¹ ∈ V; rwa [phaseVecEquiv_inv]
@[simp] theorem mem_phaseSubmodule {n : ℕ} {G : Subgroup (Fin n → Pauli1)}
    {p : (Fin n → ZMod 2) × (Fin n → ZMod 2)} :
    p ∈ phaseSubmodule G ↔ (phaseVecEquiv n).symm p ∈ G := Iff.rfl
@[simp] theorem mem_pauliSubgroup {n : ℕ}
    {V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))} {v : Fin n → Pauli1} :
    v ∈ pauliSubgroup V ↔ phaseVecEquiv n v ∈ V := Iff.rfl
@[simp] theorem pauliSubgroup_phaseSubmodule {n : ℕ} (G : Subgroup (Fin n → Pauli1)) :
    pauliSubgroup (phaseSubmodule G) = G := by ext v; simp
@[simp] theorem phaseSubmodule_pauliSubgroup {n : ℕ}
    (V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    phaseSubmodule (pauliSubgroup V) = V := by ext p; simp

/-- Mapping `Subgroup.closure s` to phase space yields `Submodule.span (ZMod 2)` of the image. -/
theorem phaseSubmodule_closure {n : ℕ} (s : Set (Fin n → Pauli1)) :
    phaseSubmodule (Subgroup.closure s) = Submodule.span (ZMod 2) (phaseVecEquiv n '' s) := by
  refine le_antisymm (fun p hp ↦ ?_) (Submodule.span_le.mpr fun _ ⟨v, hv, h⟩ ↦ h ▸ by
    simpa using Subgroup.subset_closure (G := Fin n → Pauli1) hv)
  have h : ∀ v ∈ Subgroup.closure s,
      phaseVecEquiv n v ∈ Submodule.span (ZMod 2) (phaseVecEquiv n '' s) := fun v hv ↦
    Subgroup.closure_induction (fun x hx ↦ Submodule.subset_span ⟨x, hx, rfl⟩) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [phaseVecEquiv_mul]; exact Submodule.add_mem _ hx hy)
      (fun _ _ hx ↦ by rwa [phaseVecEquiv_inv]) hv
  simpa using h ((phaseVecEquiv n).symm p) hp

/-- Order of `G ≤ (Fin n → Pauli1)` equals `2 ^ finrank (ZMod 2) (phaseSubmodule G)`. -/
theorem natCard_subgroup_eq_pow_finrank {n : ℕ} (G : Subgroup (Fin n → Pauli1)) :
    Nat.card G = 2 ^ Module.finrank (ZMod 2) (phaseSubmodule G) := by
  rw [Nat.card_congr (⟨fun v ↦ ⟨phaseVecEquiv n v.1, by simp⟩,
    fun p ↦ ⟨(phaseVecEquiv n).symm p.1, p.2⟩, fun v ↦ Subtype.ext ((phaseVecEquiv n).left_inv v.1),
    fun p ↦ Subtype.ext ((phaseVecEquiv n).right_inv p.1)⟩ : ↥G ≃ ↥(phaseSubmodule G)),
    Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

/-- Single-qubit symplectic inner product `a * b` in `ZMod 2`: `1` iff `a ≠ b ∧ a ≠ I ∧ b ≠ I`. -/
def pauli1Inner (a b : Pauli1) : ZMod 2 := if a ≠ b ∧ a ≠ Pauli1.I ∧ b ≠ Pauli1.I then 1 else 0
/-- $n$-qubit symplectic inner product `a * b = ∑ i, pauli1Inner (a i) (b i)` in `ZMod 2`. -/
def pauliInner {n : ℕ} (a b : Fin n → Pauli1) : ZMod 2 := ∑ i : Fin n, pauli1Inner (a i) (b i)

/-- **Symplectic identification**: `pauliInner` equals `TauCeti.symplecticForm`. -/
theorem pauliInner_eq_symplecticForm {n : ℕ} (a b : Fin n → Pauli1) :
    pauliInner a b = TauCeti.symplecticForm (phaseVecEquiv n a) (phaseVecEquiv n b) := by
  rw [TauCeti.symplecticForm_apply, pauliInner]
  simp only [phaseVecEquiv_apply, dotProduct, sub_eq_add_neg, CharTwo.neg_eq,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    generalize a i = x; generalize b i = y; cases x <;> cases y <;> decide
@[simp] theorem pauliInner_self {n : ℕ} (a : Fin n → Pauli1) : pauliInner a a = 0 := by
  rw [pauliInner_eq_symplecticForm]; exact TauCeti.isAlt_symplecticForm _
theorem pauliInner_comm {n : ℕ} (a b : Fin n → Pauli1) : pauliInner a b = pauliInner b a := by
  simp only [pauliInner_eq_symplecticForm, TauCeti.symplecticForm_apply, sub_eq_add_neg,
    CharTwo.neg_eq, dotProduct_comm (phaseVecEquiv n a).1, dotProduct_comm (phaseVecEquiv n a).2]
  exact add_comm _ _
@[simp] theorem pauliInner_one_left {n : ℕ} (b : Fin n → Pauli1) : pauliInner 1 b = 0 := by
  simp [pauliInner_eq_symplecticForm]
@[simp] theorem pauliInner_one_right {n : ℕ} (a : Fin n → Pauli1) : pauliInner a 1 = 0 := by
  rw [pauliInner_comm, pauliInner_one_left]
theorem pauliInner_mul_left {n : ℕ} (a₁ a₂ b : Fin n → Pauli1) :
    pauliInner (a₁ * a₂) b = pauliInner a₁ b + pauliInner a₂ b := by
  simp_rw [pauliInner_eq_symplecticForm, phaseVecEquiv_mul, map_add, LinearMap.add_apply]
theorem pauliInner_mul_right {n : ℕ} (a b₁ b₂ : Fin n → Pauli1) :
    pauliInner a (b₁ * b₂) = pauliInner a b₁ + pauliInner a b₂ := by
  simp_rw [pauliInner_eq_symplecticForm, phaseVecEquiv_mul, map_add]

/-! ### 2. Bridge to the Concrete Unitary Pauli Group `QuantumInformation.pauliQubitGroup` -/

private lemma pauliNUnitary_inj {n : ℕ} {k₁ k₂ : ZMod 4} {x₁ z₁ x₂ z₂ : Fin n → Bool}
    (h : pauliNUnitary k₁ x₁ z₁ = pauliNUnitary k₂ x₂ z₂) : k₁ = k₂ ∧ x₁ = x₂ ∧ z₁ = z₂ :=
  let ht := @pauliNUnitary_injective n (k₁, x₁, z₁) (k₂, x₂, z₂) h
  ⟨(Prod.mk.inj ht).1, (Prod.mk.inj (Prod.mk.inj ht).2).1, (Prod.mk.inj (Prod.mk.inj ht).2).2⟩
private lemma equivPauliQubitGroup_one (n : ℕ) :
    (1 : ↥(pauliQubitGroup n)) = equivPauliQubitGroup n (0, fun _ ↦ false, fun _ ↦ false) :=
  Subtype.ext (Subtype.ext (congrArg Subtype.val pauliNUnitary_zero_false_false.symm))
private lemma equivPauliQubitGroup_mul {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    equivPauliQubitGroup n (k₁, x₁, z₁) * equivPauliQubitGroup n (k₂, x₂, z₂) =
      equivPauliQubitGroup n (k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i),
        fun i ↦ xor (x₁ i) (x₂ i), fun i ↦ xor (z₁ i) (z₂ i)) :=
  Subtype.ext (pauliNUnitary_mul k₁ k₂ x₁ z₁ x₂ z₂)

/-- The scalar center $\{\pm I^{\otimes n}, \pm i I^{\otimes n}\}$ inside `pauliQubitGroup n`. -/
def pauliScalarCenter (n : ℕ) : Subgroup ↥(pauliQubitGroup n) where
  carrier := {g | ∃ c : ZMod 4, g.1 = pauliNUnitary c (fun _ ↦ false) (fun _ ↦ false)}
  mul_mem' := by rintro _ _ ⟨ca, ha⟩ ⟨cb, hb⟩; exact ⟨ca + cb, by
    rw [Subgroup.coe_mul, ha, hb, pauliNUnitary_mul]; simp⟩
  one_mem' := ⟨0, pauliNUnitary_zero_false_false.symm⟩
  inv_mem' := by rintro _ ⟨c, hc⟩; exact ⟨-c, by rw [Subgroup.coe_inv, hc, pauliNUnitary_inv]⟩
theorem mem_pauliScalarCenter_iff {n : ℕ} {g : ↥(pauliQubitGroup n)} : g ∈ pauliScalarCenter n ↔
    ∃ c : ZMod 4, g.1 = pauliNUnitary c (fun _ ↦ false) (fun _ ↦ false) := Iff.rfl

/-- Every element of `pauliScalarCenter n` lies in the center of `pauliQubitGroup n`. -/
theorem pauliScalarCenter_le_center (n : ℕ) :
    pauliScalarCenter n ≤ Subgroup.center ↥(pauliQubitGroup n) := by
  intro g ⟨c, hc⟩; rw [Subgroup.mem_center_iff]; intro h
  obtain ⟨k, x, z, hk⟩ := mem_pauliQubitGroup_iff.mp h.2
  apply Subtype.ext; rw [Subgroup.coe_mul, Subgroup.coe_mul, hc, hk, pauliNUnitary_mul,
    pauliNUnitary_mul]; simp [add_comm k c]
instance instNormalPauliScalarCenter (n : ℕ) : (pauliScalarCenter n).Normal where
  conj_mem g hg h := by
    rwa [Subgroup.mem_center_iff.mp (pauliScalarCenter_le_center n hg) h, mul_inv_cancel_right]

/-- The scalar center `pauliScalarCenter n` has order $4$. -/
theorem natCard_pauliScalarCenter (n : ℕ) : Nat.card ↥(pauliScalarCenter n) = 4 := by
  let f : ZMod 4 → ↥(pauliScalarCenter n) := fun c ↦
    ⟨equivPauliQubitGroup n (c, fun _ ↦ false, fun _ ↦ false), ⟨c, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f
    ⟨fun a b hab ↦ (pauliNUnitary_inj (congrArg (fun x : ↥(pauliScalarCenter n) ↦ x.1.1) hab)).1,
     fun ⟨_, c, hc⟩ ↦ ⟨c, Subtype.ext (Subtype.ext hc.symm)⟩⟩), Nat.card_zmod]

/-- Canonical quotient homomorphism from `pauliQubitGroup n` to `Fin n → Pauli1`. -/
noncomputable def effOfPauli {n : ℕ} : ↥(pauliQubitGroup n) →* (Fin n → Pauli1) where
  toFun g i := let p := (equivPauliQubitGroup n).symm g; Pauli1.ofBool (p.2.1 i) (p.2.2 i)
  map_one' := by ext i; dsimp only; rw [equivPauliQubitGroup_one, Equiv.symm_apply_apply]; rfl
  map_mul' a b := by
    obtain ⟨⟨k₁, x₁, z₁⟩, rfl⟩ := (equivPauliQubitGroup n).surjective a
    obtain ⟨⟨k₂, x₂, z₂⟩, rfl⟩ := (equivPauliQubitGroup n).surjective b
    ext i; dsimp only; rw [equivPauliQubitGroup_mul]; simp
@[simp] theorem effOfPauli_pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    effOfPauli ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ =
      fun i ↦ Pauli1.ofBool (x i) (z i) := funext fun i ↦
  congrArg (fun p : ZMod 4 × (Fin n → Bool) × (Fin n → Bool) ↦
    Pauli1.ofBool (p.2.1 i) (p.2.2 i)) (equivPauliQubitGroup_symm_apply k x z)
private lemma effOfPauli_equiv {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    effOfPauli (equivPauliQubitGroup n (k, x, z)) = fun i ↦ Pauli1.ofBool (x i) (z i) :=
  effOfPauli_pauliNUnitary k x z

/-- Canonical unity-phase representative `liftPauli v` in `pauliQubitGroup n` (`k = 0`). -/
noncomputable def liftPauli {n : ℕ} (v : Fin n → Pauli1) : ↥(pauliQubitGroup n) :=
  ⟨pauliNUnitary 0 (fun i ↦ (v i).toBool.1) (fun i ↦ (v i).toBool.2),
    pauliNUnitary_mem_pauliQubitGroup _ _ _⟩
@[simp] theorem effOfPauli_liftPauli {n : ℕ} (v : Fin n → Pauli1) : effOfPauli (liftPauli v) = v :=
  funext fun i ↦ (congrFun (effOfPauli_pauliNUnitary 0 _ _) i).trans (Pauli1.ofBool_toBool (v i))
theorem effOfPauli_surjective (n : ℕ) : Function.Surjective (effOfPauli (n := n)) :=
  fun v ↦ ⟨liftPauli v, effOfPauli_liftPauli v⟩
theorem ker_effOfPauli (n : ℕ) : (effOfPauli (n := n)).ker = pauliScalarCenter n := by
  ext g; rw [MonoidHom.mem_ker, mem_pauliScalarCenter_iff]
  obtain ⟨⟨k, x, z⟩, rfl⟩ := (equivPauliQubitGroup n).surjective g; rw [effOfPauli_equiv]
  refine ⟨fun h ↦ ⟨k, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hxz := fun i ↦ (Pauli1.ofBool_eq_one_iff _ _).mp (congrFun h i)
    rw [show x = fun _ ↦ false from funext fun i ↦ (hxz i).1,
      show z = fun _ ↦ false from funext fun i ↦ (hxz i).2]; rfl
  · obtain ⟨_, hx, hz⟩ := pauliNUnitary_inj hc; subst hx hz; ext i; simp

/-- Canonical quotient isomorphism `↥(pauliQubitGroup n) ⧸ pauliScalarCenter n ≃* P_1^n`. -/
noncomputable def pauliQuotientEquiv (n : ℕ) :
    (↥(pauliQubitGroup n) ⧸ pauliScalarCenter n) ≃* (Fin n → Pauli1) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_effOfPauli n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective effOfPauli (effOfPauli_surjective n))
theorem natCard_effectivePauli (n : ℕ) : Nat.card (Fin n → Pauli1) = 2 ^ (2 * n) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, fintype_card_pauli1, Fintype.card_fin,
    show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
theorem natCard_quotient_pauliQubitGroup (n : ℕ) :
    Nat.card (↥(pauliQubitGroup n) ⧸ pauliScalarCenter n) = 2 ^ (2 * n) := by
  rw [Nat.card_congr (pauliQuotientEquiv n).toEquiv, natCard_effectivePauli]

private lemma pauliMulPhase_sum_sub {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    (∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) -
      (∑ i : Fin n, pauliMulPhase (x₂ i) (z₂ i) (x₁ i) (z₁ i)) =
      (2 : ZMod 4) * ((pauliInner (fun i ↦ Pauli1.ofBool (x₁ i) (z₁ i))
        (fun i ↦ Pauli1.ofBool (x₂ i) (z₂ i))).val : ZMod 4) := by
  classical
  have h1 : ∀ a b c d : Bool, pauliMulPhase a b c d - pauliMulPhase c d a b =
      (2 : ZMod 4) * ((pauli1Inner (Pauli1.ofBool a b) (Pauli1.ofBool c d)).val : ZMod 4) :=
    fun a b c d ↦ by cases a <;> cases b <;> cases c <;> cases d <;> decide
  have hsum : ∀ f : Fin n → ZMod 2, (∑ i : Fin n, (2 : ZMod 4) * ((f i).val : ZMod 4)) =
      (2 : ZMod 4) * (((∑ i : Fin n, f i).val : ℕ) : ZMod 4) := fun f ↦ by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      rw [Finset.sum_insert his, Finset.sum_insert his, ih]
      generalize f i = a; generalize ∑ j ∈ s, f j = b
      induction a using zmod2_cases <;> induction b using zmod2_cases <;> decide
  rw [← Finset.sum_sub_distrib]; simp_rw [h1, hsum]; rfl
private lemma two_mul_zmod2_val_eq_zero_iff (a : ZMod 2) :
    (2 : ZMod 4) * ((a.val : ℕ) : ZMod 4) = 0 ↔ a = 0 := by
  induction a using zmod2_cases <;> decide

/-- **Commutation characterization**: `A, B ∈ pauliQubitGroup n` commute iff
`pauliInner (effOfPauli A) (effOfPauli B) = 0`. -/
theorem commute_iff_pauliInner_eq_zero (n : ℕ) (A B : ↥(pauliQubitGroup n)) :
    A * B = B * A ↔ pauliInner (effOfPauli A) (effOfPauli B) = 0 := by
  obtain ⟨⟨k₁, x₁, z₁⟩, rfl⟩ := (equivPauliQubitGroup n).surjective A
  obtain ⟨⟨k₂, x₂, z₂⟩, rfl⟩ := (equivPauliQubitGroup n).surjective B
  rw [equivPauliQubitGroup_mul, equivPauliQubitGroup_mul, effOfPauli_equiv, effOfPauli_equiv]
  have hsum := pauliMulPhase_sum_sub x₁ z₁ x₂ z₂
  refine ⟨fun h ↦ ?_, fun hinner ↦ ?_⟩
  · have hk := (pauliNUnitary_inj (congrArg Subtype.val h)).1
    rw [add_comm k₂ k₁] at hk; have hs := sub_eq_zero.mpr (add_left_cancel hk)
    rwa [hsum, two_mul_zmod2_val_eq_zero_iff] at hs
  · rw [(two_mul_zmod2_val_eq_zero_iff _).mpr hinner, sub_eq_zero] at hsum
    exact congrArg (equivPauliQubitGroup n) (Prod.ext (by rw [hsum, add_comm k₁ k₂])
      (Prod.ext (funext fun i ↦ Bool.xor_comm _ _) (funext fun i ↦ Bool.xor_comm _ _)))

/-- Any two elements of `pauliQubitGroup n` either commute or anticommute. -/
theorem commute_or_anticommute {n : ℕ} (A B : ↥(pauliQubitGroup n)) :
    A * B = B * A ∨ (A.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * B.1.1 = -(B.1.1 * A.1.1) := by
  by_cases h : pauliInner (effOfPauli A) (effOfPauli B) = 0
  · exact Or.inl ((commute_iff_pauliInner_eq_zero n A B).mpr h)
  · right; obtain ⟨⟨k₁, x₁, z₁⟩, rfl⟩ := (equivPauliQubitGroup n).surjective A
    obtain ⟨⟨k₂, x₂, z₂⟩, rfl⟩ := (equivPauliQubitGroup n).surjective B
    rw [effOfPauli_equiv, effOfPauli_equiv] at h
    have h1 : pauliInner (fun i ↦ Pauli1.ofBool (x₁ i) (z₁ i))
        (fun i ↦ Pauli1.ofBool (x₂ i) (z₂ i)) = 1 := by
      generalize pauliInner _ _ = t at h ⊢; induction t using zmod2_cases <;> simp_all
    have hdiff : (∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) =
        2 + ∑ i : Fin n, pauliMulPhase (x₂ i) (z₂ i) (x₁ i) (z₁ i) :=
      sub_eq_iff_eq_add.mp (by rw [pauliMulPhase_sum_sub, h1]; decide)
    change pauliNMat k₁ x₁ z₁ * pauliNMat k₂ x₂ z₂ = -(pauliNMat k₂ x₂ z₂ * pauliNMat k₁ x₁ z₁)
    rw [pauliNMat_mul, pauliNMat_mul, hdiff]; ext a b
    simp only [pauliNMat_def, Matrix.neg_apply, Bool.xor_comm]
    rw [show k₁ + k₂ + (2 + ∑ i, pauliMulPhase (x₂ i) (z₂ i) (x₁ i) (z₁ i)) =
        2 + (k₂ + k₁ + ∑ i, pauliMulPhase (x₂ i) (z₂ i) (x₁ i) (z₁ i)) by ring,
      pauliPhase_add, pauliPhase_two]; ring

/-! ### 3. Stabilizer Codes, Normalizer, Syndromes, and Hilbert Codespace -/

/-- An $[[n, k]]$ quantum stabilizer code with abelian unitary stabilizer group `S_unitary`
not containing $-I^{\otimes n}$ and $n - k$ independent generators `gens`. -/
structure StabilizerCode (n k : ℕ) where
  hk : k ≤ n
  /-- Abelian unitary stabilizer subgroup `S_unitary ≤ pauliQubitGroup n`. -/
  S_unitary : Subgroup ↥(pauliQubitGroup n)
  S_comm : ∀ a ∈ S_unitary, ∀ b ∈ S_unitary, a * b = b * a
  negOne_not_mem : equivPauliQubitGroup n (2, fun _ ↦ false, fun _ ↦ false) ∉ S_unitary
  /-- Generating family of $n - k$ independent stabilizer elements. -/
  gens : Fin (n - k) → ↥S_unitary
  closure_gens : Subgroup.closure (Set.range (Subtype.val ∘ gens)) = S_unitary
  gens_linearIndependent :
    LinearIndependent (ZMod 2) (fun i : Fin (n - k) ↦ phaseVecEquiv n (effOfPauli (gens i).1))

namespace StabilizerCode
variable {n k : ℕ} (C : StabilizerCode n k)

/-- Effective Pauli vector `s_i ∈ P_1^n` of the `i`-th stabilizer generator. -/
noncomputable def effGen (i : Fin (n - k)) : Fin n → Pauli1 := effOfPauli (C.gens i).1
/-- Effective stabilizer subgroup $S \le P_1^n$. -/
noncomputable def S_group : Subgroup (Fin n → Pauli1) := C.S_unitary.map effOfPauli
/-- $\mathbb{F}_2$-phase-space subspace corresponding to `C.S_group`. -/
noncomputable def S_eff : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  phaseSubmodule C.S_group
/-- Symplectic dual normalizer subspace `N_eff = S_eff^⊥s`. -/
noncomputable def N_eff : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  TauCeti.symplecticDual C.S_eff
/-- Effective normalizer group $N \le P_1^n$ consisting of all vectors orthogonal to $S$. -/
noncomputable def N_group : Subgroup (Fin n → Pauli1) := pauliSubgroup C.N_eff
theorem S_group_eq_closure : C.S_group = Subgroup.closure (Set.range C.effGen) := by
  rw [S_group, ← C.closure_gens, MonoidHom.map_closure, ← Set.range_comp]; rfl
theorem S_eff_eq_span :
    C.S_eff = Submodule.span (ZMod 2) (Set.range fun i ↦ phaseVecEquiv n (C.effGen i)) := by
  rw [S_eff, S_group_eq_closure, phaseSubmodule_closure, ← Set.range_comp]; rfl
theorem finrank_S_eff : Module.finrank (ZMod 2) C.S_eff = n - k := by
  rw [C.S_eff_eq_span]
  exact (finrank_span_eq_card (R := ZMod 2) C.gens_linearIndependent).trans (Fintype.card_fin _)
theorem natCard_S_group : Nat.card ↥C.S_group = 2 ^ (n - k) := by
  rw [natCard_subgroup_eq_pow_finrank, ← S_eff, C.finrank_S_eff]

/-- Stabilizers are symplectically self-orthogonal: `C.S_eff ≤ C.N_eff`. -/
theorem S_eff_le_N_eff : C.S_eff ≤ C.N_eff := fun u hu ↦ by
  rw [N_eff, TauCeti.mem_symplecticDual]; intro v hv
  obtain ⟨a, ha, ha_eq⟩ := mem_phaseSubmodule.mp hv
  obtain ⟨b, hb, hb_eq⟩ := mem_phaseSubmodule.mp hu
  simpa [pauliInner_eq_symplecticForm, ha_eq, hb_eq] using
    (commute_iff_pauliInner_eq_zero n a b).mp (C.S_comm a ha b hb)
theorem S_group_le_N_group : C.S_group ≤ C.N_group := fun _ hv ↦
  C.S_eff_le_N_eff (by simpa [S_eff] using hv)
theorem finrank_N_eff : Module.finrank (ZMod 2) C.N_eff = n + k := by
  let B : LinearMap.BilinForm (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
    TauCeti.symplecticForm
  have h := LinearMap.BilinForm.finrank_orthogonal TauCeti.nondegenerate_symplecticForm C.S_eff
  rw [show B.orthogonal C.S_eff = C.N_eff from by ext v; simp [B, N_eff], Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, C.finrank_S_eff] at h
  have hk := C.hk; omega
theorem natCard_N_group : Nat.card ↥C.N_group = 2 ^ (n + k) := by
  rw [N_group, natCard_subgroup_eq_pow_finrank, phaseSubmodule_pauliSubgroup, C.finrank_N_eff]

private lemma scalar_mem_S_unitary_eq_one {c : ZMod 4}
    (hc : equivPauliQubitGroup n (c, fun _ ↦ false, fun _ ↦ false) ∈ C.S_unitary) : c = 0 := by
  have h2 : ∀ d : ZMod 4, d + d = 2 →
      equivPauliQubitGroup n (d, fun _ ↦ false, fun _ ↦ false) ∈ C.S_unitary → False :=
    fun d hd hmem ↦ C.negOne_not_mem (by
      simpa [equivPauliQubitGroup_mul, hd] using C.S_unitary.mul_mem hmem hmem)
  match c with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact absurd hc (h2 1 rfl)
  | ⟨2, _⟩ => exact absurd hc C.negOne_not_mem | ⟨3, _⟩ => exact absurd hc (h2 3 rfl)
theorem S_unitary_inf_pauliScalarCenter_eq_bot : C.S_unitary ⊓ pauliScalarCenter n = ⊥ := by
  rw [eq_bot_iff]; intro g ⟨hgS, c, hc⟩
  have hge : g = equivPauliQubitGroup n (c, fun _ ↦ false, fun _ ↦ false) := Subtype.ext hc
  have hc0 := C.scalar_mem_S_unitary_eq_one (hge ▸ hgS); subst hc0
  rw [Subgroup.mem_bot, hge, ← equivPauliQubitGroup_one]

/-- Restricting `effOfPauli` to `C.S_unitary` yields a group isomorphism onto `C.S_group`. -/
noncomputable def S_unitaryMulEquivS_group : ↥C.S_unitary ≃* ↥C.S_group :=
  MulEquiv.ofBijective ({
    toFun := fun g ↦ ⟨effOfPauli g.1, Subgroup.mem_map_of_mem effOfPauli g.2⟩
    map_one' := Subtype.ext effOfPauli.map_one
    map_mul' := fun a b ↦ Subtype.ext (effOfPauli.map_mul a.1 b.1) } : ↥C.S_unitary →* ↥C.S_group)
    ⟨fun a b hab ↦ by
      have hker : a.1 * b.1⁻¹ ∈ C.S_unitary ⊓ pauliScalarCenter n := by
        rw [Subgroup.mem_inf]; refine ⟨C.S_unitary.mul_mem a.2 (C.S_unitary.inv_mem b.2), ?_⟩
        have hval : effOfPauli a.1 = effOfPauli b.1 := congrArg Subtype.val hab
        rw [← ker_effOfPauli, MonoidHom.mem_ker, map_mul, map_inv, hval, mul_inv_cancel]
      rw [C.S_unitary_inf_pauliScalarCenter_eq_bot, Subgroup.mem_bot] at hker
      exact Subtype.ext (mul_inv_eq_one.mp hker), fun ⟨_, g, hg, rfl⟩ ↦ ⟨⟨g, hg⟩, rfl⟩⟩
theorem natCard_S_unitary : Nat.card ↥C.S_unitary = 2 ^ (n - k) := by
  rw [Nat.card_congr C.S_unitaryMulEquivS_group.toEquiv, C.natCard_S_group]
theorem mem_S_unitary_sq_eq_one {g : ↥(pauliQubitGroup n)} (hg : g ∈ C.S_unitary) : g * g = 1 := by
  obtain ⟨⟨c, x, z⟩, rfl⟩ := (equivPauliQubitGroup n).surjective g
  have hsq : equivPauliQubitGroup n (c, x, z) * equivPauliQubitGroup n (c, x, z) =
      equivPauliQubitGroup n (c + c, fun _ ↦ false, fun _ ↦ false) := by
    rw [equivPauliQubitGroup_mul]; simp [pauliMulPhase_self]
  have hc0 := C.scalar_mem_S_unitary_eq_one (hsq ▸ C.S_unitary.mul_mem hg hg)
  rw [hsq, hc0, ← equivPauliQubitGroup_one]

/-- Syndrome vector `σ(e) ∈ F_2^{n - k}` of an effective error `e : Fin n → Pauli1`. -/
noncomputable def syndrome (e : Fin n → Pauli1) : Fin (n - k) → ZMod 2 :=
  fun i ↦ pauliInner (C.effGen i) e
theorem syndrome_def (e : Fin n → Pauli1) :
    C.syndrome e = fun i ↦ pauliInner (C.effGen i) e := rfl
@[simp] theorem syndrome_one : C.syndrome 1 = 0 := by ext i; simp [syndrome_def]
@[simp] theorem syndrome_mul (e₁ e₂ : Fin n → Pauli1) :
    C.syndrome (e₁ * e₂) = C.syndrome e₁ + C.syndrome e₂ := by
  ext i; simp [syndrome_def, pauliInner_mul_right]
theorem syndrome_eq_zero_iff_mem_N_group (e : Fin n → Pauli1) :
    C.syndrome e = 0 ↔ e ∈ C.N_group := by
  rw [N_group, mem_pauliSubgroup, N_eff, TauCeti.mem_symplecticDual, C.S_eff_eq_span]
  refine ⟨fun h u hu ↦ ?_, fun h ↦ by
    ext i; dsimp only [syndrome]; rw [pauliInner_eq_symplecticForm, Pi.zero_apply]
    exact h _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  induction hu using Submodule.span_induction with
  | mem _ hx => obtain ⟨i, rfl⟩ := hx; rw [← pauliInner_eq_symplecticForm]; exact congrFun h i
  | zero => simp | add _ _ _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul _ _ _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]

theorem syndrome_surjective : Function.Surjective C.syndrome := by
  let L : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2] (Fin (n - k) → ZMod 2) :=
    { toFun := fun p i ↦ TauCeti.symplecticForm (phaseVecEquiv n (C.effGen i)) p
      map_add' := fun p q ↦ by ext i; simp [TauCeti.symplecticForm_apply, dotProduct_add]; ring
      map_smul' := fun c p ↦ by ext i; simp }
  have hL : ∀ v, L (phaseVecEquiv n v) = C.syndrome v := fun v ↦ by
    ext i; exact (pauliInner_eq_symplecticForm (C.effGen i) v).symm
  have hker : LinearMap.ker L = C.N_eff := by
    ext p; rw [LinearMap.mem_ker, ← (phaseVecEquiv n).apply_symm_apply p, hL,
      C.syndrome_eq_zero_iff_mem_N_group, N_group, mem_pauliSubgroup,
      (phaseVecEquiv n).apply_symm_apply]
  have hrn := L.finrank_range_add_finrank_ker
  rw [hker, C.finrank_N_eff, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hrn
  intro y; obtain ⟨p, hp⟩ := (Submodule.eq_top_of_finrank_eq (by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; have hk := C.hk; omega) :
    LinearMap.range L = ⊤) ▸ Submodule.mem_top (R := ZMod 2) (x := y)
  exact ⟨(phaseVecEquiv n).symm p, by rw [← hL, (phaseVecEquiv n).apply_symm_apply, hp]⟩

/-- Two effective errors share the same syndrome iff they lie in the same coset of `C.N_group`. -/
theorem syndrome_eq_iff (e₁ e₂ : Fin n → Pauli1) :
    C.syndrome e₁ = C.syndrome e₂ ↔ ∃ m ∈ C.N_group, e₁ = e₂ * m := by
  refine ⟨fun h ↦ ⟨e₂ * e₁, (C.syndrome_eq_zero_iff_mem_N_group _).mp ?_,
      by rw [← mul_assoc, mul_self_effective, one_mul]⟩,
    fun ⟨m, hm, he⟩ ↦ by
      subst he; rw [C.syndrome_mul, (C.syndrome_eq_zero_iff_mem_N_group m).mpr hm, add_zero]⟩
  rw [C.syndrome_mul, h]; ext i; exact CharTwo.add_self_eq_zero _
theorem natCard_quotient_N_group : Nat.card ((Fin n → Pauli1) ⧸ C.N_group) = 2 ^ (n - k) := by
  have h := Subgroup.card_mul_index C.N_group
  rw [Subgroup.index_eq_card, natCard_effectivePauli, C.natCard_N_group] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity)
    (h.trans (by rw [← pow_add]; congr 1; have hk := C.hk; omega))
theorem natCard_quotient_N_S :
    Nat.card (↥C.N_group ⧸ C.S_group.subgroupOf C.N_group) = 2 ^ (2 * k) := by
  have h := Subgroup.card_mul_index (C.S_group.subgroupOf C.N_group)
  rw [Subgroup.index_eq_card, C.natCard_N_group, Nat.card_congr
    (⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x ↦ ⟨⟨x.1, C.S_group_le_N_group x.2⟩, x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : ↥(C.S_group.subgroupOf C.N_group) ≃ ↥C.S_group),
    C.natCard_S_group] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity)
    (h.trans (by rw [← pow_add]; congr 1; have hk := C.hk; omega))

/-- Hilbert codespace $\mathcal{Q} \le \mathrm{QubitSpace}(n)$, common $+1$ eigenspace of `S`. -/
noncomputable def codespace : Submodule ℂ (QubitSpace n) where
  carrier := {ψ | ∀ g ∈ C.S_unitary, Matrix.toEuclideanLin g.1.1 ψ = ψ}; zero_mem' _ _ := map_zero _
  add_mem' ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  smul_mem' _ _ ha g hg := by rw [map_smul, ha g hg]
theorem mem_codespace_iff {ψ : QubitSpace n} :
    ψ ∈ C.codespace ↔ ∀ g ∈ C.S_unitary, Matrix.toEuclideanLin g.1.1 ψ = ψ := Iff.rfl
private lemma toEuclideanLin_mul_matrix (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul]
private lemma toEuclideanLin_one_matrix :
    Matrix.toEuclideanLin (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = LinearMap.id := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]

theorem mem_codespace_iff_gens {ψ : QubitSpace n} :
    ψ ∈ C.codespace ↔ ∀ i : Fin (n - k), Matrix.toEuclideanLin (C.gens i).1.1.1 ψ = ψ := by
  refine ⟨fun h i ↦ h (C.gens i).1 (C.gens i).2, fun hgens g hg ↦ ?_⟩
  rw [← C.closure_gens] at hg
  induction hg using Subgroup.closure_induction with
  | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact hgens i
  | one => rw [Subgroup.coe_one, Matrix.UnitaryGroup.one_val, toEuclideanLin_one_matrix]; rfl
  | mul _ _ _ _ ha hb =>
    rw [Subgroup.coe_mul, Matrix.UnitaryGroup.mul_val, toEuclideanLin_mul_matrix,
      LinearMap.comp_apply, hb, ha]
  | inv a _ ha =>
    have hinv : (a⁻¹).1.1 * a.1.1 = 1 := by
      rw [Subgroup.coe_inv, ← Matrix.UnitaryGroup.mul_val, inv_mul_cancel,
        Matrix.UnitaryGroup.one_val]
    nth_rw 1 [← ha]
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_matrix, hinv, toEuclideanLin_one_matrix,
      LinearMap.id_apply]
theorem mem_codespace_map_S_unitary {g : ↥(pauliQubitGroup n)} (hg : g ∈ C.S_unitary)
    {ψ : QubitSpace n} (hψ : ψ ∈ C.codespace) :
    Matrix.toEuclideanLin g.1.1 ψ ∈ C.codespace := by rw [hψ g hg]; exact hψ

/-- Errors differing by a right stabilizer factor act identically on `C.codespace`. -/
theorem toEuclideanLin_eq_of_eq_mul_mem_S_unitary {E₁ E₂ A : ↥(pauliQubitGroup n)}
    (hA : A ∈ C.S_unitary) (hE : E₁ = E₂ * A) {ψ : QubitSpace n} (hψ : ψ ∈ C.codespace) :
    Matrix.toEuclideanLin E₁.1.1 ψ = Matrix.toEuclideanLin E₂.1.1 ψ := by
  subst hE; rw [Subgroup.coe_mul, Matrix.UnitaryGroup.mul_val, toEuclideanLin_mul_matrix,
    LinearMap.comp_apply, hψ A hA]

/-- Errors `E₁ = A * E₂` with `A ∈ C.S_unitary` act identically on `C.codespace` when commuting. -/
theorem toEuclideanLin_eq_of_eq_mem_S_unitary_mul_of_commute {E₁ E₂ A : ↥(pauliQubitGroup n)}
    (hA : A ∈ C.S_unitary) (hE : E₁ = A * E₂) (hcomm : A * E₂ = E₂ * A) {ψ : QubitSpace n}
    (hψ : ψ ∈ C.codespace) : Matrix.toEuclideanLin E₁.1.1 ψ = Matrix.toEuclideanLin E₂.1.1 ψ :=
  C.toEuclideanLin_eq_of_eq_mul_mem_S_unitary hA (hE.trans hcomm) hψ

/-- Errors differing by a left stabilizer factor act on `C.codespace` identically up to `± 1`. -/
theorem toEuclideanLin_eq_or_neg_of_eq_mem_S_unitary_mul {E₁ E₂ A : ↥(pauliQubitGroup n)}
    (hA : A ∈ C.S_unitary) (hE : E₁ = A * E₂) {ψ : QubitSpace n} (hψ : ψ ∈ C.codespace) :
    Matrix.toEuclideanLin E₁.1.1 ψ = Matrix.toEuclideanLin E₂.1.1 ψ ∨
      Matrix.toEuclideanLin E₁.1.1 ψ = -Matrix.toEuclideanLin E₂.1.1 ψ := by
  rcases commute_or_anticommute A E₂ with hcomm | hanti
  · exact Or.inl (C.toEuclideanLin_eq_of_eq_mem_S_unitary_mul_of_commute hA hE hcomm hψ)
  · right; subst hE; rw [Subgroup.coe_mul, Matrix.UnitaryGroup.mul_val, hanti, map_neg,
      LinearMap.neg_apply, toEuclideanLin_mul_matrix, LinearMap.comp_apply, hψ A hA]

private lemma trace_pauliNMat (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix.trace (pauliNMat k x z) =
      if x = (fun _ ↦ false) ∧ z = (fun _ ↦ false) then pauliPhase k * (2 : ℂ) ^ n else 0 := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, pauliNMat_def, ← Finset.mul_sum, ← Fintype.prod_sum fun i b ↦
    pauliBitMat (x i) (z i) (finTwoEquiv.symm b) (finTwoEquiv.symm b),
    show ∀ i : Fin n,
      (∑ b : Bool, pauliBitMat (x i) (z i) (finTwoEquiv.symm b) (finTwoEquiv.symm b)) =
        if x i = false ∧ z i = false then (2 : ℂ) else 0 from fun i ↦ by
      cases x i <;> cases z i <;> simp [finTwoEquiv, one_add_one_eq_two]]
  by_cases h0 : x = (fun _ ↦ false) ∧ z = (fun _ ↦ false)
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, ¬ (x i = false ∧ z i = false) := by
      by_contra hall; push Not at hall
      exact h0 ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [hi]), mul_zero]

/-- Orthogonal projector `P_S = |S|⁻¹ ∑_{g ∈ S} g` onto the stabilizer codespace `C.codespace`. -/
noncomputable def stabilizerProjector : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((Nat.card ↥C.S_unitary : ℂ)⁻¹) • ∑ᶠ g : ↥C.S_unitary, g.1.1.1
private lemma finite_S_unitary : Finite ↥C.S_unitary :=
  let _ : Finite ↥(pauliQubitGroup n) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_pauliQubitGroup]; positivity)
  Subtype.finite
private lemma stabilizerProjector_eq_sum [Fintype ↥C.S_unitary] :
    C.stabilizerProjector = (Nat.card ↥C.S_unitary : ℂ)⁻¹ • ∑ g : ↥C.S_unitary, g.1.1.1 := by
  rw [stabilizerProjector, finsum_eq_sum_of_fintype]
private lemma mul_sum_S_unitary [Fintype ↥C.S_unitary] (h : ↥C.S_unitary) :
    h.1.1.1 * ∑ g : ↥C.S_unitary, g.1.1.1 = ∑ g : ↥C.S_unitary, g.1.1.1 := by
  rw [Finset.mul_sum]; exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ ↦ rfl
private lemma card_S_unitary_ne_zero : (Nat.card ↥C.S_unitary : ℂ) ≠ 0 := by
  rw [C.natCard_S_unitary]; exact Nat.cast_ne_zero.mpr (by positivity)

theorem stabilizerProjector_mul_self :
    C.stabilizerProjector * C.stabilizerProjector = C.stabilizerProjector := by
  have := C.finite_S_unitary; let _ : Fintype ↥C.S_unitary := Fintype.ofFinite _
  have hsum_sq : (∑ g : ↥C.S_unitary, g.1.1.1) * (∑ g : ↥C.S_unitary, g.1.1.1) =
      (Nat.card ↥C.S_unitary : ℂ) • ∑ g : ↥C.S_unitary, g.1.1.1 := by
    rw [Finset.sum_mul]; simp_rw [C.mul_sum_S_unitary, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [C.stabilizerProjector_eq_sum, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hsum_sq,
    smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ C.card_S_unitary_ne_zero, mul_one]

theorem range_toEuclideanLin_stabilizerProjector :
    LinearMap.range (Matrix.toEuclideanLin C.stabilizerProjector) = C.codespace := by
  have := C.finite_S_unitary; let _ : Fintype ↥C.S_unitary := Fintype.ofFinite _
  apply le_antisymm
  · rintro _ ⟨φ, rfl⟩ g hg
    have hmul : g.1.1 * C.stabilizerProjector = C.stabilizerProjector := by
      rw [C.stabilizerProjector_eq_sum, Algebra.mul_smul_comm, C.mul_sum_S_unitary ⟨g, hg⟩]
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_matrix, hmul]
  · intro ψ hψ; refine ⟨ψ, ?_⟩
    rw [C.stabilizerProjector_eq_sum, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      show ∑ g : ↥C.S_unitary, Matrix.toEuclideanLin g.1.1.1 ψ = (Nat.card ↥C.S_unitary : ℂ) • ψ
        from by simp_rw [fun g : ↥C.S_unitary ↦ hψ g.1 g.2, Finset.sum_const, Finset.card_univ,
          ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ],
      smul_smul, inv_mul_cancel₀ C.card_S_unitary_ne_zero, one_smul]

theorem trace_stabilizerProjector : C.stabilizerProjector.trace = (2 ^ k : ℂ) := by
  classical
  have := C.finite_S_unitary; let _ : Fintype ↥C.S_unitary := Fintype.ofFinite _
  rw [C.stabilizerProjector_eq_sum, Matrix.trace_smul, Matrix.trace_sum]
  have htr : ∀ g : ↥C.S_unitary, g.1.1.1.trace = if g = 1 then (2 : ℂ) ^ n else 0 := fun g ↦ by
    obtain ⟨⟨c, x, z⟩, hgx⟩ := (equivPauliQubitGroup n).surjective g.1
    rw [← hgx, equivPauliQubitGroup_apply, coe_pauliNUnitary, trace_pauliNMat]
    by_cases hxz : x = (fun _ ↦ false) ∧ z = (fun _ ↦ false)
    · rcases hxz with ⟨rfl, rfl⟩
      have hc0 := C.scalar_mem_S_unitary_eq_one (hgx.symm ▸ g.2); subst hc0
      simp [show g = 1 from Subtype.ext (hgx.symm.trans (equivPauliQubitGroup_one n).symm)]
    · have hg1 : g ≠ 1 := fun h ↦ by
        have h1 := hgx.trans (congrArg Subtype.val h)
        rw [OneMemClass.coe_one, equivPauliQubitGroup_one] at h1
        exact hxz (Prod.mk.inj (Prod.mk.inj ((equivPauliQubitGroup n).injective h1)).2)
      simp [hxz, hg1]
  have hsum : (∑ g : ↥C.S_unitary, g.1.1.1.trace) = (2 : ℂ) ^ n := by
    rw [Finset.sum_congr rfl fun g _ ↦ htr g, Finset.sum_eq_single (1 : ↥C.S_unitary)
      (fun g _ hg ↦ by simp [hg]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  rw [hsum, smul_eq_mul, C.natCard_S_unitary, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℂ) ^ n = (2 : ℂ) ^ (n - k) * (2 : ℂ) ^ k by
      rw [← pow_add, Nat.sub_add_cancel C.hk],
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]

/-- The Hilbert codespace $\mathcal{Q}$ of an $[[n, k]]$ stabilizer code has dimension $2^k$. -/
theorem finrank_codespace : Module.finrank ℂ C.codespace = 2 ^ k := by
  have hproj : LinearMap.IsProj C.codespace (Matrix.toEuclideanLin C.stabilizerProjector) :=
    C.range_toEuclideanLin_stabilizerProjector ▸
      (LinearMap.isProj_range_iff_isIdempotentElem _).mpr (by
        rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toEuclideanLin_mul_matrix,
          C.stabilizerProjector_mul_self])
  have htr := hproj.trace
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq,
    C.trace_stabilizerProjector] at htr
  exact Nat.cast_injective (R := ℂ) (by simpa using htr.symm)
theorem nontrivial_codespace : Nontrivial C.codespace :=
  Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [C.finrank_codespace]; positivity)

end StabilizerCode

/-! ### 4. Memoryless Depolarizing Channel and Coset Sum-Product Identity -/

/-- Product error probability $\Pr(e) = \prod_{i} p(e_i)$ of an $n$-qubit effective Pauli
error under a memoryless channel with single-qubit law `p : Pauli1 → ℝ`. -/
def channelProb {n : ℕ} (p : Pauli1 → ℝ) (e : Fin n → Pauli1) : ℝ := ∏ i : Fin n, p (e i)
@[simp] theorem channelProb_def {n : ℕ} (p : Pauli1 → ℝ) (e : Fin n → Pauli1) :
    channelProb p e = ∏ i : Fin n, p (e i) := rfl

/-- Single-qubit depolarizing error distribution: $I \mapsto 1 - p$, $X, Z, Y \mapsto p / 3$. -/
noncomputable def depolarizingProb (p : ℝ) : Pauli1 → ℝ
  | .I => 1 - p | .X => p / 3 | .Z => p / 3 | .Y => p / 3
@[simp] theorem depolarizingProb_I (p : ℝ) : depolarizingProb p .I = 1 - p := rfl
@[simp] theorem depolarizingProb_X (p : ℝ) : depolarizingProb p .X = p / 3 := rfl
@[simp] theorem depolarizingProb_Z (p : ℝ) : depolarizingProb p .Z = p / 3 := rfl
@[simp] theorem depolarizingProb_Y (p : ℝ) : depolarizingProb p .Y = p / 3 := rfl
@[simp] theorem sum_depolarizingProb (p : ℝ) : ∑ a : Pauli1, depolarizingProb p a = 1 := by
  rw [show (Finset.univ : Finset Pauli1) = {.I, .X, .Z, .Y} from rfl, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [depolarizingProb_I, depolarizingProb_X, depolarizingProb_Z, depolarizingProb_Y]; ring
theorem depolarizingProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : Pauli1) :
    0 ≤ depolarizingProb p a := by cases a <;> simp <;> linarith
theorem sum_channelProb_eq_one {n : ℕ} {p : Pauli1 → ℝ} (hp : ∑ a : Pauli1, p a = 1) :
    ∑ e : Fin n → Pauli1, channelProb p e = 1 := by
  simp_rw [channelProb_def, ← Fintype.prod_sum fun _ a ↦ p a, hp, Finset.prod_const_one]

/-- Multiplicative left coset `a * H = {a * h | h ∈ H}` in `Fin n → Pauli1`. -/
def cosetMul {n : ℕ} (a : Fin n → Pauli1) (H : Set (Fin n → Pauli1)) : Set (Fin n → Pauli1) :=
  {w | ∃ h ∈ H, w = a * h}
@[simp] theorem mem_cosetMul_iff {n : ℕ} {a w : Fin n → Pauli1} {H : Set (Fin n → Pauli1)} :
    w ∈ cosetMul a H ↔ ∃ h ∈ H, w = a * h := Iff.rfl
@[simp] theorem cosetMul_cosetMul {n : ℕ} (a b : Fin n → Pauli1) (H : Set (Fin n → Pauli1)) :
    cosetMul a (cosetMul b H) = cosetMul (a * b) H := by ext w; simp [cosetMul, mul_assoc]

/-- **DML coset sum-product identity**: the total channel probability of the shifted coset
`ρ * ℓ * S` equals the shifted-weight sum-product over the unshifted normalizer coset `ℓ * S`. -/
theorem sum_cosetMul_channelProb {n k : ℕ} (C : StabilizerCode n k) (p : Pauli1 → ℝ)
    (ρ l : Fin n → Pauli1)
    [DecidablePred (· ∈ cosetMul ρ (cosetMul l (C.S_group : Set (Fin n → Pauli1))))]
    [DecidablePred (· ∈ cosetMul l (C.S_group : Set (Fin n → Pauli1)))] :
    (∑ w ∈ Finset.univ.filter (· ∈ cosetMul ρ (cosetMul l (C.S_group : Set (Fin n → Pauli1)))),
        ∏ i : Fin n, p (w i)) =
      ∑ w ∈ Finset.univ.filter (· ∈ cosetMul l (C.S_group : Set (Fin n → Pauli1))),
        ∏ i : Fin n, p (ρ i * w i) := by
  refine (Finset.sum_bij (fun w _ ↦ ρ * w) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro w hw; rw [Finset.mem_filter] at hw ⊢; exact ⟨Finset.mem_univ _, ⟨w, hw.2, rfl⟩⟩
  · intro w₁ _ w₂ _ h; simpa [← mul_assoc] using congrArg (ρ * ·) h
  · intro w hw; rw [Finset.mem_filter] at hw; obtain ⟨u, hu, rfl⟩ := hw.2
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩

/-! ### 5. Canonical Concrete Witness: The `[[4, 2, 2]]` Stabilizer Code -/

/-- First stabilizer generator `X ⊗ X ⊗ X ⊗ X` of the `[[4, 2, 2]]` code. -/
noncomputable def fourQubitGenX : ↥(pauliQubitGroup 4) :=
  equivPauliQubitGroup 4 (0, fun _ ↦ true, fun _ ↦ false)
/-- Second stabilizer generator `Z ⊗ Z ⊗ Z ⊗ Z` of the `[[4, 2, 2]]` code. -/
noncomputable def fourQubitGenZ : ↥(pauliQubitGroup 4) :=
  equivPauliQubitGroup 4 (0, fun _ ↦ false, fun _ ↦ true)
theorem fourQubitGenX_eq_prod_sites :
    (fourQubitGenX : Matrix.unitaryGroup (Fin 4 → Bool) ℂ) =
      pauliSiteX 0 * pauliSiteX 1 * pauliSiteX 2 * pauliSiteX 3 := by
  change pauliNUnitary 0 (fun _ ↦ true) (fun _ ↦ false) = _
  simp only [pauliSiteX_def, pauliNUnitary_mul]; congr 1; decide
theorem fourQubitGenZ_eq_prod_sites :
    (fourQubitGenZ : Matrix.unitaryGroup (Fin 4 → Bool) ℂ) =
      pauliSiteZ 0 * pauliSiteZ 1 * pauliSiteZ 2 * pauliSiteZ 3 := by
  change pauliNUnitary 0 (fun _ ↦ false) (fun _ ↦ true) = _
  simp only [pauliSiteZ_def, pauliNUnitary_mul]; congr 1; decide

private lemma fourQubit_closure_inv {g : ↥(pauliQubitGroup 4)}
    (hg : g ∈ Subgroup.closure {fourQubitGenX, fourQubitGenZ}) :
    ∃ bx bz : Bool, g = equivPauliQubitGroup 4 (0, fun _ ↦ bx, fun _ ↦ bz) := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => rcases hx with rfl | rfl; exacts [⟨true, false, rfl⟩, ⟨false, true, rfl⟩]
  | one => exact ⟨false, false, equivPauliQubitGroup_one 4⟩
  | mul _ _ _ _ hu hv =>
    obtain ⟨bx₁, bz₁, rfl⟩ := hu; obtain ⟨bx₂, bz₂, rfl⟩ := hv
    exact ⟨xor bx₁ bx₂, xor bz₁ bz₂, by rw [equivPauliQubitGroup_mul, zero_add, zero_add,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  | inv _ _ hu =>
    obtain ⟨bx, bz, rfl⟩ := hu
    exact ⟨bx, bz, inv_eq_of_mul_eq_one_left (by
      rw [equivPauliQubitGroup_mul]; simp [pauliMulPhase_self, ← equivPauliQubitGroup_one])⟩

/-- The `[[4, 2, 2]]` quantum stabilizer code generated by `XXXX` and `ZZZZ`. -/
noncomputable def fourQubitCode : StabilizerCode 4 2 where
  hk := by decide
  S_unitary := Subgroup.closure {fourQubitGenX, fourQubitGenZ}
  S_comm a ha b hb := by
    obtain ⟨ax, az, rfl⟩ := fourQubit_closure_inv ha
    obtain ⟨bx, bz, rfl⟩ := fourQubit_closure_inv hb
    rw [commute_iff_pauliInner_eq_zero, effOfPauli_equiv, effOfPauli_equiv, pauliInner,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, show ((4 : ℕ) : ZMod 2) = 0 from rfl,
      zero_mul]
  negOne_not_mem hmem := by
    obtain ⟨bx, bz, heq⟩ := fourQubit_closure_inv hmem
    exact absurd (Prod.mk.inj ((equivPauliQubitGroup 4).injective heq)).1 (by decide)
  gens := ![⟨fourQubitGenX, Subgroup.subset_closure (by simp)⟩,
    ⟨fourQubitGenZ, Subgroup.subset_closure (by simp)⟩]
  closure_gens := by congr 1; ext x; simp [eq_comm]
  gens_linearIndependent := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    rw [show (Finset.univ : Finset (Fin (4 - 2))) = {0, 1} from by decide,
      Finset.sum_pair (by decide)] at hc
    have h0 := congrArg (fun v ↦ v.1 0) hc; have h1 := congrArg (fun v ↦ v.2 0) hc
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply] at h0 h1
    rw [show effOfPauli fourQubitGenX = fun _ ↦ Pauli1.X from effOfPauli_equiv _ _ _,
      show effOfPauli fourQubitGenZ = fun _ ↦ Pauli1.Z from effOfPauli_equiv _ _ _] at h0 h1
    simp only [phaseVecEquiv_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, pauli1PhaseEquiv_X, pauli1PhaseEquiv_Z, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add] at h0 h1
    fin_cases i <;> [exact h0; exact h1]

/-- The `[[4, 2, 2]]` stabilizer code has complex codespace dimension $4 = 2^2$. -/
theorem finrank_codespace_fourQubitCode : Module.finrank ℂ fourQubitCode.codespace = 4 := by
  simpa using fourQubitCode.finrank_codespace

end Papers.arxiv_2410_07897
