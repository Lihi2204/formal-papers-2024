module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinxiu Sun, Qianwen Zhu, "Non-abelian
   extensions of relative Rota-Baxter Lie algebras and Wells type exact sequences",
   arXiv:2404.02752, https://arxiv.org/abs/2404.02752. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02752.NonAbelianExtension
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Inducibility of Pairs of Relative Rota–Baxter Lie Algebra Automorphisms

This module formalizes Section 4 of `arXiv:2404.02752` (`Ws.tex:829-1164`) under standard Lean
axioms only: the subgroup `Aut_B(E)` (`autSub`), the natural restriction/projection homomorphism
`K : Aut_B(E) →* Aut(A) × Aut(B)` (`autInduceHom`), the cohomological characterization of
inducible pairs (`IsInduciblePair`, `IsInducibleCondition`, `isInduciblePair_iff`), the left
action of `Aut(A) × Aut(B)` on non-abelian `2`-cocycles and `H²_nab(A, B)`
(`NonAbelianTwoCocycle.act`, `NonAbelianSecondCohomology.act`), Theorem `Eth1`
(`isInduciblePair_iff_equiv_act`), and the abelian specialization (`IsAbelianInducibleCondition`,
`compatibleAutPairs`, `twoCocycleAct`, and `isInduciblePair_compatible_iff`).

## Source correspondence

In `Ws.tex`:
* `Ws.tex:843-846`: `autSub`, `mem_autSub_iff`, `mem_autSub_iff_of_finiteDimensional`.
* `Prop Idc`, `Eq (Ik)`, `Ws.tex:847-891`: `autInduceHom`,
  `mem_range_autInduceHom_iff_intertwining`, `IsInduciblePair`.
* `Thm EC`, `Eqs (Iam1)-(Iam6)`: `IsInducibleCondition`, `isInduciblePair_iff`.
* `Eqs (Inc1)-(Inc3)`, Proposition 4.3 (`Ws.tex:1030`): `NonAbelianTwoCocycle.act`,
  `NonAbelianSecondCohomology.act`.
* `Thm Eth1`: `isInduciblePair_iff_equiv_act`, `isInduciblePair_iff_act_extensionClass`.
* Corollary 4.5 (`Ws.tex:1100`), `Eqs (AEE1)-(AEE6)`, `C_{(μ, ρ_B, ρ_M)}`, `Thm Wm6`:
  `IsAbelianInducibleCondition`, `isInduciblePair_abelian_iff`, `compatibleAutPairs`,
  `twoCocycleAct`, `isInduciblePair_compatible_iff`.

## Formalization Notes

* `Ws.tex:843-846` (`Aut_B(E)`): the paper defines `Aut_B(E)` by forward invariance
  `γ₁(B) ⊆ B` and `γ₂(M) ⊆ M` alone. Over infinite-dimensional vector spaces or general rings,
  the restriction of an automorphism to an invariant ideal/submodule need not be surjective, so
  `γ|_B` fails to land in `Aut(B)` and `Aut_B(E)` fails to be closed under inverses. We define
  `autSub E` by both forward and surjective preservation of `B` and `M`, and prove in
  `mem_autSub_iff_of_finiteDimensional` that forward invariance suffices when `B` and `M` are
  finite-dimensional over a field.
* `Ws.tex:1025-1026` (`Inc3`): the paper omits `β₁⁻¹` and `β₂⁻¹` in the action formulas for
  `ρ_{B,(α,β)}` and `ρ_{M,(α,β)}` (and writes `ρ` instead of `ρ_B`, `ρ_M`, and `a` for `m`).
  `NonAbelianTwoCocycle.act` inserts `β.toLieEquiv.symm` and `β.toLinearEquiv.symm` so that
  `(c.act α β)` satisfies the cocycle axioms and defines a genuine left group action.
-/

public section

namespace Papers.arxiv_2404_02752

open LieAlgebra.RelRotaBaxter LieAlgebra.RelRotaBaxter.Cohomology

section AutSub

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}

/-- The subgroup `Aut_B(E)` of automorphisms of a non-abelian extension `E` preserving the
subalgebra `B` and submodule `M` both forward and surjectively. -/
def autSub (E : NonAbelianExtension T S) : Subgroup (Equiv E.op E.op) where
  carrier :=
    { γ | (∀ a : B, ∃ b : B, γ.toLieEquiv (E.inclA a) = E.inclA b) ∧
          (∀ b : B, ∃ a : B, γ.toLieEquiv (E.inclA a) = E.inclA b) ∧
          (∀ m : M, ∃ n : M, γ.toLinearEquiv (E.inclV m) = E.inclV n) ∧
          (∀ n : M, ∃ m : M, γ.toLinearEquiv (E.inclV m) = E.inclV n) }
  one_mem' :=
    ⟨fun a ↦ ⟨a, by simp⟩, fun b ↦ ⟨b, by simp⟩, fun m ↦ ⟨m, by simp⟩, fun n ↦ ⟨n, by simp⟩⟩
  mul_mem' {γ₁ γ₂} h₁ h₂ :=
    ⟨fun a ↦ let ⟨b, hb⟩ := h₂.1 a; let ⟨c, hc⟩ := h₁.1 b; ⟨c, by simp [hb, hc]⟩,
     fun c ↦ let ⟨b, hb⟩ := h₁.2.1 c; let ⟨a, ha⟩ := h₂.2.1 b; ⟨a, by simp [ha, hb]⟩,
     fun m ↦ let ⟨n, hn⟩ := h₂.2.2.1 m; let ⟨p, hp⟩ := h₁.2.2.1 n; ⟨p, by simp [hn, hp]⟩,
     fun p ↦ let ⟨n, hn⟩ := h₁.2.2.2 p; let ⟨m, hm⟩ := h₂.2.2.2 n; ⟨m, by simp [hm, hn]⟩⟩
  inv_mem' {γ} h :=
    ⟨fun b ↦ let ⟨a, ha⟩ := h.2.1 b; ⟨a, by simp [← ha]⟩,
     fun a ↦ let ⟨b, hb⟩ := h.1 a; ⟨b, by simp [← hb]⟩,
     fun n ↦ let ⟨m, hm⟩ := h.2.2.2 n; ⟨m, by simp [← hm]⟩,
     fun m ↦ let ⟨n, hn⟩ := h.2.2.1 m; ⟨n, by simp [← hn]⟩⟩

/-- Membership characterization for `autSub E`. -/
theorem mem_autSub_iff (E : NonAbelianExtension T S) (γ : Equiv E.op E.op) :
    γ ∈ autSub E ↔
      (∀ a : B, ∃ b : B, γ.toLieEquiv (E.inclA a) = E.inclA b) ∧
      (∀ b : B, ∃ a : B, γ.toLieEquiv (E.inclA a) = E.inclA b) ∧
      (∀ m : M, ∃ n : M, γ.toLinearEquiv (E.inclV m) = E.inclV n) ∧
      (∀ n : M, ∃ m : M, γ.toLinearEquiv (E.inclV m) = E.inclV n) :=
  Iff.rfl

end AutSub

/-- Over a field with finite-dimensional `B` and `M`, forward invariance of `B` and `M`
under `γ : Equiv E.op E.op` suffices for membership in `autSub E`. -/
theorem mem_autSub_iff_of_finiteDimensional {k A V B M : Type*} [Field k]
    [LieRing A] [LieAlgebra k A] [AddCommGroup V] [Module k V] [LieRingModule A V]
    [LieRing B] [LieAlgebra k B] [AddCommGroup M] [Module k M] [LieRingModule B M]
    [FiniteDimensional k B] [FiniteDimensional k M]
    {T : V →ₗ[k] A} {S : M →ₗ[k] B}
    (E : NonAbelianExtension T S) (γ : Equiv E.op E.op) :
    γ ∈ autSub E ↔
      (∀ a : B, ∃ b : B, γ.toLieEquiv (E.inclA a) = E.inclA b) ∧
      (∀ m : M, ∃ n : M, γ.toLinearEquiv (E.inclV m) = E.inclV n) := by
  rw [mem_autSub_iff]
  refine ⟨fun ⟨h1, _, h3, _⟩ ↦ ⟨h1, h3⟩, fun ⟨hA, hV⟩ ↦ ⟨hA, ?_, hV, ?_⟩⟩
  · have hkerA : ∀ a : B, γ.toLieEquiv (E.inclA a) ∈ E.projA.ker := fun a ↦ by
      obtain ⟨b, hb⟩ := hA a; rw [hb]; exact E.inclA_mem_ker_projA b
    let fA : B →ₗ[k] B :=
      { toFun := fun a ↦ E.toKerA.symm ⟨γ.toLieEquiv (E.inclA a), hkerA a⟩
        map_add' := fun _ _ ↦ E.inclA_injective <| by simp
        map_smul' := fun _ _ ↦ E.inclA_injective <| by simp }
    have hfA_inj : Function.Injective fA := fun _ _ h ↦
      E.inclA_injective (γ.toLieEquiv.injective (by simpa [fA] using congrArg E.inclA h))
    intro b; obtain ⟨a, ha⟩ := LinearMap.surjective_of_injective hfA_inj b
    exact ⟨a, by simpa [fA] using congrArg E.inclA ha⟩
  · have hkerV : ∀ m : M, γ.toLinearEquiv (E.inclV m) ∈ LinearMap.ker E.projV := fun m ↦ by
      obtain ⟨n, hn⟩ := hV m; rw [hn]; exact E.inclV_mem_ker_projV n
    let fV : M →ₗ[k] M :=
      { toFun := fun m ↦ E.toKerV.symm ⟨γ.toLinearEquiv (E.inclV m), hkerV m⟩
        map_add' := fun _ _ ↦ E.inclV_injective <| by simp
        map_smul' := fun _ _ ↦ E.inclV_injective <| by simp }
    have hfV_inj : Function.Injective fV := fun _ _ h ↦
      E.inclV_injective (γ.toLinearEquiv.injective (by simpa [fV] using congrArg E.inclV h))
    intro n; obtain ⟨m, hm⟩ := LinearMap.surjective_of_injective hfV_inj n
    exact ⟨m, by simpa [fV] using congrArg E.inclV hm⟩

section AutSubAndHom

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}

private lemma autSub_mem_kerA_of (E : NonAbelianExtension T S) {γ : Equiv E.op E.op}
    (hγ : γ ∈ autSub E) (a : B) : γ.toLieEquiv (E.inclA a) ∈ E.projA.ker := by
  obtain ⟨b, hb⟩ := hγ.1 a; rw [hb]; exact E.inclA_mem_ker_projA b

private lemma autSub_mem_kerV_of (E : NonAbelianExtension T S) {γ : Equiv E.op E.op}
    (hγ : γ ∈ autSub E) (m : M) : γ.toLinearEquiv (E.inclV m) ∈ LinearMap.ker E.projV := by
  obtain ⟨n, hn⟩ := hγ.2.2.1 m; rw [hn]; exact E.inclV_mem_ker_projV n

private lemma autSub_projA_eq_of_projA_eq (E : NonAbelianExtension T S) {γ : Equiv E.op E.op}
    (hγ : γ ∈ autSub E) {y₁ y₂ : E.EAlg} (hy : E.projA y₁ = E.projA y₂) :
    E.projA (γ.toLieEquiv y₁) = E.projA (γ.toLieEquiv y₂) := by
  have hker : y₁ - y₂ ∈ E.projA.ker := LieHom.mem_ker.mpr (by rw [map_sub, hy, sub_self])
  obtain ⟨a, ha⟩ := E.mem_ker_projA_iff.mp hker
  obtain ⟨b, hb⟩ := hγ.1 a
  have hsub : γ.toLieEquiv y₁ - γ.toLieEquiv y₂ = E.inclA b := by rw [← map_sub, ← ha, hb]
  exact sub_eq_zero.mp (by rw [← map_sub, hsub, E.projA_inclA])

private lemma autSub_projV_eq_of_projV_eq (E : NonAbelianExtension T S) {γ : Equiv E.op E.op}
    (hγ : γ ∈ autSub E) {w₁ w₂ : E.EMod} (hw : E.projV w₁ = E.projV w₂) :
    E.projV (γ.toLinearEquiv w₁) = E.projV (γ.toLinearEquiv w₂) := by
  have hker : w₁ - w₂ ∈ LinearMap.ker E.projV :=
    LinearMap.mem_ker.mpr (by rw [map_sub, hw, sub_self])
  obtain ⟨m, hm⟩ := E.mem_ker_projV_iff.mp hker
  obtain ⟨n, hn⟩ := hγ.2.2.1 m
  have hsub : γ.toLinearEquiv w₁ - γ.toLinearEquiv w₂ = E.inclV n := by rw [← map_sub, ← hm, hn]
  exact sub_eq_zero.mp (by rw [← map_sub, hsub, E.projV_inclV])

private noncomputable def autBar (E : NonAbelianExtension T S) (γ : autSub E) : Equiv T T :=
  let hγInv : γ.1⁻¹ ∈ autSub E := (autSub E).inv_mem γ.2
  let fwdA : A → A := fun x ↦ E.projA (γ.1.toLieEquiv (Classical.choose (E.projA_surjective x)))
  let invA : A → A :=
    fun x ↦ E.projA (γ.1⁻¹.toLieEquiv (Classical.choose (E.projA_surjective x)))
  have hfwdA : ∀ y : E.EAlg, fwdA (E.projA y) = E.projA (γ.1.toLieEquiv y) := fun y ↦
    autSub_projA_eq_of_projA_eq E γ.2 (Classical.choose_spec (E.projA_surjective (E.projA y)))
  have hinvA : ∀ y : E.EAlg, invA (E.projA y) = E.projA (γ.1⁻¹.toLieEquiv y) := fun y ↦
    autSub_projA_eq_of_projA_eq E hγInv (Classical.choose_spec (E.projA_surjective (E.projA y)))
  let fwdV : V → V :=
    fun v ↦ E.projV (γ.1.toLinearEquiv (Classical.choose (E.projV_surjective v)))
  let invV : V → V :=
    fun v ↦ E.projV (γ.1⁻¹.toLinearEquiv (Classical.choose (E.projV_surjective v)))
  have hfwdV : ∀ w : E.EMod, fwdV (E.projV w) = E.projV (γ.1.toLinearEquiv w) := fun w ↦
    autSub_projV_eq_of_projV_eq E γ.2 (Classical.choose_spec (E.projV_surjective (E.projV w)))
  have hinvV : ∀ w : E.EMod, invV (E.projV w) = E.projV (γ.1⁻¹.toLinearEquiv w) := fun w ↦
    autSub_projV_eq_of_projV_eq E hγInv (Classical.choose_spec (E.projV_surjective (E.projV w)))
  { toLieEquiv :=
      { toFun := fwdA, invFun := invA
        left_inv := fun x ↦ by rcases E.projA_surjective x with ⟨y, rfl⟩; simp [hfwdA, hinvA]
        right_inv := fun x ↦ by rcases E.projA_surjective x with ⟨y, rfl⟩; simp [hinvA, hfwdA]
        map_add' := fun x₁ x₂ ↦ by
          rcases E.projA_surjective x₁ with ⟨y₁, rfl⟩
          rcases E.projA_surjective x₂ with ⟨y₂, rfl⟩
          rw [← map_add E.projA, hfwdA, hfwdA, hfwdA, map_add, map_add]
        map_smul' := fun r x ↦ by
          rcases E.projA_surjective x with ⟨y, rfl⟩
          rw [← map_smul E.projA, hfwdA, hfwdA, map_smul, map_smul, RingHom.id_apply]
        map_lie' := fun {x₁ x₂} ↦ by
          rcases E.projA_surjective x₁ with ⟨y₁, rfl⟩
          rcases E.projA_surjective x₂ with ⟨y₂, rfl⟩
          rw [← LieHom.map_lie E.projA, hfwdA, hfwdA, hfwdA, LieEquiv.map_lie, LieHom.map_lie] }
    toLinearEquiv :=
      { toFun := fwdV, invFun := invV
        left_inv := fun v ↦ by rcases E.projV_surjective v with ⟨w, rfl⟩; simp [hfwdV, hinvV]
        right_inv := fun v ↦ by rcases E.projV_surjective v with ⟨w, rfl⟩; simp [hinvV, hfwdV]
        map_add' := fun v₁ v₂ ↦ by
          rcases E.projV_surjective v₁ with ⟨w₁, rfl⟩
          rcases E.projV_surjective v₂ with ⟨w₂, rfl⟩
          rw [← map_add E.projV, hfwdV, hfwdV, hfwdV, map_add, map_add]
        map_smul' := fun r v ↦ by
          rcases E.projV_surjective v with ⟨w, rfl⟩
          rw [← map_smul E.projV, hfwdV, hfwdV, map_smul, map_smul, RingHom.id_apply] }
    map_op' := fun v ↦ by
      rcases E.projV_surjective v with ⟨w, rfl⟩
      change T (fwdV (E.projV w)) = fwdA (T (E.projV w))
      rw [hfwdV, ← E.projA_op, γ.1.map_op, ← hfwdA, E.projA_op]
    map_lie_mod' := fun x v ↦ by
      rcases E.projA_surjective x with ⟨y, rfl⟩; rcases E.projV_surjective v with ⟨w, rfl⟩
      change fwdV ⁅E.projA y, E.projV w⁆ = ⁅fwdA (E.projA y), fwdV (E.projV w)⁆
      rw [← E.projV_bracket, hfwdV, hfwdA, hfwdV, γ.1.map_lie_mod, E.projV_bracket] }

private noncomputable def autRestr (E : NonAbelianExtension T S) (γ : autSub E) : Equiv S S :=
  let hγInv : γ.1⁻¹ ∈ autSub E := (autSub E).inv_mem γ.2
  { toLieEquiv :=
      { toFun := fun a ↦ E.toKerA.symm ⟨γ.1.toLieEquiv (E.inclA a), autSub_mem_kerA_of E γ.2 a⟩
        invFun := fun b ↦
          E.toKerA.symm ⟨γ.1⁻¹.toLieEquiv (E.inclA b), autSub_mem_kerA_of E hγInv b⟩
        left_inv := fun _ ↦ E.inclA_injective <| by simp
        right_inv := fun _ ↦ E.inclA_injective <| by simp
        map_add' := fun _ _ ↦ E.inclA_injective <| by simp
        map_smul' := fun _ _ ↦ E.inclA_injective <| by simp
        map_lie' := fun {a₁ a₂} ↦ E.inclA_injective <| by
          rw [E.inclA_toKerA_symm]; dsimp only
          rw [LieHom.map_lie, LieHom.map_lie, LieEquiv.map_lie,
            E.inclA_toKerA_symm, E.inclA_toKerA_symm] }
    toLinearEquiv :=
      { toFun := fun m ↦
          E.toKerV.symm ⟨γ.1.toLinearEquiv (E.inclV m), autSub_mem_kerV_of E γ.2 m⟩
        invFun := fun n ↦
          E.toKerV.symm ⟨γ.1⁻¹.toLinearEquiv (E.inclV n), autSub_mem_kerV_of E hγInv n⟩
        left_inv := fun _ ↦ E.inclV_injective <| by simp
        right_inv := fun _ ↦ E.inclV_injective <| by simp
        map_add' := fun _ _ ↦ E.inclV_injective <| by simp
        map_smul' := fun _ _ ↦ E.inclV_injective <| by simp }
    map_op' := fun m ↦ E.inclA_injective <| by
      change E.inclA (S (E.toKerV.symm _)) = E.inclA (E.toKerA.symm _)
      rw [← E.op_inclV, E.inclV_toKerV_symm, E.inclA_toKerA_symm, γ.1.map_op, E.op_inclV]
    map_lie_mod' := fun a m ↦ E.inclV_injective <| by
      change E.inclV (E.toKerV.symm _) = E.inclV ⁅E.toKerA.symm _, E.toKerV.symm _⁆
      rw [E.inclV_toKerV_symm, E.inclV_bracket_inclA_inclV (a := E.toKerA.symm _),
        E.inclA_toKerA_symm, E.inclV_toKerV_symm, ← γ.1.map_lie_mod,
        ← E.inclV_bracket_inclA_inclV] }

private lemma autBar_toLieEquiv_projA (E : NonAbelianExtension T S) (γ : autSub E)
    (y : E.EAlg) : (autBar E γ).toLieEquiv (E.projA y) = E.projA (γ.1.toLieEquiv y) :=
  autSub_projA_eq_of_projA_eq E γ.2 (Classical.choose_spec (E.projA_surjective (E.projA y)))

private lemma autBar_toLinearEquiv_projV (E : NonAbelianExtension T S) (γ : autSub E)
    (w : E.EMod) : (autBar E γ).toLinearEquiv (E.projV w) = E.projV (γ.1.toLinearEquiv w) :=
  autSub_projV_eq_of_projV_eq E γ.2 (Classical.choose_spec (E.projV_surjective (E.projV w)))

private lemma inclA_autRestr_toLieEquiv (E : NonAbelianExtension T S) (γ : autSub E) (a : B) :
    E.inclA ((autRestr E γ).toLieEquiv a) = γ.1.toLieEquiv (E.inclA a) := E.inclA_toKerA_symm _

private lemma inclV_autRestr_toLinearEquiv (E : NonAbelianExtension T S) (γ : autSub E) (m : M) :
    E.inclV ((autRestr E γ).toLinearEquiv m) = γ.1.toLinearEquiv (E.inclV m) :=
  E.inclV_toKerV_symm _

/-- Canonical group homomorphism `K : Aut_B(E) →* Aut(A) × Aut(B)` sending `γ` to
`(bar γ, γ|_B)`, defined over any commutative ring via surjectivity of projections. -/
noncomputable def autInduceHom (E : NonAbelianExtension T S) :
    autSub E →* (Equiv T T × Equiv S S) where
  toFun γ := (autBar E γ, autRestr E γ)
  map_one' := Prod.ext (by
    ext x
    · rcases E.projA_surjective x with ⟨y, rfl⟩; rw [autBar_toLieEquiv_projA]; simp
    · rcases E.projV_surjective x with ⟨w, rfl⟩; rw [autBar_toLinearEquiv_projV]; simp) (by
    ext a
    · exact E.inclA_injective (by simp [inclA_autRestr_toLieEquiv])
    · exact E.inclV_injective (by simp [inclV_autRestr_toLinearEquiv]))
  map_mul' γ₁ γ₂ := Prod.ext (by
    ext x
    · rcases E.projA_surjective x with ⟨y, rfl⟩
      simp only [autBar_toLieEquiv_projA, Subgroup.coe_mul, Prod.fst_mul, Equiv.mul_toLieEquiv]
    · rcases E.projV_surjective x with ⟨w, rfl⟩
      simp only [autBar_toLinearEquiv_projV, Subgroup.coe_mul, Prod.fst_mul,
        Equiv.mul_toLinearEquiv]) (by
    ext a
    · exact E.inclA_injective (by simp [inclA_autRestr_toLieEquiv])
    · exact E.inclV_injective (by simp [inclV_autRestr_toLinearEquiv]))

@[simp]
theorem autInduceHom_fst_toLieEquiv_projA (E : NonAbelianExtension T S) (γ : autSub E)
    (x : E.EAlg) :
    (autInduceHom E γ).1.toLieEquiv (E.projA x) = E.projA (γ.1.toLieEquiv x) :=
  autBar_toLieEquiv_projA E γ x

@[simp]
theorem autInduceHom_fst_toLinearEquiv_projV (E : NonAbelianExtension T S) (γ : autSub E)
    (v : E.EMod) :
    (autInduceHom E γ).1.toLinearEquiv (E.projV v) = E.projV (γ.1.toLinearEquiv v) :=
  autBar_toLinearEquiv_projV E γ v

theorem autInduceHom_fst_toLieEquiv_of_section (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (γ : autSub E) (x : A) :
    (autInduceHom E γ).1.toLieEquiv x = E.projA (γ.1.toLieEquiv (sec.secA x)) := by
  simpa using autInduceHom_fst_toLieEquiv_projA E γ (sec.secA x)

theorem autInduceHom_fst_toLinearEquiv_of_section (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (γ : autSub E) (v : V) :
    (autInduceHom E γ).1.toLinearEquiv v = E.projV (γ.1.toLinearEquiv (sec.secV v)) := by
  simpa using autInduceHom_fst_toLinearEquiv_projV E γ (sec.secV v)

theorem autInduceHom_fst_toLieEquiv_section (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (γ : autSub E) (x : A) :
    (autInduceHom E γ).1.toLieEquiv x = E.projA (γ.1.toLieEquiv (sec.secA x)) :=
  autInduceHom_fst_toLieEquiv_of_section E sec γ x

theorem autInduceHom_fst_toLinearEquiv_section (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (γ : autSub E) (v : V) :
    (autInduceHom E γ).1.toLinearEquiv v = E.projV (γ.1.toLinearEquiv (sec.secV v)) :=
  autInduceHom_fst_toLinearEquiv_of_section E sec γ v

@[simp]
theorem autInduceHom_snd_toLieEquiv (E : NonAbelianExtension T S) (γ : autSub E) (a : B) :
    E.inclA ((autInduceHom E γ).2.toLieEquiv a) = γ.1.toLieEquiv (E.inclA a) :=
  E.inclA_toKerA_symm _

@[simp]
theorem autInduceHom_snd_toLinearEquiv (E : NonAbelianExtension T S) (γ : autSub E) (m : M) :
    E.inclV ((autInduceHom E γ).2.toLinearEquiv m) = γ.1.toLinearEquiv (E.inclV m) :=
  E.inclV_toKerV_symm _

@[simp]
theorem autInduceHom_snd_toLieEquiv_symm (E : NonAbelianExtension T S) (γ : autSub E) (a : B) :
    E.inclA ((autInduceHom E γ).2.toLieEquiv.symm a) = γ.1.toLieEquiv.symm (E.inclA a) := by
  apply γ.1.toLieEquiv.injective
  change γ.1.toLieEquiv (E.inclA ((autInduceHom E γ).2.toLieEquiv.symm a)) =
    γ.1.toLieEquiv (γ.1.toLieEquiv.symm (E.inclA a))
  rw [← autInduceHom_snd_toLieEquiv E γ, LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply]

@[simp]
theorem autInduceHom_snd_toLinearEquiv_symm (E : NonAbelianExtension T S) (γ : autSub E) (m : M) :
    E.inclV ((autInduceHom E γ).2.toLinearEquiv.symm m) = γ.1.toLinearEquiv.symm (E.inclV m) := by
  apply γ.1.toLinearEquiv.injective
  rw [← autInduceHom_snd_toLinearEquiv E γ, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- Characterization of the image of `autInduceHom E` via intertwining maps on `E`. -/
theorem mem_range_autInduceHom_iff_intertwining (E : NonAbelianExtension T S)
    (α : Equiv T T) (β : Equiv S S) :
    (α, β) ∈ Set.range (autInduceHom E) ↔
      ∃ γ : Equiv E.op E.op,
        (∀ x : E.EAlg, α.toLieEquiv (E.projA x) = E.projA (γ.toLieEquiv x)) ∧
        (∀ v : E.EMod, α.toLinearEquiv (E.projV v) = E.projV (γ.toLinearEquiv v)) ∧
        (∀ a : B, γ.toLieEquiv (E.inclA a) = E.inclA (β.toLieEquiv a)) ∧
        (∀ m : M, γ.toLinearEquiv (E.inclV m) = E.inclV (β.toLinearEquiv m)) := by
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ.1, fun x ↦ ?_, fun v ↦ ?_, fun a ↦ ?_, fun m ↦ ?_⟩
    · simpa using (congrArg (fun p : Equiv T T × Equiv S S ↦ p.1.toLieEquiv (E.projA x)) hγ).symm
    · simpa using
        (congrArg (fun p : Equiv T T × Equiv S S ↦ p.1.toLinearEquiv (E.projV v)) hγ).symm
    · simpa using congrArg (fun p : Equiv T T × Equiv S S ↦ E.inclA (p.2.toLieEquiv a)) hγ
    · simpa using congrArg (fun p : Equiv T T × Equiv S S ↦ E.inclV (p.2.toLinearEquiv m)) hγ
  · rintro ⟨γ, hA, hV, hiA, hiV⟩
    have hmem : γ ∈ autSub E := (mem_autSub_iff E γ).mpr
      ⟨fun a ↦ ⟨β.toLieEquiv a, hiA a⟩, fun b ↦ ⟨β.toLieEquiv.symm b, by simp [hiA]⟩,
       fun m ↦ ⟨β.toLinearEquiv m, hiV m⟩, fun n ↦ ⟨β.toLinearEquiv.symm n, by simp [hiV]⟩⟩
    refine ⟨⟨γ, hmem⟩, Prod.ext ?_ ?_⟩
    · ext x
      · obtain ⟨y, rfl⟩ := E.projA_surjective x; rw [autInduceHom_fst_toLieEquiv_projA, hA]
      · obtain ⟨w, rfl⟩ := E.projV_surjective x; rw [autInduceHom_fst_toLinearEquiv_projV, hV]
    · ext a
      · exact E.inclA_injective (by rw [autInduceHom_snd_toLieEquiv, hiA])
      · exact E.inclV_injective (by rw [autInduceHom_snd_toLinearEquiv, hiV])

/-- Characterization of the kernel condition `autInduceHom E γ = 1`. -/
theorem autInduceHom_eq_one_iff (E : NonAbelianExtension T S) (γ : autSub E) :
    autInduceHom E γ = 1 ↔
      (∀ x : E.EAlg, E.projA (γ.1.toLieEquiv x) = E.projA x) ∧
      (∀ v : E.EMod, E.projV (γ.1.toLinearEquiv v) = E.projV v) ∧
      (∀ a : B, γ.1.toLieEquiv (E.inclA a) = E.inclA a) ∧
      (∀ m : M, γ.1.toLinearEquiv (E.inclV m) = E.inclV m) := by
  constructor
  · intro h
    have h1 : (autInduceHom E γ).1 = 1 := congrArg Prod.fst h
    have h2 : (autInduceHom E γ).2 = 1 := congrArg Prod.snd h
    refine ⟨fun x ↦ ?_, fun v ↦ ?_, fun a ↦ ?_, fun m ↦ ?_⟩
    · simpa using congrArg (fun e : Equiv T T ↦ e.toLieEquiv (E.projA x)) h1
    · simpa using congrArg (fun e : Equiv T T ↦ e.toLinearEquiv (E.projV v)) h1
    · simpa using congrArg (fun e : Equiv S S ↦ E.inclA (e.toLieEquiv a)) h2
    · simpa using congrArg (fun e : Equiv S S ↦ E.inclV (e.toLinearEquiv m)) h2
  · rintro ⟨hA, hV, hiA, hiV⟩
    refine Prod.ext ?_ ?_
    · ext x
      · obtain ⟨y, rfl⟩ := E.projA_surjective x; simp [hA]
      · obtain ⟨w, rfl⟩ := E.projV_surjective x; simp [hV]
    · ext a
      · exact E.inclA_injective (by simp [hiA])
      · exact E.inclV_injective (by simp [hiV])

/-- A pair `(α, β) ∈ Aut(A) × Aut(B)` is inducible (extensible) with respect to `E` if it lies in
the image of `autInduceHom E`. -/
def IsInduciblePair (E : NonAbelianExtension T S) (α : Equiv T T) (β : Equiv S S) : Prop :=
  (α, β) ∈ Set.range (autInduceHom E)

/-- Defining equivalence for `IsInduciblePair`. -/
theorem isInduciblePair_def (E : NonAbelianExtension T S) (α : Equiv T T) (β : Equiv S S) :
    IsInduciblePair E α β ↔ (α, β) ∈ Set.range (autInduceHom E) := Iff.rfl

end AutSubAndHom

section InducibilityTheorem

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}

/-- The system of six cocycle-compatibility equations witnessing inducibility of `(α, β)` via
linear maps `ζ : A →ₗ[R] B` and `η : V →ₗ[R] M`. -/
def IsInducibleCondition (c : NonAbelianTwoCocycle T S) (α : Equiv T T) (β : Equiv S S)
    (ζ : A →ₗ[R] B) (η : V →ₗ[R] M) : Prop :=
  (∀ x y : A, β.toLieEquiv (c.omega x y) - c.omega (α.toLieEquiv x) (α.toLieEquiv y) =
    c.rhoB (α.toLieEquiv x) (ζ y) - c.rhoB (α.toLieEquiv y) (ζ x) - ζ ⁅x, y⁆ + ⁅ζ x, ζ y⁆) ∧
  (∀ (x : A) (a : B), β.toLieEquiv (c.rhoB x a) - c.rhoB (α.toLieEquiv x) (β.toLieEquiv a) =
    ⁅ζ x, β.toLieEquiv a⁆) ∧
  (∀ (x : A) (m : M),
    β.toLinearEquiv (c.rhoM x m) - c.rhoM (α.toLieEquiv x) (β.toLinearEquiv m) =
      ⁅ζ x, β.toLinearEquiv m⁆) ∧
  (∀ (v : V) (a : B),
    β.toLinearEquiv (c.mu v a) - c.mu (α.toLinearEquiv v) (β.toLieEquiv a) =
      -⁅β.toLieEquiv a, η v⁆) ∧
  (∀ (x : A) (v : V),
    β.toLinearEquiv (c.varpi x v) - c.varpi (α.toLieEquiv x) (α.toLinearEquiv v) =
      ⁅ζ x, η v⁆ - c.mu (α.toLinearEquiv v) (ζ x) + c.rhoM (α.toLieEquiv x) (η v) - η ⁅x, v⁆) ∧
  (∀ v : V, β.toLieEquiv (c.chi v) - c.chi (α.toLinearEquiv v) = S (η v) - ζ (T v))

/-- Defining equivalence for `IsInducibleCondition`. -/
theorem isInducibleCondition_def (c : NonAbelianTwoCocycle T S) (α : Equiv T T) (β : Equiv S S)
    (ζ : A →ₗ[R] B) (η : V →ₗ[R] M) :
    IsInducibleCondition c α β ζ η ↔
      (∀ x y : A,
        β.toLieEquiv (c.omega x y) - c.omega (α.toLieEquiv x) (α.toLieEquiv y) =
          c.rhoB (α.toLieEquiv x) (ζ y) - c.rhoB (α.toLieEquiv y) (ζ x) - ζ ⁅x, y⁆ +
            ⁅ζ x, ζ y⁆) ∧
      (∀ (x : A) (a : B),
        β.toLieEquiv (c.rhoB x a) - c.rhoB (α.toLieEquiv x) (β.toLieEquiv a) =
          ⁅ζ x, β.toLieEquiv a⁆) ∧
      (∀ (x : A) (m : M),
        β.toLinearEquiv (c.rhoM x m) - c.rhoM (α.toLieEquiv x) (β.toLinearEquiv m) =
          ⁅ζ x, β.toLinearEquiv m⁆) ∧
      (∀ (v : V) (a : B),
        β.toLinearEquiv (c.mu v a) - c.mu (α.toLinearEquiv v) (β.toLieEquiv a) =
          -⁅β.toLieEquiv a, η v⁆) ∧
      (∀ (x : A) (v : V),
        β.toLinearEquiv (c.varpi x v) - c.varpi (α.toLieEquiv x) (α.toLinearEquiv v) =
          ⁅ζ x, η v⁆ - c.mu (α.toLinearEquiv v) (ζ x) + c.rhoM (α.toLieEquiv x) (η v) -
            η ⁅x, v⁆) ∧
      (∀ v : V, β.toLieEquiv (c.chi v) - c.chi (α.toLinearEquiv v) = S (η v) - ζ (T v)) :=
  Iff.rfl

private noncomputable def inducibleZeta (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (γ : Equiv E.op E.op) (α : Equiv T T)
    (hA : ∀ x : E.EAlg, α.toLieEquiv (E.projA x) = E.projA (γ.toLieEquiv x)) : A →ₗ[R] B where
  toFun x := E.toKerA.symm ⟨γ.toLieEquiv (sec.secA x) - sec.secA (α.toLieEquiv x), by
    rw [LieHom.mem_ker, map_sub, ← hA, sec.projA_secA, sec.projA_secA, sub_self]⟩
  map_add' _ _ := E.inclA_injective <| by
    simp only [NonAbelianExtension.inclA_toKerA_symm, map_add]; abel
  map_smul' _ _ := E.inclA_injective <| by
    simp only [NonAbelianExtension.inclA_toKerA_symm, map_smul, RingHom.id_apply, smul_sub]

private lemma inclA_inducibleZeta (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (γ : Equiv E.op E.op) (α : Equiv T T)
    (hA : ∀ x : E.EAlg, α.toLieEquiv (E.projA x) = E.projA (γ.toLieEquiv x)) (x : A) :
    E.inclA (inducibleZeta E sec γ α hA x) =
      γ.toLieEquiv (sec.secA x) - sec.secA (α.toLieEquiv x) :=
  E.inclA_toKerA_symm _

private noncomputable def inducibleEta (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (γ : Equiv E.op E.op) (α : Equiv T T)
    (hV : ∀ v : E.EMod, α.toLinearEquiv (E.projV v) = E.projV (γ.toLinearEquiv v)) :
    V →ₗ[R] M where
  toFun v := E.toKerV.symm ⟨γ.toLinearEquiv (sec.secV v) - sec.secV (α.toLinearEquiv v), by
    rw [LinearMap.mem_ker, map_sub, ← hV, sec.projV_secV, sec.projV_secV, sub_self]⟩
  map_add' _ _ := E.inclV_injective <| by
    simp only [NonAbelianExtension.inclV_toKerV_symm, map_add]; abel
  map_smul' _ _ := E.inclV_injective <| by
    simp only [NonAbelianExtension.inclV_toKerV_symm, map_smul, RingHom.id_apply, smul_sub]

private lemma inclV_inducibleEta (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (γ : Equiv E.op E.op) (α : Equiv T T)
    (hV : ∀ v : E.EMod, α.toLinearEquiv (E.projV v) = E.projV (γ.toLinearEquiv v)) (v : V) :
    E.inclV (inducibleEta E sec γ α hV v) =
      γ.toLinearEquiv (sec.secV v) - sec.secV (α.toLinearEquiv v) :=
  E.inclV_toKerV_symm _

private lemma bracket_decomp_alg [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (a b : B) (x y : A) :
    ⁅E.inclA a + sec.secA x, E.inclA b + sec.secA y⁆ =
      E.inclA (⁅a, b⁆ + (cocycleOfSection E sec).omega x y + (cocycleOfSection E sec).rhoB x b -
        (cocycleOfSection E sec).rhoB y a) + sec.secA ⁅x, y⁆ := by
  have h1 : ⁅E.inclA a, sec.secA y⁆ = -E.inclA ((cocycleOfSection E sec).rhoB y a) := by
    rw [← lie_skew, inclA_cocycleOfSection_rhoB]
  have h2 : ⁅sec.secA x, E.inclA b⁆ = E.inclA ((cocycleOfSection E sec).rhoB x b) := by
    rw [inclA_cocycleOfSection_rhoB]
  have h3 : ⁅sec.secA x, sec.secA y⁆ =
      E.inclA ((cocycleOfSection E sec).omega x y) + sec.secA ⁅x, y⁆ := by
    rw [inclA_cocycleOfSection_omega, sub_add_cancel]
  simp only [add_lie, lie_add, ← LieHom.map_lie, h1, h2, h3, map_sub, map_add]; abel

private lemma bracket_decomp_mod [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (a : B) (x : A) (m : M) (v : V) :
    ⁅E.inclA a + sec.secA x, E.inclV m + sec.secV v⁆ =
      E.inclV (⁅a, m⁆ + (cocycleOfSection E sec).rhoM x m - (cocycleOfSection E sec).mu v a +
        (cocycleOfSection E sec).varpi x v) + sec.secV ⁅x, v⁆ := by
  have h1 : ⁅E.inclA a, sec.secV v⁆ = -E.inclV ((cocycleOfSection E sec).mu v a) := by
    rw [inclV_cocycleOfSection_mu, neg_neg]
  have h2 : ⁅sec.secA x, E.inclV m⁆ = E.inclV ((cocycleOfSection E sec).rhoM x m) := by
    rw [inclV_cocycleOfSection_rhoM]
  have h3 : ⁅sec.secA x, sec.secV v⁆ =
      E.inclV ((cocycleOfSection E sec).varpi x v) + sec.secV ⁅x, v⁆ := by
    rw [inclV_cocycleOfSection_varpi, sub_add_cancel]
  simp only [add_lie, lie_add, ← NonAbelianExtension.inclV_bracket_inclA_inclV, h1, h2, h3,
    map_sub, map_add]; abel

private lemma exists_aut_of_isInducibleCondition [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (α : Equiv T T) (β : Equiv S S) (ζ : A →ₗ[R] B) (η : V →ₗ[R] M)
    (h : IsInducibleCondition (cocycleOfSection E sec) α β ζ η) :
    ∃ γ : Equiv E.op E.op,
      (∀ x : E.EAlg, α.toLieEquiv (E.projA x) = E.projA (γ.toLieEquiv x)) ∧
      (∀ v : E.EMod, α.toLinearEquiv (E.projV v) = E.projV (γ.toLinearEquiv v)) ∧
      (∀ a : B, γ.toLieEquiv (E.inclA a) = E.inclA (β.toLieEquiv a)) ∧
      (∀ m : M, γ.toLinearEquiv (E.inclV m) = E.inclV (β.toLinearEquiv m)) := by
  let fA : E.EAlg →ₗ[R] E.EAlg :=
    { toFun := fun x ↦ E.inclA (β.toLieEquiv (sec.coordB x)) + E.inclA (ζ (E.projA x)) +
        sec.secA (α.toLieEquiv (E.projA x))
      map_add' := fun _ _ ↦ by simp only [map_add]; abel
      map_smul' := fun _ _ ↦ by simp only [map_smul, RingHom.id_apply, smul_add] }
  let gA : E.EAlg →ₗ[R] E.EAlg :=
    { toFun := fun y ↦ E.inclA (β.toLieEquiv.symm (sec.coordB y)) -
        E.inclA (β.toLieEquiv.symm (ζ (α.toLieEquiv.symm (E.projA y)))) +
        sec.secA (α.toLieEquiv.symm (E.projA y))
      map_add' := fun _ _ ↦ by simp only [map_add]; abel
      map_smul' := fun _ _ ↦ by simp only [map_smul, RingHom.id_apply, smul_add, smul_sub] }
  let fV : E.EMod →ₗ[R] E.EMod :=
    { toFun := fun v ↦ E.inclV (β.toLinearEquiv (sec.coordM v)) + E.inclV (η (E.projV v)) +
        sec.secV (α.toLinearEquiv (E.projV v))
      map_add' := fun _ _ ↦ by simp only [map_add]; abel
      map_smul' := fun _ _ ↦ by simp only [map_smul, RingHom.id_apply, smul_add] }
  let gV : E.EMod →ₗ[R] E.EMod :=
    { toFun := fun w ↦ E.inclV (β.toLinearEquiv.symm (sec.coordM w)) -
        E.inclV (β.toLinearEquiv.symm (η (α.toLinearEquiv.symm (E.projV w)))) +
        sec.secV (α.toLinearEquiv.symm (E.projV w))
      map_add' := fun _ _ ↦ by simp only [map_add]; abel
      map_smul' := fun _ _ ↦ by simp only [map_smul, RingHom.id_apply, smul_add, smul_sub] }
  have hfA_decomp : ∀ (a : B) (x : A),
      fA (E.inclA a + sec.secA x) =
        E.inclA (β.toLieEquiv a + ζ x) + sec.secA (α.toLieEquiv x) := fun a x ↦ by
    simp only [fA, LinearMap.coe_mk, AddHom.coe_mk, map_add, sec.coordB_inclA, sec.coordB_secA,
      E.projA_inclA, sec.projA_secA, map_zero, add_zero, zero_add]; abel
  have hfV_decomp : ∀ (m : M) (v : V),
      fV (E.inclV m + sec.secV v) =
        E.inclV (β.toLinearEquiv m + η v) + sec.secV (α.toLinearEquiv v) := fun m v ↦ by
    simp only [fV, LinearMap.coe_mk, AddHom.coe_mk, map_add, sec.coordM_inclV, sec.coordM_secV,
      E.projV_inclV, sec.projV_secV, map_zero, add_zero, zero_add]; abel
  have hleftA : ∀ x : E.EAlg, gA (fA x) = x := fun x ↦ by
    have hc : sec.coordB (fA x) = β.toLieEquiv (sec.coordB x) + ζ (E.projA x) := by simp [fA]
    have hp : E.projA (fA x) = α.toLieEquiv (E.projA x) := by simp [fA]
    dsimp only [gA, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hc, hp, map_add, LieEquiv.symm_apply_apply, LieEquiv.symm_apply_apply, map_add,
      add_sub_cancel_right, sec.inclA_coordB_add_secA]
  have hrightA : ∀ y : E.EAlg, fA (gA y) = y := fun y ↦ by
    have hc : sec.coordB (gA y) = β.toLieEquiv.symm (sec.coordB y) -
        β.toLieEquiv.symm (ζ (α.toLieEquiv.symm (E.projA y))) := by simp [gA]
    have hp : E.projA (gA y) = α.toLieEquiv.symm (E.projA y) := by simp [gA]
    dsimp only [fA, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hc, hp, map_sub, LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply,
      LieEquiv.apply_symm_apply, map_sub, sub_add_cancel, sec.inclA_coordB_add_secA]
  have hleftV : ∀ v : E.EMod, gV (fV v) = v := fun v ↦ by
    have hc : sec.coordM (fV v) = β.toLinearEquiv (sec.coordM v) + η (E.projV v) := by simp [fV]
    have hp : E.projV (fV v) = α.toLinearEquiv (E.projV v) := by simp [fV]
    dsimp only [gV, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hc, hp, map_add, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_add,
      add_sub_cancel_right, sec.inclV_coordM_add_secV]
  have hrightV : ∀ w : E.EMod, fV (gV w) = w := fun w ↦ by
    have hc : sec.coordM (gV w) = β.toLinearEquiv.symm (sec.coordM w) -
        β.toLinearEquiv.symm (η (α.toLinearEquiv.symm (E.projV w))) := by simp [gV]
    have hp : E.projV (gV w) = α.toLinearEquiv.symm (E.projV w) := by simp [gV]
    dsimp only [fV, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hc, hp, map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, map_sub, sub_add_cancel, sec.inclV_coordM_add_secV]
  refine ⟨{
    toLieEquiv :=
      { toFun := fA, invFun := gA, left_inv := hleftA, right_inv := hrightA,
        map_add' := fA.map_add', map_smul' := fA.map_smul',
        map_lie' := fun {u₁ u₂} ↦ by
          obtain ⟨h1, h2, _, _, _, _⟩ := (isInducibleCondition_def _ _ _ _ _).mp h
          have hu₁ := (sec.inclA_coordB_add_secA u₁).symm
          have hu₂ := (sec.inclA_coordB_add_secA u₂).symm
          set a := sec.coordB u₁; set x := E.projA u₁
          set b := sec.coordB u₂; set y := E.projA u₂
          rw [hu₁, hu₂, bracket_decomp_alg, hfA_decomp, hfA_decomp, hfA_decomp, bracket_decomp_alg]
          congr 1
          · apply congrArg E.inclA
            have h1' := sub_eq_iff_eq_add.mp (h1 x y)
            have h2b := sub_eq_iff_eq_add.mp (h2 x b)
            have h2a := sub_eq_iff_eq_add.mp (h2 y a)
            simp only [map_add, map_sub, LieEquiv.map_lie]
            rw [h1', h2b, h2a, add_lie, lie_add, lie_add, ← lie_skew (β.toLieEquiv a) (ζ y)]
            simp only [sub_eq_add_neg, neg_add]; abel
          · rw [LieEquiv.map_lie] }
    toLinearEquiv :=
      { toFun := fV, invFun := gV, left_inv := hleftV, right_inv := hrightV,
        map_add' := fV.map_add', map_smul' := fV.map_smul' }
    map_op' := fun u ↦ by
      change E.op (fV u) = fA (E.op u)
      obtain ⟨_, _, _, _, _, h6⟩ := (isInducibleCondition_def _ _ _ _ _).mp h
      have hu := (sec.inclV_coordM_add_secV u).symm
      set m := sec.coordM u; set v := E.projV u
      have hop : ∀ m' v', E.op (E.inclV m' + sec.secV v') =
          E.inclA (S m' + (cocycleOfSection E sec).chi v') + sec.secA (T v') := fun m' v' ↦ by
        rw [map_add, E.op_inclV, ← sub_add_cancel (E.op (sec.secV v')) (sec.secA (T v')),
          ← inclA_cocycleOfSection_chi E sec v']
        simp only [map_add]; abel
      have h6' := sub_eq_iff_eq_add.mp (h6 v)
      rw [hu, hfV_decomp, hop m v, hop (β.toLinearEquiv m + η v) (α.toLinearEquiv v),
        hfA_decomp, α.map_op]
      simp only [map_add, map_sub, β.map_op, h6']; abel
    map_lie_mod' := fun u₁ u₂ ↦ by
      change fV ⁅u₁, u₂⁆ = ⁅fA u₁, fV u₂⁆
      obtain ⟨_, _, h3, h4, h5, _⟩ := (isInducibleCondition_def _ _ _ _ _).mp h
      have hu₁ := (sec.inclA_coordB_add_secA u₁).symm
      have hu₂ := (sec.inclV_coordM_add_secV u₂).symm
      set a := sec.coordB u₁; set x := E.projA u₁
      set m := sec.coordM u₂; set v := E.projV u₂
      rw [hu₁, hu₂, bracket_decomp_mod, hfA_decomp, hfV_decomp, hfV_decomp, bracket_decomp_mod]
      congr 1
      · apply congrArg E.inclV
        have h3' := sub_eq_iff_eq_add.mp (h3 x m)
        have h4' := sub_eq_iff_eq_add.mp (h4 v a)
        have h5' := sub_eq_iff_eq_add.mp (h5 x v)
        simp only [map_add, map_sub, add_lie, lie_add]
        rw [β.map_lie_mod, h3', h4', h5']; abel
      · rw [α.map_lie_mod] },
    fun x ↦ by change α.toLieEquiv (E.projA x) = E.projA (fA x); simp [fA],
    fun v ↦ by change α.toLinearEquiv (E.projV v) = E.projV (fV v); simp [fV],
    fun a ↦ by change fA (E.inclA a) = E.inclA (β.toLieEquiv a); simp [fA],
    fun m ↦ by change fV (E.inclV m) = E.inclV (β.toLinearEquiv m); simp [fV]⟩

/-- A pair `(α, β)` is inducible with respect to a non-abelian extension `E` and section `sec`
if and only if there exist linear maps `ζ : A →ₗ[R] B` and `η : V →ₗ[R] M` satisfying
`IsInducibleCondition (cocycleOfSection E sec) α β ζ η`. -/
theorem isInduciblePair_iff [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (α : Equiv T T) (β : Equiv S S) :
    IsInduciblePair E α β ↔
      ∃ (ζ : A →ₗ[R] B) (η : V →ₗ[R] M),
        IsInducibleCondition (cocycleOfSection E sec) α β ζ η := by
  rw [isInduciblePair_def, mem_range_autInduceHom_iff_intertwining]
  constructor
  · rintro ⟨γ, hA, hV, hiA, hiV⟩
    refine ⟨inducibleZeta E sec γ α hA, inducibleEta E sec γ α hV,
      fun x y ↦ E.inclA_injective ?_, fun x a ↦ E.inclA_injective ?_,
      fun x m ↦ E.inclV_injective ?_, fun v a ↦ E.inclV_injective ?_,
      fun x v ↦ E.inclV_injective ?_, fun v ↦ E.inclA_injective ?_⟩
    · simp only [map_sub, map_add, ← hiA, inclA_cocycleOfSection_omega, LieEquiv.map_lie,
        LieHom.map_lie, inclA_cocycleOfSection_rhoB, inclA_inducibleZeta, lie_sub, sub_lie]
      rw [← lie_skew (sec.secA (α.toLieEquiv y)) (γ.toLieEquiv (sec.secA x)),
        ← lie_skew (sec.secA (α.toLieEquiv y)) (sec.secA (α.toLieEquiv x))]; abel
    · simp only [map_sub, ← hiA, inclA_cocycleOfSection_rhoB, LieHom.map_lie, LieEquiv.map_lie,
        inclA_inducibleZeta, sub_lie]
    · simp only [map_sub, ← hiV, inclV_cocycleOfSection_rhoM, γ.map_lie_mod,
        NonAbelianExtension.inclV_bracket_inclA_inclV, inclA_inducibleZeta, sub_lie]
    · simp only [map_sub, map_neg, ← hiV, ← hiA, inclV_cocycleOfSection_mu, γ.map_lie_mod,
        NonAbelianExtension.inclV_bracket_inclA_inclV, inclV_inducibleEta, lie_sub]; abel
    · simp only [map_sub, map_add, ← hiV, inclV_cocycleOfSection_varpi, γ.map_lie_mod,
        NonAbelianExtension.inclV_bracket_inclA_inclV, inclV_cocycleOfSection_mu,
        inclV_cocycleOfSection_rhoM, inclA_inducibleZeta, inclV_inducibleEta, lie_sub, sub_lie,
        α.map_lie_mod]; abel
    · simp only [map_sub, ← hiA, inclA_cocycleOfSection_chi, γ.map_op, ← E.op_inclV,
        inclV_inducibleEta, inclA_inducibleZeta, α.map_op]; abel
  · rintro ⟨ζ, η, h⟩
    exact exists_aut_of_isInducibleCondition E sec α β ζ η h

/-- Characterization of inducible pairs over projective `R`-modules `A` and `V` via section
existence. -/
theorem isInduciblePair_iff_of_projective [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (E : NonAbelianExtension T S) (α : Equiv T T) (β : Equiv S S) :
    IsInduciblePair E α β ↔
      ∃ (sec : ExtensionSection E) (ζ : A →ₗ[R] B) (η : V →ₗ[R] M),
        IsInducibleCondition (cocycleOfSection E sec) α β ζ η := by
  obtain ⟨sec⟩ := E.exists_section_of_projective
  exact ⟨fun h ↦ ⟨sec, (isInduciblePair_iff E sec α β).mp h⟩,
    fun ⟨sec', ζ, η, h⟩ ↦ (isInduciblePair_iff E sec' α β).mpr ⟨ζ, η, h⟩⟩

end InducibilityTheorem

private lemma equiv_symm_map_lie_mod {R A V : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
    [AddCommGroup V] [Module R V] [LieRingModule A V] {T : V →ₗ[R] A} (e : Equiv T T)
    (x : A) (v : V) :
    e.toLinearEquiv.symm ⁅x, v⁆ = ⁅e.toLieEquiv.symm x, e.toLinearEquiv.symm v⁆ := by
  simpa using e.symm.map_lie_mod x v

private lemma equiv_symm_map_op {R A V : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
    [AddCommGroup V] [Module R V] [LieRingModule A V] {T : V →ₗ[R] A} (e : Equiv T T) (v : V) :
    e.toLieEquiv.symm (T v) = T (e.toLinearEquiv.symm v) := by
  simpa using (e.symm.map_op v).symm

section CocycleAction

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}

namespace NonAbelianTwoCocycle

/-- Left action of `(α, β) ∈ Aut(A) × Aut(B)` on a non-abelian `2`-cocycle `c`, conjugating
`c.rhoB` and `c.rhoM` by `α₁⁻¹` on `A` and `β₁` / `β₂` on `B` and `M`. -/
def act (c : NonAbelianTwoCocycle T S) (α : LieAlgebra.RelRotaBaxter.Equiv T T)
    (β : LieAlgebra.RelRotaBaxter.Equiv S S) : NonAbelianTwoCocycle T S where
  omega :=
    { toFun := fun x ↦
        { toFun := fun y ↦ β.toLieEquiv (c.omega (α.toLieEquiv.symm x) (α.toLieEquiv.symm y))
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  varpi :=
    { toFun := fun x ↦
        { toFun := fun v ↦
            β.toLinearEquiv (c.varpi (α.toLieEquiv.symm x) (α.toLinearEquiv.symm v))
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  chi :=
    { toFun := fun v ↦ β.toLieEquiv (c.chi (α.toLinearEquiv.symm v))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  mu :=
    { toFun := fun v ↦
        { toFun := fun a ↦ β.toLinearEquiv (c.mu (α.toLinearEquiv.symm v) (β.toLieEquiv.symm a))
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  rhoB :=
    { toFun := fun x ↦
        { toFun := fun a ↦ β.toLieEquiv (c.rhoB (α.toLieEquiv.symm x) (β.toLieEquiv.symm a))
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  rhoM :=
    { toFun := fun x ↦
        { toFun := fun m ↦ β.toLinearEquiv (c.rhoM (α.toLieEquiv.symm x) (β.toLinearEquiv.symm m))
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  omega_self' x := by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [c.omega_self, map_zero]
  l2' x y a := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [LieEquiv.symm_apply_apply, LieEquiv.symm_apply_apply, LieEquiv.map_lie]
    simpa only [map_sub, LieEquiv.map_lie, LieEquiv.apply_symm_apply] using congrArg β.toLieEquiv
      (c.l2 (α.toLieEquiv.symm x) (α.toLieEquiv.symm y) (β.toLieEquiv.symm a))
  l3' x y z := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    simp only [LieEquiv.symm_apply_apply, LieEquiv.map_lie]
    simpa only [map_add] using congrArg β.toLieEquiv
      (c.l3 (α.toLieEquiv.symm x) (α.toLieEquiv.symm y) (α.toLieEquiv.symm z))
  l4' x y v := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [LieEquiv.map_lie α.toLieEquiv.symm, equiv_symm_map_lie_mod α y v,
      equiv_symm_map_lie_mod α x v, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      LieEquiv.symm_apply_apply]
    simpa only [map_sub] using congrArg β.toLinearEquiv
      (c.l4 (α.toLieEquiv.symm x) (α.toLieEquiv.symm y) (α.toLinearEquiv.symm v))
  l5' x y m := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, LieEquiv.map_lie]
    simpa only [map_sub, map_add, β.map_lie_mod, LinearEquiv.apply_symm_apply] using
      congrArg β.toLinearEquiv
        (c.l5 (α.toLieEquiv.symm x) (α.toLieEquiv.symm y) (β.toLinearEquiv.symm m))
  l6' x a v := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [equiv_symm_map_lie_mod α x v, LinearEquiv.symm_apply_apply, LieEquiv.symm_apply_apply]
    simpa only [map_sub, map_add, β.map_lie_mod, LieEquiv.apply_symm_apply] using
      congrArg β.toLinearEquiv
        (c.l6 (α.toLieEquiv.symm x) (β.toLieEquiv.symm a) (α.toLinearEquiv.symm v))
  l7' x a m := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [equiv_symm_map_lie_mod β a m]
    simpa only [map_sub, β.map_lie_mod, LieEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply] using congrArg β.toLinearEquiv
        (c.l7 (α.toLieEquiv.symm x) (β.toLieEquiv.symm a) (β.toLinearEquiv.symm m))
  l8' v m := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [equiv_symm_map_op α v, equiv_symm_map_op β m]
    simpa only [map_add, LieEquiv.map_lie, ← β.map_op, β.map_lie_mod,
      LinearEquiv.apply_symm_apply, LieEquiv.apply_symm_apply] using
      congrArg β.toLieEquiv (c.l8 (α.toLinearEquiv.symm v) (β.toLinearEquiv.symm m))
  l9' v₁ v₂ := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sub α.toLinearEquiv.symm, equiv_symm_map_lie_mod α (T v₁) v₂,
      equiv_symm_map_lie_mod α (T v₂) v₁, equiv_symm_map_op α v₁, equiv_symm_map_op α v₂]
    simpa only [map_add, map_sub, LieEquiv.map_lie, ← β.map_op, LieEquiv.symm_apply_apply] using
      congrArg β.toLieEquiv (c.l9 (α.toLinearEquiv.symm v₁) (α.toLinearEquiv.symm v₂))
  rhoB_der' x a b := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [LieEquiv.map_lie]
    simpa only [map_add, LieEquiv.map_lie, LieEquiv.apply_symm_apply] using congrArg β.toLieEquiv
      (c.rhoB_der (α.toLieEquiv.symm x) (β.toLieEquiv.symm a) (β.toLieEquiv.symm b))
  mu_cocycle' v a b := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [LieEquiv.map_lie]
    simpa only [map_sub, β.map_lie_mod, LieEquiv.apply_symm_apply] using congrArg β.toLinearEquiv
      (c.mu_cocycle (α.toLinearEquiv.symm v) (β.toLieEquiv.symm a) (β.toLieEquiv.symm b))

@[simp]
theorem act_omega (c : NonAbelianTwoCocycle T S) (α : LieAlgebra.RelRotaBaxter.Equiv T T)
    (β : LieAlgebra.RelRotaBaxter.Equiv S S) (x y : A) :
    (c.act α β).omega x y =
      β.toLieEquiv (c.omega (α.toLieEquiv.symm x) (α.toLieEquiv.symm y)) := by rfl

@[simp]
theorem act_varpi (c : NonAbelianTwoCocycle T S) (α : LieAlgebra.RelRotaBaxter.Equiv T T)
    (β : LieAlgebra.RelRotaBaxter.Equiv S S) (x : A) (v : V) :
    (c.act α β).varpi x v =
      β.toLinearEquiv (c.varpi (α.toLieEquiv.symm x) (α.toLinearEquiv.symm v)) := by rfl

@[simp]
theorem act_chi (c : NonAbelianTwoCocycle T S) (α : LieAlgebra.RelRotaBaxter.Equiv T T)
    (β : LieAlgebra.RelRotaBaxter.Equiv S S) (v : V) :
    (c.act α β).chi v = β.toLieEquiv (c.chi (α.toLinearEquiv.symm v)) := by rfl

@[simp]
theorem act_mu (c : NonAbelianTwoCocycle T S) (α : LieAlgebra.RelRotaBaxter.Equiv T T)
    (β : LieAlgebra.RelRotaBaxter.Equiv S S) (v : V) (a : B) :
    (c.act α β).mu v a =
      β.toLinearEquiv (c.mu (α.toLinearEquiv.symm v) (β.toLieEquiv.symm a)) := by rfl

@[simp]
theorem act_rhoB (c : NonAbelianTwoCocycle T S) (α : LieAlgebra.RelRotaBaxter.Equiv T T)
    (β : LieAlgebra.RelRotaBaxter.Equiv S S) (x : A) (a : B) :
    (c.act α β).rhoB x a =
      β.toLieEquiv (c.rhoB (α.toLieEquiv.symm x) (β.toLieEquiv.symm a)) := by rfl

@[simp]
theorem act_rhoM (c : NonAbelianTwoCocycle T S) (α : LieAlgebra.RelRotaBaxter.Equiv T T)
    (β : LieAlgebra.RelRotaBaxter.Equiv S S) (x : A) (m : M) :
    (c.act α β).rhoM x m =
      β.toLinearEquiv (c.rhoM (α.toLieEquiv.symm x) (β.toLinearEquiv.symm m)) := by rfl

@[simp]
theorem act_one (c : NonAbelianTwoCocycle T S) : c.act 1 1 = c := by ext x y <;> simp

private lemma mul_toLieEquiv_symm {T' : V →ₗ[R] A}
    (f g : LieAlgebra.RelRotaBaxter.Equiv T' T') (x : A) :
    (f * g).toLieEquiv.symm x = g.toLieEquiv.symm (f.toLieEquiv.symm x) := by
  simp [← LieAlgebra.RelRotaBaxter.Equiv.inv_toLieEquiv, mul_inv_rev]

private lemma mul_toLinearEquiv_symm {T' : V →ₗ[R] A}
    (f g : LieAlgebra.RelRotaBaxter.Equiv T' T') (v : V) :
    (f * g).toLinearEquiv.symm v = g.toLinearEquiv.symm (f.toLinearEquiv.symm v) := by
  simp [← LieAlgebra.RelRotaBaxter.Equiv.inv_toLinearEquiv, mul_inv_rev]

theorem act_mul (c : NonAbelianTwoCocycle T S)
    (α₁ α₂ : LieAlgebra.RelRotaBaxter.Equiv T T) (β₁ β₂ : LieAlgebra.RelRotaBaxter.Equiv S S) :
    c.act (α₁ * α₂) (β₁ * β₂) = (c.act α₂ β₂).act α₁ β₁ := by
  ext x y <;> simp [mul_toLieEquiv_symm, mul_toLinearEquiv_symm]

theorem act_isEquivBy {c c' : NonAbelianTwoCocycle T S} {ζ : A →ₗ[R] B} {η : V →ₗ[R] M}
    (h : c.IsEquivBy c' ζ η) (α : LieAlgebra.RelRotaBaxter.Equiv T T)
    (β : LieAlgebra.RelRotaBaxter.Equiv S S) :
    (c.act α β).IsEquivBy (c'.act α β)
      (β.toLieEquiv.toLinearEquiv.toLinearMap.comp
        (ζ.comp α.toLieEquiv.symm.toLinearEquiv.toLinearMap))
      (β.toLinearEquiv.toLinearMap.comp (η.comp α.toLinearEquiv.symm.toLinearMap)) := by
  rw [isEquivBy_def] at h ⊢
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨fun x y ↦ ?_, fun x a ↦ ?_, fun x m ↦ ?_, fun v a ↦ ?_, fun v ↦ ?_, fun x v ↦ ?_⟩
  · simpa only [act_omega, act_rhoB, LinearMap.comp_apply, LieEquiv.coe_toLinearEquiv,
      LinearEquiv.coe_toLinearMap, map_sub, map_add, LieEquiv.symm_apply_apply,
      LieEquiv.apply_symm_apply, LieEquiv.map_lie] using
      congrArg β.toLieEquiv (h1 (α.toLieEquiv.symm x) (α.toLieEquiv.symm y))
  · simpa only [act_rhoB, LinearMap.comp_apply, LieEquiv.coe_toLinearEquiv,
      LinearEquiv.coe_toLinearMap, map_sub, LieEquiv.map_lie, LieEquiv.apply_symm_apply] using
      congrArg β.toLieEquiv (h2 (α.toLieEquiv.symm x) (β.toLieEquiv.symm a))
  · simpa only [act_rhoM, LinearMap.comp_apply, LieEquiv.coe_toLinearEquiv,
      LinearEquiv.coe_toLinearMap, map_sub, β.map_lie_mod, LinearEquiv.apply_symm_apply] using
      congrArg β.toLinearEquiv (h3 (α.toLieEquiv.symm x) (β.toLinearEquiv.symm m))
  · simpa only [act_mu, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_sub, map_neg,
      β.map_lie_mod, LieEquiv.apply_symm_apply] using
      congrArg β.toLinearEquiv (h4 (α.toLinearEquiv.symm v) (β.toLieEquiv.symm a))
  · simpa only [act_chi, LinearMap.comp_apply, LieEquiv.coe_toLinearEquiv,
      LinearEquiv.coe_toLinearMap, map_sub, ← β.map_op, equiv_symm_map_op α v] using
      congrArg β.toLieEquiv (h5 (α.toLinearEquiv.symm v))
  · simpa only [act_varpi, act_rhoM, act_mu, LinearMap.comp_apply, LieEquiv.coe_toLinearEquiv,
      LinearEquiv.coe_toLinearMap, map_sub, map_add, LieEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, LieEquiv.apply_symm_apply,
      β.map_lie_mod, equiv_symm_map_lie_mod α x v] using
      congrArg β.toLinearEquiv (h6 (α.toLieEquiv.symm x) (α.toLinearEquiv.symm v))

theorem act_equiv_of_equiv {c c' : NonAbelianTwoCocycle T S} (h : c.Equiv c')
    (α : LieAlgebra.RelRotaBaxter.Equiv T T) (β : LieAlgebra.RelRotaBaxter.Equiv S S) :
    (c.act α β).Equiv (c'.act α β) := by
  rw [equiv_def] at h ⊢
  rcases h with ⟨ζ, η, h'⟩
  exact ⟨_, _, act_isEquivBy h' α β⟩

theorem act_isEquivBy_iff_isInducibleCondition (c : NonAbelianTwoCocycle T S)
    (α : LieAlgebra.RelRotaBaxter.Equiv T T) (β : LieAlgebra.RelRotaBaxter.Equiv S S)
    (ζ : A →ₗ[R] B) (η : V →ₗ[R] M) :
    (c.act α β).IsEquivBy c
        (ζ.comp α.toLieEquiv.symm.toLinearEquiv.toLinearMap)
        (η.comp α.toLinearEquiv.symm.toLinearMap) ↔
      IsInducibleCondition c α β ζ η := by
  rw [isEquivBy_def, isInducibleCondition_def]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun x y ↦ ?_, fun x a ↦ ?_, fun x m ↦ ?_, fun v a ↦ ?_, fun x v ↦ ?_, fun v ↦ ?_⟩
    · simpa [LieEquiv.map_lie] using h1 (α.toLieEquiv x) (α.toLieEquiv y)
    · simpa using h2 (α.toLieEquiv x) (β.toLieEquiv a)
    · simpa using h3 (α.toLieEquiv x) (β.toLinearEquiv m)
    · simpa using h4 (α.toLinearEquiv v) (β.toLieEquiv a)
    · have hxv := h6 (α.toLieEquiv x) (α.toLinearEquiv v)
      rw [← α.map_lie_mod x v] at hxv
      simp only [act_varpi, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LieEquiv.coe_toLinearEquiv, LieEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at hxv
      rw [hxv]; abel
    · simpa [α.map_op v] using h5 (α.toLinearEquiv v)
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun x y ↦ ?_, fun x a ↦ ?_, fun x m ↦ ?_, fun v a ↦ ?_, fun v ↦ ?_, fun x v ↦ ?_⟩
    · simpa [LieEquiv.map_lie] using h1 (α.toLieEquiv.symm x) (α.toLieEquiv.symm y)
    · simpa using h2 (α.toLieEquiv.symm x) (β.toLieEquiv.symm a)
    · simpa using h3 (α.toLieEquiv.symm x) (β.toLinearEquiv.symm m)
    · simpa using h4 (α.toLinearEquiv.symm v) (β.toLieEquiv.symm a)
    · simpa [equiv_symm_map_op α v] using h6 (α.toLinearEquiv.symm v)
    · have hxv := h5 (α.toLieEquiv.symm x) (α.toLinearEquiv.symm v)
      simp only [LieEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hxv
      simp only [act_varpi, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LieEquiv.coe_toLinearEquiv, equiv_symm_map_lie_mod α x v]
      rw [hxv]; abel

theorem act_equiv_iff_exists_isInducibleCondition (c : NonAbelianTwoCocycle T S)
    (α : LieAlgebra.RelRotaBaxter.Equiv T T) (β : LieAlgebra.RelRotaBaxter.Equiv S S) :
    (c.act α β).Equiv c ↔
      ∃ (ζ : A →ₗ[R] B) (η : V →ₗ[R] M), IsInducibleCondition c α β ζ η := by
  constructor
  · intro h; rw [equiv_def] at h; rcases h with ⟨ζ', η', h'⟩
    refine ⟨ζ'.comp α.toLieEquiv.toLinearEquiv.toLinearMap,
      η'.comp α.toLinearEquiv.toLinearMap,
      (act_isEquivBy_iff_isInducibleCondition c α β _ _).mp ?_⟩
    convert h' using 1 <;> ext <;> simp
  · rintro ⟨ζ, η, h⟩
    exact (equiv_def (c.act α β) c).mpr
      ⟨_, _, (act_isEquivBy_iff_isInducibleCondition c α β ζ η).mpr h⟩

end NonAbelianTwoCocycle

namespace NonAbelianSecondCohomology

/-- Left action of `Aut(A) × Aut(B)` on `NonAbelianSecondCohomology T S` induced by
`NonAbelianTwoCocycle.act`. -/
def act (α : Equiv T T) (β : Equiv S S) :
    NonAbelianSecondCohomology T S → NonAbelianSecondCohomology T S :=
  Quotient.map (fun c ↦ c.act α β) fun c₁ c₂ h ↦
    have hq : nonAbelianSecondCohomologyMk c₁ = nonAbelianSecondCohomologyMk c₂ := by
      rw [nonAbelianSecondCohomologyMk_def, nonAbelianSecondCohomologyMk_def]
      exact Quotient.sound h
    Quotient.exact (by
      simpa only [nonAbelianSecondCohomologyMk_def] using
        nonAbelianSecondCohomologyMk_eq_iff.mpr
          (NonAbelianTwoCocycle.act_equiv_of_equiv (nonAbelianSecondCohomologyMk_eq_iff.mp hq) α β))

@[simp]
theorem act_mk (α : Equiv T T) (β : Equiv S S) (c : NonAbelianTwoCocycle T S) :
    act α β (nonAbelianSecondCohomologyMk c) = nonAbelianSecondCohomologyMk (c.act α β) := by
  rw [act, nonAbelianSecondCohomologyMk_def, Quotient.map_mk, ← nonAbelianSecondCohomologyMk_def]

@[simp]
theorem act_one (q : NonAbelianSecondCohomology T S) : act 1 1 q = q := by
  obtain ⟨c, rfl⟩ := nonAbelianSecondCohomologyMk_surjective q; simp

theorem act_mul (α₁ α₂ : Equiv T T) (β₁ β₂ : Equiv S S) (q : NonAbelianSecondCohomology T S) :
    act (α₁ * α₂) (β₁ * β₂) q = act α₁ β₁ (act α₂ β₂ q) := by
  obtain ⟨c, rfl⟩ := nonAbelianSecondCohomologyMk_surjective q; simp [NonAbelianTwoCocycle.act_mul]

end NonAbelianSecondCohomology

/-- A pair `(α, β)` is inducible with respect to `E` and section `sec` if and only if
`(cocycleOfSection E sec).act α β` is equivalent to `cocycleOfSection E sec`. -/
theorem isInduciblePair_iff_equiv_act [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (α : Equiv T T) (β : Equiv S S) :
    IsInduciblePair E α β ↔
      ((cocycleOfSection E sec).act α β).Equiv (cocycleOfSection E sec) := by
  rw [isInduciblePair_iff E sec α β,
    ← NonAbelianTwoCocycle.act_equiv_iff_exists_isInducibleCondition]

/-- Over projective `R`-modules `A` and `V`, `(α, β)` is inducible with respect to `E` if and
only if `NonAbelianSecondCohomology.act α β E.extensionClass = E.extensionClass`. -/
theorem isInduciblePair_iff_act_extensionClass [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (E : NonAbelianExtension T S) (α : Equiv T T) (β : Equiv S S) :
    IsInduciblePair E α β ↔
      NonAbelianSecondCohomology.act α β E.extensionClass = E.extensionClass := by
  obtain ⟨sec⟩ := E.exists_section_of_projective
  rw [E.extensionClass_eq_mk_cocycleOfSection sec, NonAbelianSecondCohomology.act_mk,
    nonAbelianSecondCohomologyMk_eq_iff, isInduciblePair_iff_equiv_act E sec α β]

/-- Section-explicit variant of `isInduciblePair_iff_act_extensionClass`. -/
theorem isInduciblePair_iff_mk_act_eq_extensionClass [Module.Projective R A]
    [Module.Projective R V] [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (α : Equiv T T) (β : Equiv S S) :
    IsInduciblePair E α β ↔
      nonAbelianSecondCohomologyMk ((cocycleOfSection E sec).act α β) = E.extensionClass := by
  rw [E.extensionClass_eq_mk_cocycleOfSection sec, nonAbelianSecondCohomologyMk_eq_iff,
    isInduciblePair_iff_equiv_act E sec α β]

end CocycleAction

section AbelianSpecialization

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}

/-- System of six compatibility equations characterizing inducibility of `(α, β)` with respect to
a representation `rep` and `2`-cochain `f` via `(ζ, η)`. -/
def IsAbelianInducibleCondition (rep : Rep T S) (f : TwoCochain R A V B M) (α : Equiv T T)
    (β : Equiv S S) (ζ : A →ₗ[R] B) (η : V →ₗ[R] M) : Prop :=
  (∀ x y : A, β.toLieEquiv (f.1 x y) - f.1 (α.toLieEquiv x) (α.toLieEquiv y) =
    rep.rhoB (α.toLieEquiv x) (ζ y) - rep.rhoB (α.toLieEquiv y) (ζ x) - ζ ⁅x, y⁆) ∧
  (∀ (x : A) (v : V), β.toLinearEquiv (f.2.1 x v) - f.2.1 (α.toLieEquiv x) (α.toLinearEquiv v) =
    rep.rhoM (α.toLieEquiv x) (η v) - rep.mu (α.toLinearEquiv v) (ζ x) - η ⁅x, v⁆) ∧
  (∀ v : V, β.toLieEquiv (f.2.2 v) - f.2.2 (α.toLinearEquiv v) = S (η v) - ζ (T v)) ∧
  (∀ (x : A) (a : B),
    β.toLieEquiv (rep.rhoB x a) = rep.rhoB (α.toLieEquiv x) (β.toLieEquiv a)) ∧
  (∀ (x : A) (m : M),
    β.toLinearEquiv (rep.rhoM x m) = rep.rhoM (α.toLieEquiv x) (β.toLinearEquiv m)) ∧
  (∀ (v : V) (a : B),
    β.toLinearEquiv (rep.mu v a) = rep.mu (α.toLinearEquiv v) (β.toLieEquiv a))

/-- Defining equivalence for `IsAbelianInducibleCondition`. -/
theorem isAbelianInducibleCondition_def (rep : Rep T S) (f : TwoCochain R A V B M)
    (α : Equiv T T) (β : Equiv S S) (ζ : A →ₗ[R] B) (η : V →ₗ[R] M) :
    IsAbelianInducibleCondition rep f α β ζ η ↔
      (∀ x y : A, β.toLieEquiv (f.1 x y) - f.1 (α.toLieEquiv x) (α.toLieEquiv y) =
        rep.rhoB (α.toLieEquiv x) (ζ y) - rep.rhoB (α.toLieEquiv y) (ζ x) - ζ ⁅x, y⁆) ∧
      (∀ (x : A) (v : V),
        β.toLinearEquiv (f.2.1 x v) - f.2.1 (α.toLieEquiv x) (α.toLinearEquiv v) =
          rep.rhoM (α.toLieEquiv x) (η v) - rep.mu (α.toLinearEquiv v) (ζ x) - η ⁅x, v⁆) ∧
      (∀ v : V, β.toLieEquiv (f.2.2 v) - f.2.2 (α.toLinearEquiv v) = S (η v) - ζ (T v)) ∧
      (∀ (x : A) (a : B),
        β.toLieEquiv (rep.rhoB x a) = rep.rhoB (α.toLieEquiv x) (β.toLieEquiv a)) ∧
      (∀ (x : A) (m : M),
        β.toLinearEquiv (rep.rhoM x m) = rep.rhoM (α.toLieEquiv x) (β.toLinearEquiv m)) ∧
      (∀ (v : V) (a : B),
        β.toLinearEquiv (rep.mu v a) = rep.mu (α.toLinearEquiv v) (β.toLieEquiv a)) :=
  Iff.rfl

/-- Subgroup `C_{(μ, ρ_B, ρ_M)}` of compatible pairs `(α, β) ∈ Aut(A) × Aut(B)` preserving
the representation `rep`. -/
def compatibleAutPairs (rep : Rep T S) : Subgroup (Equiv T T × Equiv S S) where
  carrier :=
    { p | (∀ (x : A) (a : B),
            p.2.toLieEquiv (rep.rhoB x a) = rep.rhoB (p.1.toLieEquiv x) (p.2.toLieEquiv a)) ∧
          (∀ (x : A) (m : M),
            p.2.toLinearEquiv (rep.rhoM x m) =
              rep.rhoM (p.1.toLieEquiv x) (p.2.toLinearEquiv m)) ∧
          (∀ (v : V) (a : B),
            p.2.toLinearEquiv (rep.mu v a) = rep.mu (p.1.toLinearEquiv v) (p.2.toLieEquiv a)) }
  one_mem' := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  mul_mem' {p q} hp hq :=
    ⟨fun x a ↦ by simp [Prod.fst_mul, Prod.snd_mul, hp.1, hq.1],
     fun x m ↦ by simp [Prod.fst_mul, Prod.snd_mul, hp.2.1, hq.2.1],
     fun v a ↦ by simp [Prod.fst_mul, Prod.snd_mul, hp.2.2, hq.2.2]⟩
  inv_mem' {p} hp :=
    ⟨fun x a ↦ p.2.toLieEquiv.injective <| by
      change p.2.toLieEquiv _ = p.2.toLieEquiv _
      simp only [Prod.snd_inv, Prod.fst_inv, Equiv.inv_toLieEquiv, LieEquiv.apply_symm_apply]
      rw [hp.1, LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply],
     fun x m ↦ p.2.toLinearEquiv.injective <| by
      simp only [Prod.snd_inv, Prod.fst_inv, Equiv.inv_toLieEquiv, Equiv.inv_toLinearEquiv,
        LinearEquiv.apply_symm_apply]
      rw [hp.2.1, LieEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply],
     fun v a ↦ p.2.toLinearEquiv.injective <| by
      simp only [Prod.snd_inv, Prod.fst_inv, Equiv.inv_toLieEquiv, Equiv.inv_toLinearEquiv,
        LinearEquiv.apply_symm_apply]
      rw [hp.2.2, LinearEquiv.apply_symm_apply, LieEquiv.apply_symm_apply]⟩

theorem mem_compatibleAutPairs_iff (rep : Rep T S) (p : Equiv T T × Equiv S S) :
    p ∈ compatibleAutPairs rep ↔
      (∀ (x : A) (a : B),
        p.2.toLieEquiv (rep.rhoB x a) = rep.rhoB (p.1.toLieEquiv x) (p.2.toLieEquiv a)) ∧
      (∀ (x : A) (m : M),
        p.2.toLinearEquiv (rep.rhoM x m) = rep.rhoM (p.1.toLieEquiv x) (p.2.toLinearEquiv m)) ∧
      (∀ (v : V) (a : B),
        p.2.toLinearEquiv (rep.mu v a) = rep.mu (p.1.toLinearEquiv v) (p.2.toLieEquiv a)) :=
  Iff.rfl

theorem mk_mem_compatibleAutPairs_iff (rep : Rep T S) (α : Equiv T T) (β : Equiv S S) :
    (α, β) ∈ compatibleAutPairs rep ↔
      (∀ (x : A) (a : B),
        β.toLieEquiv (rep.rhoB x a) = rep.rhoB (α.toLieEquiv x) (β.toLieEquiv a)) ∧
      (∀ (x : A) (m : M),
        β.toLinearEquiv (rep.rhoM x m) = rep.rhoM (α.toLieEquiv x) (β.toLinearEquiv m)) ∧
      (∀ (v : V) (a : B),
        β.toLinearEquiv (rep.mu v a) = rep.mu (α.toLinearEquiv v) (β.toLieEquiv a)) :=
  Iff.rfl

theorem compatibleAutPairs_rhoB {rep : Rep T S} {α : Equiv T T} {β : Equiv S S}
    (h : (α, β) ∈ compatibleAutPairs rep) (x : A) (a : B) :
    β.toLieEquiv (rep.rhoB x a) = rep.rhoB (α.toLieEquiv x) (β.toLieEquiv a) := h.1 x a

theorem compatibleAutPairs_rhoM {rep : Rep T S} {α : Equiv T T} {β : Equiv S S}
    (h : (α, β) ∈ compatibleAutPairs rep) (x : A) (m : M) :
    β.toLinearEquiv (rep.rhoM x m) = rep.rhoM (α.toLieEquiv x) (β.toLinearEquiv m) := h.2.1 x m

theorem compatibleAutPairs_mu {rep : Rep T S} {α : Equiv T T} {β : Equiv S S}
    (h : (α, β) ∈ compatibleAutPairs rep) (v : V) (a : B) :
    β.toLinearEquiv (rep.mu v a) = rep.mu (α.toLinearEquiv v) (β.toLieEquiv a) := h.2.2 v a

private lemma compatibleAutPairs_rhoB_inv {rep : Rep T S} {α : Equiv T T} {β : Equiv S S}
    (h : (α, β) ∈ compatibleAutPairs rep) (x : A) (a : B) :
    rep.rhoB x (β.toLieEquiv a) = β.toLieEquiv (rep.rhoB (α.toLieEquiv.symm x) a) := by
  simpa using (compatibleAutPairs_rhoB h (α.toLieEquiv.symm x) a).symm

private lemma compatibleAutPairs_rhoM_inv {rep : Rep T S} {α : Equiv T T} {β : Equiv S S}
    (h : (α, β) ∈ compatibleAutPairs rep) (x : A) (m : M) :
    rep.rhoM x (β.toLinearEquiv m) = β.toLinearEquiv (rep.rhoM (α.toLieEquiv.symm x) m) := by
  simpa using (compatibleAutPairs_rhoM h (α.toLieEquiv.symm x) m).symm

private lemma compatibleAutPairs_mu_inv {rep : Rep T S} {α : Equiv T T} {β : Equiv S S}
    (h : (α, β) ∈ compatibleAutPairs rep) (v : V) (a : B) :
    rep.mu v (β.toLieEquiv a) = β.toLinearEquiv (rep.mu (α.toLinearEquiv.symm v) a) := by
  simpa using (compatibleAutPairs_mu h (α.toLinearEquiv.symm v) a).symm

/-- Linear action of `(α, β) ∈ Aut(A) × Aut(B)` on `TwoCochain R A V B M`. -/
def twoCochainAct (α : Equiv T T) (β : Equiv S S) :
    TwoCochain R A V B M →ₗ[R] TwoCochain R A V B M where
  toFun f :=
    ( ⟨ { toFun := fun x ↦
            { toFun := fun y ↦ β.toLieEquiv (f.1 (α.toLieEquiv.symm x) (α.toLieEquiv.symm y))
              map_add' := fun _ _ ↦ by simp
              map_smul' := fun _ _ ↦ by simp }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp },
        fun x ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [show f.1 (α.toLieEquiv.symm x) (α.toLieEquiv.symm x) = 0 from f.1.2 _, map_zero] ⟩,
      { toFun := fun x ↦
          { toFun := fun v ↦
              β.toLinearEquiv (f.2.1 (α.toLieEquiv.symm x) (α.toLinearEquiv.symm v))
            map_add' := fun _ _ ↦ by simp
            map_smul' := fun _ _ ↦ by simp }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp },
      { toFun := fun v ↦ β.toLieEquiv (f.2.2 (α.toLinearEquiv.symm v))
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp } )
  map_add' _ _ := Prod.ext (Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp))
    (Prod.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp)
      (LinearMap.ext fun _ ↦ by simp))
  map_smul' _ _ := Prod.ext (Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp))
    (Prod.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp)
      (LinearMap.ext fun _ ↦ by simp))

@[simp]
theorem twoCochainAct_fst_apply (α : Equiv T T) (β : Equiv S S) (f : TwoCochain R A V B M)
    (x y : A) :
    (twoCochainAct α β f).1 x y =
      β.toLieEquiv (f.1 (α.toLieEquiv.symm x) (α.toLieEquiv.symm y)) := by rfl

@[simp]
theorem twoCochainAct_snd_fst_apply (α : Equiv T T) (β : Equiv S S) (f : TwoCochain R A V B M)
    (x : A) (v : V) :
    (twoCochainAct α β f).2.1 x v =
      β.toLinearEquiv (f.2.1 (α.toLieEquiv.symm x) (α.toLinearEquiv.symm v)) := by rfl

@[simp]
theorem twoCochainAct_snd_snd_apply (α : Equiv T T) (β : Equiv S S) (f : TwoCochain R A V B M)
    (v : V) :
    (twoCochainAct α β f).2.2 v = β.toLieEquiv (f.2.2 (α.toLinearEquiv.symm v)) := by rfl

theorem twoCochainAct_one : twoCochainAct (1 : Equiv T T) (1 : Equiv S S) = LinearMap.id :=
  LinearMap.ext fun _ ↦ Prod.ext (Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦
    by simp)) (Prod.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp)
    (LinearMap.ext fun _ ↦ by simp))

@[simp]
theorem twoCochainAct_one_apply (f : TwoCochain R A V B M) :
    twoCochainAct (1 : Equiv T T) (1 : Equiv S S) f = f := by
  rw [twoCochainAct_one, LinearMap.id_apply]

theorem twoCochainAct_mul (α₁ α₂ : Equiv T T) (β₁ β₂ : Equiv S S) (f : TwoCochain R A V B M) :
    twoCochainAct (α₁ * α₂) (β₁ * β₂) f = twoCochainAct α₁ β₁ (twoCochainAct α₂ β₂ f) := by
  refine Prod.ext (Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ ?_))
    (Prod.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ ?_) (LinearMap.ext fun _ ↦ ?_))
  · simp [← Equiv.inv_toLieEquiv, mul_inv_rev]
  · simp [← Equiv.inv_toLieEquiv, ← Equiv.inv_toLinearEquiv, mul_inv_rev]
  · simp [← Equiv.inv_toLinearEquiv, mul_inv_rev]

/-- Compatibility with `rep` ensures `twoCochainAct α β` preserves `twoCocycle rep`. -/
theorem twoCochainAct_mem_twoCocycle [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    {rep : Rep T S} {α : Equiv T T} {β : Equiv S S} (h : (α, β) ∈ compatibleAutPairs rep)
    {f : TwoCochain R A V B M} (hf : f ∈ twoCocycle rep) :
    twoCochainAct α β f ∈ twoCocycle rep := by
  rw [mem_twoCocycle_iff, isTwoCocycle_def] at hf ⊢
  rcases hf with ⟨hf1, hf2, hf3⟩
  refine ⟨fun x y z ↦ ?_, fun x y v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
  · simpa only [twoCochainAct_fst_apply, compatibleAutPairs_rhoB_inv h, LieEquiv.map_lie,
      map_add, map_sub, map_zero] using
      congrArg β.toLieEquiv (hf1 (α.toLieEquiv.symm x) (α.toLieEquiv.symm y) (α.toLieEquiv.symm z))
  · simpa only [twoCochainAct_snd_fst_apply, twoCochainAct_fst_apply,
      compatibleAutPairs_mu_inv h, compatibleAutPairs_rhoM_inv h,
      LieEquiv.map_lie α.toLieEquiv.symm, equiv_symm_map_lie_mod α, map_add, map_sub,
      map_neg, map_zero] using congrArg β.toLinearEquiv
      (hf2 (α.toLieEquiv.symm x) (α.toLieEquiv.symm y) (α.toLinearEquiv.symm v))
  · simp only [twoCochainAct_snd_snd_apply, twoCochainAct_fst_apply, twoCochainAct_snd_fst_apply]
    rw [map_sub α.toLinearEquiv.symm, equiv_symm_map_lie_mod α (T v₁) v₂,
      equiv_symm_map_lie_mod α (T v₂) v₁]
    simpa only [compatibleAutPairs_rhoB_inv h, compatibleAutPairs_mu_inv h,
      equiv_symm_map_op α, ← β.map_op, map_add, map_sub, map_zero] using
      congrArg β.toLieEquiv (hf3 (α.toLinearEquiv.symm v₁) (α.toLinearEquiv.symm v₂))

/-- Induced `R`-linear action of `(α, β) ∈ compatibleAutPairs rep` on `twoCocycle rep`. -/
def twoCocycleAct [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] {rep : Rep T S}
    (α : Equiv T T) (β : Equiv S S) (h : (α, β) ∈ compatibleAutPairs rep) :
    twoCocycle rep →ₗ[R] twoCocycle rep where
  toFun f := ⟨twoCochainAct α β f.1, twoCochainAct_mem_twoCocycle h f.2⟩
  map_add' _ _ := Subtype.ext (map_add (twoCochainAct α β) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (twoCochainAct α β) _ _)

@[simp]
theorem coe_twoCocycleAct [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] {rep : Rep T S}
    (α : Equiv T T) (β : Equiv S S) (h : (α, β) ∈ compatibleAutPairs rep) (f : twoCocycle rep) :
    (twoCocycleAct α β h f : TwoCochain R A V B M) = twoCochainAct α β f.1 := by rfl

@[simp]
theorem twoCocycleAct_one [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] {rep : Rep T S}
    (f : twoCocycle rep) :
    twoCocycleAct (1 : Equiv T T) (1 : Equiv S S) ((compatibleAutPairs rep).one_mem) f = f :=
  Subtype.ext (twoCochainAct_one_apply f.1)

theorem twoCocycleAct_mul [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] {rep : Rep T S}
    {α₁ α₂ : Equiv T T} {β₁ β₂ : Equiv S S}
    (h₁ : (α₁, β₁) ∈ compatibleAutPairs rep) (h₂ : (α₂, β₂) ∈ compatibleAutPairs rep)
    (f : twoCocycle rep) :
    twoCocycleAct (α₁ * α₂) (β₁ * β₂) ((compatibleAutPairs rep).mul_mem h₁ h₂) f =
      twoCocycleAct α₁ β₁ h₁ (twoCocycleAct α₂ β₂ h₂ f) :=
  Subtype.ext (twoCochainAct_mul α₁ α₂ β₁ β₂ f.1)

theorem twoCochainAct_d12 [LieModule R A V] {rep : Rep T S} {α : Equiv T T} {β : Equiv S S}
    (h : (α, β) ∈ compatibleAutPairs rep) (φ : OneCochain R A V B M) :
    twoCochainAct α β (d12 rep φ) =
      d12 rep (β.toLieEquiv.toLinearEquiv.toLinearMap.comp
          (φ.1.comp α.toLieEquiv.symm.toLinearEquiv.toLinearMap),
        β.toLinearEquiv.toLinearMap.comp (φ.2.comp α.toLinearEquiv.symm.toLinearMap)) := by
  refine Prod.ext (Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ ?_))
    (Prod.ext (LinearMap.ext fun x ↦ LinearMap.ext fun v ↦ ?_) (LinearMap.ext fun v ↦ ?_))
  · simp [compatibleAutPairs_rhoB_inv h, LieEquiv.map_lie]
  · simp [compatibleAutPairs_mu_inv h, compatibleAutPairs_rhoM_inv h, equiv_symm_map_lie_mod α x v]
  · simp [equiv_symm_map_op α v, β.map_op]

theorem twoCocycleAct_d12Cocycle [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    {rep : Rep T S} {α : Equiv T T} {β : Equiv S S}
    (h : (α, β) ∈ compatibleAutPairs rep) (φ : OneCochain R A V B M) :
    twoCocycleAct α β h (d12Cocycle rep φ) =
      d12Cocycle rep (β.toLieEquiv.toLinearEquiv.toLinearMap.comp
          (φ.1.comp α.toLieEquiv.symm.toLinearEquiv.toLinearMap),
        β.toLinearEquiv.toLinearMap.comp (φ.2.comp α.toLinearEquiv.symm.toLinearMap)) :=
  Subtype.ext (by simp [twoCochainAct_d12 h φ])

/-- Cohomological characterization of `twoCocycleAct α β h f` lying in the class of `f`. -/
theorem secondCohomologyMk_twoCocycleAct_eq_iff [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    {rep : Rep T S} {f : twoCocycle rep} {α : Equiv T T} {β : Equiv S S}
    (h : (α, β) ∈ compatibleAutPairs rep) :
    secondCohomologyMk rep (twoCocycleAct α β h f) = secondCohomologyMk rep f ↔
      ∃ (ζ : A →ₗ[R] B) (η : V →ₗ[R] M), IsAbelianInducibleCondition rep f.1 α β ζ η := by
  rw [secondCohomologyMk_eq_iff]
  simp only [isAbelianInducibleCondition_def]
  have hcoe : ((twoCocycleAct α β h f - f : twoCocycle rep) : TwoCochain R A V B M) =
      (twoCocycleAct α β h f : TwoCochain R A V B M) - (f : TwoCochain R A V B M) :=
    Submodule.coe_sub (twoCocycle rep) _ _
  constructor
  · rintro ⟨φ, hφ⟩
    have hφ' : twoCochainAct α β f.1 - f.1 = d12 rep φ := by
      have hv := congrArg (fun g : twoCocycle rep ↦ (g : TwoCochain R A V B M)) hφ
      rwa [hcoe, coe_twoCocycleAct, coe_d12Cocycle] at hv
    refine ⟨φ.1.comp α.toLieEquiv.toLinearEquiv.toLinearMap,
      φ.2.comp α.toLinearEquiv.toLinearMap, fun x y ↦ ?_, fun x v ↦ ?_, fun v ↦ ?_,
      h.1, h.2.1, h.2.2⟩
    · have hxy := congrArg (fun g : TwoCochain R A V B M ↦
          g.1 (α.toLieEquiv x) (α.toLieEquiv y)) hφ'
      rw [Prod.fst_sub] at hxy
      have hxy' : (twoCochainAct α β f.1).1 (α.toLieEquiv x) (α.toLieEquiv y) -
          f.1.1 (α.toLieEquiv x) (α.toLieEquiv y) =
          (d12 rep φ).1 (α.toLieEquiv x) (α.toLieEquiv y) := by
        rw [← hxy]; rfl
      simpa [LieEquiv.map_lie] using hxy'
    · have hxv := congrArg (fun g : TwoCochain R A V B M ↦
          g.2.1 (α.toLieEquiv x) (α.toLinearEquiv v)) hφ'
      rw [Prod.snd_sub, Prod.fst_sub, LinearMap.sub_apply, LinearMap.sub_apply,
        twoCochainAct_snd_fst_apply, LieEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
        d12_snd_fst_apply] at hxv
      simp only [LinearMap.comp_apply, LieEquiv.coe_toLinearEquiv, LinearEquiv.coe_toLinearMap,
        α.map_lie_mod x v]
      rw [hxv]; abel
    · have hv := congrArg (fun g : TwoCochain R A V B M ↦ g.2.2 (α.toLinearEquiv v)) hφ'
      rw [Prod.snd_sub, Prod.snd_sub, LinearMap.sub_apply, twoCochainAct_snd_snd_apply,
        LinearEquiv.symm_apply_apply, d12_snd_snd_apply, α.map_op] at hv
      simp only [LinearMap.comp_apply, LieEquiv.coe_toLinearEquiv, LinearEquiv.coe_toLinearMap]
      rw [hv]; abel
  · rintro ⟨ζ, η, h1, h2, h3, _, _, _⟩
    refine ⟨(ζ.comp α.toLieEquiv.symm.toLinearEquiv.toLinearMap,
      η.comp α.toLinearEquiv.symm.toLinearMap), Subtype.ext ?_⟩
    change ((twoCocycleAct α β h f - f : twoCocycle rep) : TwoCochain R A V B M) =
      (d12Cocycle rep _ : TwoCochain R A V B M)
    rw [hcoe, coe_twoCocycleAct, coe_d12Cocycle]
    refine Prod.ext (Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_))
      (Prod.ext (LinearMap.ext fun x ↦ LinearMap.ext fun v ↦ ?_) (LinearMap.ext fun v ↦ ?_))
    · rw [Prod.fst_sub]
      change (twoCochainAct α β f.1).1 x y - f.1.1 x y = (d12 rep _).1 x y
      simpa [LieEquiv.map_lie] using h1 (α.toLieEquiv.symm x) (α.toLieEquiv.symm y)
    · rw [Prod.snd_sub, Prod.fst_sub, LinearMap.sub_apply, LinearMap.sub_apply,
        twoCochainAct_snd_fst_apply, d12_snd_fst_apply]
      have hxv := h2 (α.toLieEquiv.symm x) (α.toLinearEquiv.symm v)
      simp only [LieEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hxv
      simp only [LinearMap.comp_apply, LieEquiv.coe_toLinearEquiv, LinearEquiv.coe_toLinearMap,
        equiv_symm_map_lie_mod α x v]
      rw [hxv]; abel
    · rw [Prod.snd_sub, Prod.snd_sub, LinearMap.sub_apply, twoCochainAct_snd_snd_apply,
        d12_snd_snd_apply]
      have hv := h3 (α.toLinearEquiv.symm v)
      simp only [LinearEquiv.apply_symm_apply] at hv
      simp only [LinearMap.comp_apply, LieEquiv.coe_toLinearEquiv, LinearEquiv.coe_toLinearMap,
        equiv_symm_map_op α v]
      rw [hv]; abel

section AbelianTarget

attribute [local instance 100] LieRing.ofAssociativeRing

variable [IsLieAbelian B] [LieModule.IsTrivial B M]

/-- Equivalence between `IsInducibleCondition` and `IsAbelianInducibleCondition` for abelian
targets `(B, M, S)`. -/
theorem isInducibleCondition_abelian_iff (c : NonAbelianTwoCocycle T S) (α : Equiv T T)
    (β : Equiv S S) (ζ : A →ₗ[R] B) (η : V →ₗ[R] M) :
    IsInducibleCondition c α β ζ η ↔
      IsAbelianInducibleCondition c.toRep c.toTwoCochain α β ζ η := by
  rw [isInducibleCondition_def, isAbelianInducibleCondition_def]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun x y ↦ by simpa [trivial_lie_zero] using h1 x y, fun x v ↦ ?_,
      fun v ↦ by simpa using h6 v,
      fun x a ↦ sub_eq_zero.mp (by simpa [trivial_lie_zero] using h2 x a),
      fun x m ↦ sub_eq_zero.mp (by simpa [trivial_lie_zero] using h3 x m),
      fun v a ↦ sub_eq_zero.mp (by simpa [trivial_lie_zero] using h4 v a)⟩
    have hxv := h5 x v
    simp only [trivial_lie_zero, zero_sub] at hxv
    simp only [NonAbelianTwoCocycle.toTwoCochain_snd_fst, NonAbelianTwoCocycle.toRep_rhoM,
      NonAbelianTwoCocycle.toRep_mu]
    rw [hxv]; abel
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun x y ↦ by simpa [trivial_lie_zero] using h1 x y,
      fun x a ↦ by simpa [trivial_lie_zero] using sub_eq_zero.mpr (h4 x a),
      fun x m ↦ by simpa [trivial_lie_zero] using sub_eq_zero.mpr (h5 x m),
      fun v a ↦ by simpa [trivial_lie_zero] using sub_eq_zero.mpr (h6 v a),
      fun x v ↦ ?_, fun v ↦ by simpa using h3 v⟩
    have hxv := h2 x v
    simp only [NonAbelianTwoCocycle.toTwoCochain_snd_fst, NonAbelianTwoCocycle.toRep_rhoM,
      NonAbelianTwoCocycle.toRep_mu] at hxv
    simp only [trivial_lie_zero, zero_sub]
    rw [hxv]; abel

/-- Characterization of inducible automorphism pairs `(α, β)` for an abelian extension `E` and
section `sec` via `IsAbelianInducibleCondition`. -/
theorem isInduciblePair_abelian_iff [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (α : Equiv T T) (β : Equiv S S) :
    IsInduciblePair E α β ↔
      ∃ (ζ : A →ₗ[R] B) (η : V →ₗ[R] M),
        IsAbelianInducibleCondition (cocycleOfSection E sec).toRep
          (cocycleOfSection E sec).toTwoCochain α β ζ η := by
  rw [isInduciblePair_iff E sec α β]
  exact ⟨fun ⟨ζ, η, h⟩ ↦ ⟨ζ, η, (isInducibleCondition_abelian_iff _ α β ζ η).mp h⟩,
    fun ⟨ζ, η, h⟩ ↦ ⟨ζ, η, (isInducibleCondition_abelian_iff _ α β ζ η).mpr h⟩⟩

theorem NonAbelianTwoCocycle.act_toRep_eq (c : NonAbelianTwoCocycle T S)
    {α : LieAlgebra.RelRotaBaxter.Equiv T T} {β : LieAlgebra.RelRotaBaxter.Equiv S S}
    (h : (α, β) ∈ compatibleAutPairs c.toRep) :
    (c.act α β).toRep = c.toRep := by
  refine Rep.ext (LieHom.ext fun x ↦ LinearMap.ext fun a ↦ ?_)
    (LieHom.ext fun x ↦ LinearMap.ext fun m ↦ ?_)
    (LinearMap.ext fun v ↦ LinearMap.ext fun a ↦ ?_)
  · simpa using (compatibleAutPairs_rhoB_inv h x (β.toLieEquiv.symm a)).symm
  · simpa using (compatibleAutPairs_rhoM_inv h x (β.toLinearEquiv.symm m)).symm
  · simpa using (compatibleAutPairs_mu_inv h v (β.toLieEquiv.symm a)).symm

omit [IsLieAbelian B] [LieModule.IsTrivial B M] in
@[simp]
theorem toTwoCochain_act_eq (c : NonAbelianTwoCocycle T S) (α : Equiv T T) (β : Equiv S S) :
    (c.act α β).toTwoCochain = twoCochainAct α β c.toTwoCochain :=
  Prod.ext (Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp))
    (Prod.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp)
      (LinearMap.ext fun _ ↦ by simp))

theorem toTwoCocycle_act_eq [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    (c : NonAbelianTwoCocycle T S) {α : Equiv T T} {β : Equiv S S}
    (h : (α, β) ∈ compatibleAutPairs c.toRep) :
    ((c.act α β).toTwoCocycle : TwoCochain R A V B M) =
      (twoCocycleAct α β h c.toTwoCocycle : TwoCochain R A V B M) := by
  rw [NonAbelianTwoCocycle.coe_toTwoCocycle, coe_twoCocycleAct,
    NonAbelianTwoCocycle.coe_toTwoCocycle, toTwoCochain_act_eq]

theorem NonAbelianTwoCocycle.ofTwoCocycle_twoCocycleAct [LieModule R A V]
    [LieModule.IsRelRotaBaxterOp T] {rep : Rep T S}
    {α : LieAlgebra.RelRotaBaxter.Equiv T T} {β : LieAlgebra.RelRotaBaxter.Equiv S S}
    (h : (α, β) ∈ compatibleAutPairs rep) (f : twoCocycle rep) :
    NonAbelianTwoCocycle.ofTwoCocycle rep (twoCocycleAct α β h f) =
      (NonAbelianTwoCocycle.ofTwoCocycle rep f).act α β := by
  ext x y
  · simp
  · simp
  · simp
  · simpa using compatibleAutPairs_mu_inv h x (β.toLieEquiv.symm y)
  · simpa using compatibleAutPairs_rhoB_inv h x (β.toLieEquiv.symm y)
  · simpa using compatibleAutPairs_rhoM_inv h x (β.toLinearEquiv.symm y)

/-- A compatible pair `(α, β) ∈ compatibleAutPairs (cocycleOfSection E sec).toRep` is
inducible with respect to an abelian extension `E` and section `sec` iff `twoCocycleAct α β h`
preserves the cohomology class of `(cocycleOfSection E sec).toTwoCocycle`. -/
theorem isInduciblePair_compatible_iff [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    {α : Equiv T T} {β : Equiv S S}
    (h : (α, β) ∈ compatibleAutPairs (cocycleOfSection E sec).toRep) :
    IsInduciblePair E α β ↔
      secondCohomologyMk (cocycleOfSection E sec).toRep
          (twoCocycleAct α β h (cocycleOfSection E sec).toTwoCocycle) =
        secondCohomologyMk (cocycleOfSection E sec).toRep
          (cocycleOfSection E sec).toTwoCocycle := by
  rw [isInduciblePair_abelian_iff E sec α β, secondCohomologyMk_twoCocycleAct_eq_iff h,
    NonAbelianTwoCocycle.coe_toTwoCocycle]

end AbelianTarget

end AbelianSpecialization

end Papers.arxiv_2404_02752
