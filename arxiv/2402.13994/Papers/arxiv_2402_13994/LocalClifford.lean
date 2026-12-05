module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milo Moses, Jacek Horecki, Konrad Deka, Jan
   Tulowiecki, "Clifford circuits over non-cyclic abelian groups", arXiv:2402.13994,
   https://arxiv.org/abs/2402.13994. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2402_13994.AutDecomposition
public import Papers.arxiv_2402_13994.Defs
public import Papers.arxiv_2402_13994.Gates
public import Papers.arxiv_2402_13994.SymplecticAction

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_13994.GeneratingSet
import Papers.arxiv_2402_13994.PauliClifford

/-!
# Local Multi-Qudit Clifford Gates and Lower Bound for Theorem `main-theorem-2`

This module defines one-qudit Clifford gates and two-qudit automorphism gates on $G^n$, proves
their basic algebraic and Clifford-membership properties, and establishes a Case-1 disproof of the
literal linear-in-$n$ gate-count bound $O(\mathrm{polylog}|G| \cdot n)$ in Theorem
`main-theorem-2` (`main.tex:376`).

## Main definitions

- `oneQuditUnitary`: lift of a single-qudit unitary $U$ to wire $j$ of $\\mathbb{C}[G^n]$.
- `OneOrTwoQuditGate`: one-qudit Clifford gates and two-qudit automorphism gates on $G^n$.
- `evalOneOrTwoGate`, `evalOneOrTwoCircuit`.

## Main results

- `oneQuditUnitary_mem_cliffordGroup`: every one-qudit Clifford gate lies in $\\mathrm{Cliff}(G^n)$.
- `main_theorem_2_linear_bound_counterexample`: on $G = \\mathbb{Z}_2$, no linear-in-$n$ bound
  $C n$ suffices to decompose $\\mathrm{Cliff}(\\mathbb{Z}_2^n)$ into one-qudit Cliffords and
  two-qudit automorphisms.

## References

- Milo Moses, Jacek Horecki, Konrad Deka, and Jan Tułowiecki,
  *Clifford circuits over non-cyclic abelian groups*, `arXiv:2402.13994`, Section 3.
-/

public section

namespace Papers.arxiv_2402_13994

open Cslib.Quantum

/-! ### One-qudit Clifford and two-qudit automorphism gates on $G^n$ -/

/-- Lift a unitary operator $U \in \mathrm{U}(\mathbb{C}[G])$ to wire $j \in \mathrm{Fin}\,n$ of
$\mathbb{C}[G^n]$. -/
private noncomputable def oneQuditLIE {G : Type*} [Fintype G] {n : ℕ}
    (j : Fin n) (U : UnitaryOp G) :
    EuclideanSpace ℂ (Fin n → G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → G) where
  toFun ψ := WithLp.toLp 2 (fun x ↦
    ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
      (WithLp.toLp 2 (fun g ↦ ψ.ofLp (Function.update x j g)))).ofLp (x j))
  map_add' ψ₁ ψ₂ := by
    ext x
    change ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
      (WithLp.toLp 2 (fun g ↦ ψ₁.ofLp (Function.update x j g)) +
        WithLp.toLp 2 (fun g ↦ ψ₂.ofLp (Function.update x j g)))).ofLp (x j) = _
    rw [map_add]; rfl
  map_smul' c ψ := by
    ext x
    change ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
      (c • WithLp.toLp 2 (fun g ↦ ψ.ofLp (Function.update x j g)))).ofLp (x j) = _
    rw [map_smul]; rfl
  invFun ψ := WithLp.toLp 2 (fun x ↦
    (((U⁻¹ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
      (WithLp.toLp 2 (fun g ↦ ψ.ofLp (Function.update x j g)))).ofLp (x j))
  left_inv ψ := by
    ext x
    have hslice : WithLp.toLp 2 (fun g ↦
        ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
          (WithLp.toLp 2 (fun g' ↦
            ψ.ofLp (Function.update (Function.update x j g) j g')))).ofLp
          (Function.update x j g j)) =
        (U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
          (WithLp.toLp 2 (fun g' ↦ ψ.ofLp (Function.update x j g'))) := by
      ext g
      simp only [Function.update_idem, Function.update_self]
    change (((U⁻¹ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
      (WithLp.toLp 2 (fun g ↦ ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
        (WithLp.toLp 2 (fun g' ↦ ψ.ofLp (Function.update (Function.update x j g) j g')))).ofLp
        (Function.update x j g j)))).ofLp (x j) = ψ.ofLp x
    rw [hslice, ← unitaryOp_mul_apply, inv_mul_cancel, unitaryOp_one_apply]
    simp
  right_inv ψ := by
    ext x
    have hslice : WithLp.toLp 2 (fun g ↦
        (((U⁻¹ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
          (WithLp.toLp 2 (fun g' ↦
            ψ.ofLp (Function.update (Function.update x j g) j g')))).ofLp
          (Function.update x j g j)) =
        ((U⁻¹ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
          (WithLp.toLp 2 (fun g' ↦ ψ.ofLp (Function.update x j g'))) := by
      ext g
      simp only [Function.update_idem, Function.update_self]
    change ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
      (WithLp.toLp 2 (fun g ↦ (((U⁻¹ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
        (WithLp.toLp 2 (fun g' ↦ ψ.ofLp (Function.update (Function.update x j g) j g')))).ofLp
        (Function.update x j g j)))).ofLp (x j) = ψ.ofLp x
    rw [hslice, ← unitaryOp_mul_apply, mul_inv_cancel, unitaryOp_one_apply]
    simp
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    let e : (Fin n → G) ≃ G × ({ r : Fin n // r ≠ j } → G) :=
      { toFun := fun x ↦ (x j, fun r ↦ x r.1)
        invFun := fun p r ↦ if h : r = j then p.1 else p.2 ⟨r, h⟩
        left_inv := fun x ↦ by ext r; by_cases h : r = j <;> simp [h]
        right_inv := fun ⟨g, y⟩ ↦ by
          apply Prod.ext
          · simp
          · ext ⟨r, hr⟩; simp [hr] }
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl),
      ← Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hnorm := Unitary.norm_map U (WithLp.toLp 2 (fun g ↦ ψ.ofLp (e.symm (g, y))))
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hnorm
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    refine Eq.trans ?_ hsq
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    congr 2
    have hupd : ∀ g' : G, Function.update (e.symm (g, y)) j g' = e.symm (g', y) := fun g' ↦ by
      ext r; by_cases hr : r = j <;> simp [e, hr]
    have hgj : e.symm (g, y) j = g := by simp [e]
    change ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
      (WithLp.toLp 2 (fun g' ↦ ψ.ofLp (Function.update (e.symm (g, y)) j g')))).ofLp
        (e.symm (g, y) j) = _
    simp only [hupd, hgj]

/-- One-qudit unitary operator $U^{(j)}$ acting as $U$ on wire $j$ of $\mathbb{C}[G^n]$ and as
the identity on all other wires. -/
public noncomputable def oneQuditUnitary {G : Type*} [Fintype G] {n : ℕ}
    (j : Fin n) (U : UnitaryOp G) : UnitaryOp (Fin n → G) :=
  mkUnitary (oneQuditLIE j U)

/-- Action of `oneQuditUnitary j U` on a computational basis state `ket x`. -/
public theorem oneQuditUnitary_ket {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    (j : Fin n) (U : UnitaryOp G) (x : Fin n → G) :
    ((oneQuditUnitary j U : UnitaryOp (Fin n → G)) :
      EuclideanSpace ℂ (Fin n → G) →L[ℂ] EuclideanSpace ℂ (Fin n → G)) (ket x) =
      ∑ g : G, (((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (x j))).ofLp g) •
        ket (Function.update x j g) := by
  ext y
  rw [oneQuditUnitary, mkUnitary_apply]
  have hsum : (∑ g : G, (((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (x j))).ofLp g) •
      ket (Function.update x j g)).ofLp y =
      ∑ g : G, (((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (x j))).ofLp g) *
        (ket (Function.update x j g)).ofLp y := by simp
  rw [hsum]
  by_cases hother : ∀ r : Fin n, r ≠ j → y r = x r
  · have hslice : WithLp.toLp 2 (fun g ↦ (ket x).ofLp (Function.update y j g)) = ket (x j) := by
      ext g
      simp only [ket_apply]
      by_cases hgx : g = x j
      · subst hgx
        have heq : Function.update y j (x j) = x := by
          ext r; by_cases hr : r = j
          · subst hr; simp
          · simp [hr, hother r hr]
        simp [heq]
      · have hne : Function.update y j g ≠ x := fun h ↦ hgx (by simpa using congrFun h j)
        simp [hgx, hne]
    change ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
      (WithLp.toLp 2 (fun g ↦ (ket x).ofLp (Function.update y j g)))).ofLp (y j) = _
    rw [hslice, Finset.sum_eq_single (y j)]
    · have heq : Function.update x j (y j) = y := by
        ext r; by_cases hr : r = j
        · subst hr; simp
        · simp [hr, (hother r hr).symm]
      simp [heq, ket_apply]
    · intro g _ hg
      have hne : y ≠ Function.update x j g := fun h ↦ hg (by simpa using (congrFun h j).symm)
      simp [ket_apply, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · push Not at hother
    obtain ⟨r₀, hr₀j, hr₀ne⟩ := hother
    have hslice : WithLp.toLp 2 (fun g ↦ (ket x).ofLp (Function.update y j g)) = 0 := by
      ext g
      have hne : Function.update y j g ≠ x := fun h ↦
        hr₀ne (by simpa [hr₀j] using congrFun h r₀)
      simp [ket_apply, hne]
    change ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
      (WithLp.toLp 2 (fun g ↦ (ket x).ofLp (Function.update y j g)))).ofLp (y j) = _
    rw [hslice, map_zero]
    symm
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    have hne : y ≠ Function.update x j g := fun h ↦
      hr₀ne (by simpa [hr₀j] using congrFun h r₀)
    simp [ket_apply, hne]

public theorem oneQuditUnitary_mul {G : Type*} [Fintype G] {n : ℕ}
    (j : Fin n) (U V : UnitaryOp G) :
    oneQuditUnitary j (U * V) = oneQuditUnitary j U * oneQuditUnitary j V := by
  classical
  apply unitaryOp_ext_ket; intro x
  rw [unitaryOp_mul_apply, oneQuditUnitary_ket, oneQuditUnitary_ket, map_sum]
  have hterm : ∀ g : G,
      ((oneQuditUnitary j U : UnitaryOp (Fin n → G)) :
        EuclideanSpace ℂ (Fin n → G) →L[ℂ] EuclideanSpace ℂ (Fin n → G))
        ((((V : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (x j))).ofLp g) •
          ket (Function.update x j g)) =
      ∑ h : G, ((((V : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (x j))).ofLp g) *
        (((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g)).ofLp h)) •
          ket (Function.update x j h) := fun g ↦ by
    rw [map_smul, oneQuditUnitary_ket, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp [smul_smul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [unitaryOp_mul_apply,
    ← sum_smul_ket ((V : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (x j))),
    map_sum]
  simp [map_smul]

public theorem oneQuditUnitary_one {G : Type*} [Fintype G] {n : ℕ} (j : Fin n) :
    oneQuditUnitary j (1 : UnitaryOp G) = 1 := by
  classical
  apply unitaryOp_ext_ket; intro x
  rw [oneQuditUnitary_ket, unitaryOp_one_apply, unitaryOp_one_apply, Finset.sum_eq_single (x j)]
  · simp [ket_apply]
  · intro g _ hg; simp [ket_apply, hg]
  · intro hm; exact absurd (Finset.mem_univ _) hm

public theorem oneQuditUnitary_inv {G : Type*} [Fintype G] {n : ℕ} (j : Fin n) (U : UnitaryOp G) :
    oneQuditUnitary j U⁻¹ = (oneQuditUnitary j U)⁻¹ := by
  symm
  exact inv_eq_of_mul_eq_one_right
    (by rw [← oneQuditUnitary_mul, mul_inv_cancel, oneQuditUnitary_one])

private theorem oneQuditUnitary_comm {G : Type*} [Fintype G] {n : ℕ}
    {j k : Fin n} (hjk : j ≠ k) (U V : UnitaryOp G) :
    oneQuditUnitary j U * oneQuditUnitary k V = oneQuditUnitary k V * oneQuditUnitary j U := by
  classical
  apply unitaryOp_ext_ket; intro x
  rw [unitaryOp_mul_apply, unitaryOp_mul_apply, oneQuditUnitary_ket, oneQuditUnitary_ket,
    map_sum, map_sum]
  have h1 : ∀ g : G,
      ((oneQuditUnitary j U : UnitaryOp (Fin n → G)) :
        EuclideanSpace ℂ (Fin n → G) →L[ℂ] EuclideanSpace ℂ (Fin n → G))
        ((((V : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (x k))).ofLp g) •
          ket (Function.update x k g)) =
      ∑ a : G, ((((V : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (x k))).ofLp g) *
        (((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (x j))).ofLp a)) •
          ket (Function.update (Function.update x k g) j a) := fun g ↦ by
    rw [map_smul, oneQuditUnitary_ket, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [Function.update_of_ne hjk, smul_smul]
  have h2 : ∀ a : G,
      ((oneQuditUnitary k V : UnitaryOp (Fin n → G)) :
        EuclideanSpace ℂ (Fin n → G) →L[ℂ] EuclideanSpace ℂ (Fin n → G))
        ((((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (x j))).ofLp a) •
          ket (Function.update x j a)) =
      ∑ g : G, ((((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (x j))).ofLp a) *
        (((V : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (x k))).ofLp g)) •
          ket (Function.update (Function.update x j a) k g) := fun a ↦ by
    rw [map_smul, oneQuditUnitary_ket, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [Function.update_of_ne hjk.symm, smul_smul]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  rw [mul_comm, Function.update_comm hjk.symm]

public theorem oneQuditUnitary_autGate {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (j : Fin n) (α : G ≃* G) :
    oneQuditUnitary j (autGate α) = autGate (evalLocalAutStep (.oneQudit j α)) := by
  classical
  apply unitaryOp_ext_ket; intro x
  rw [oneQuditUnitary_ket, autGate_ket, Finset.sum_eq_single (α (x j))]
  · simp only [ket_apply, ↓reduceIte, one_smul, autGate_ket]
    congr 1; ext r; by_cases hr : r = j <;> simp [hr]
  · intro g _ hg; simp [ket_apply, hg]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem oneQuditUnitary_diagPhaseGate {G : Type*} [Fintype G] {n : ℕ}
    (j : Fin n) (f : G → Circle) :
    oneQuditUnitary j (diagPhaseGate f) = diagPhaseGate (fun x : Fin n → G ↦ f (x j)) := by
  classical
  apply unitaryOp_ext_ket; intro x
  rw [oneQuditUnitary_ket, diagPhaseGate_ket, Finset.sum_eq_single (x j)]
  · simp [diagPhaseGate_ket, ket_apply]
  · intro g _ hg; simp [ket_apply, hg]
  · intro hm; exact absurd (Finset.mem_univ _) hm

public theorem oneQuditUnitary_quadPhaseGate {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (j : Fin n) (ξ : QuadraticFormG G) :
    oneQuditUnitary j (quadPhaseGate ξ) =
      quadPhaseGate (pullbackQuad (Pi.evalMonoidHom (fun _ : Fin n ↦ G) j) ξ) := by
  classical
  apply unitaryOp_ext_ket; intro x
  rw [oneQuditUnitary_ket, quadPhaseGate_ket, Finset.sum_eq_single (x j)]
  · simp [pullbackQuad_apply, ket_apply]
  · intro g _ hg; simp [ket_apply, hg]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Linear isometry equivalence induced by a bijection `e : α ≃ β` of finite basis types. -/
private noncomputable def equivLIE {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β where
  toFun ψ := WithLp.toLp 2 (fun b ↦ ψ.ofLp (e.symm b))
  map_add' _ _ := by ext b; rfl
  map_smul' _ _ := by ext b; rfl
  invFun φ := WithLp.toLp 2 (fun a ↦ φ.ofLp (e a))
  left_inv ψ := by ext a; simp
  right_inv φ := by ext b; simp
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)

private theorem equivLIE_ket {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (a : α) : equivLIE e (ket a) = ket (e a) := by
  ext b
  change (ket a).ofLp (e.symm b) = (ket (e a)).ofLp b
  simp only [ket_apply]
  by_cases h : b = e a
  · subst h; simp
  · have h' : e.symm b ≠ a := fun h0 ↦ h (by rw [← h0, e.apply_symm_apply])
    simp [h, h']

/-- Every one-qudit Clifford operator `oneQuditUnitary j U` belongs to `cliffordGroup (Fin n → G)`.
-/
public theorem oneQuditUnitary_mem_cliffordGroup {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (j : Fin n) {U : UnitaryOp G} (hU : U ∈ cliffordGroup G) :
    oneQuditUnitary j U ∈ cliffordGroup (Fin n → G) := by
  let e : (Fin n → G) ≃* G × ({ r : Fin n // r ≠ j } → G) :=
    { toFun := fun x ↦ (x j, fun r ↦ x r.1)
      invFun := fun p r ↦ if h : r = j then p.1 else p.2 ⟨r, h⟩
      left_inv := fun x ↦ by ext r; by_cases h : r = j <;> simp [h]
      right_inv := fun ⟨g, y⟩ ↦ by
        apply Prod.ext
        · simp
        · ext ⟨r, hr⟩; simp [hr]
      map_mul' := fun _ _ ↦ rfl }
  have hmem_prod : tensorOp U (1 : UnitaryOp ({ r : Fin n // r ≠ j } → G)) ∈
      cliffordGroup (G × ({ r : Fin n // r ≠ j } → G)) :=
    tensorOp_mem_cliffordGroup hU (cliffordGroup _).one_mem
  rw [mem_cliffordGroup_iff] at hmem_prod ⊢
  intro P hP
  obtain ⟨ω, g, χ, rfl⟩ := mem_pauliGroup_iff.mp hP
  have hP_conj : phaseOp ω * pauliX (e g) * pauliZ (charCongr e χ) ∈
      pauliGroup (G × ({ r : Fin n // r ≠ j } → G)) :=
    mem_pauliGroup_iff.mpr ⟨ω, e g, charCongr e χ, rfl⟩
  obtain ⟨ω', g', χ', hEq⟩ := mem_pauliGroup_iff.mp (hmem_prod _ hP_conj)
  rw [mem_pauliGroup_iff]
  refine ⟨ω', e.symm g', (charCongr e).symm χ', ?_⟩
  classical
  apply unitaryOp_ext_ket; intro x
  have hperm_oneQ : ∀ (V : UnitaryOp G) (ψ : EuclideanSpace ℂ (Fin n → G)),
      equivLIE e.toEquiv ((oneQuditUnitary j V : _ →L[ℂ] _) ψ) =
        (tensorOp V (1 : UnitaryOp ({ r : Fin n // r ≠ j } → G)) : _ →L[ℂ] _)
          (equivLIE e.toEquiv ψ) := by
    intro V ψ
    rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [equivLIE_ket, tensorOp_ket, unitaryOp_one_apply, oneQuditUnitary_ket, map_sum]
    ext ⟨a, b⟩
    have hsum : (∑ c : G, equivLIE e.toEquiv
        ((((V : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (y j))).ofLp c) •
          ket (Function.update y j c))).ofLp (a, b) =
        ∑ c : G, (((V : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (y j))).ofLp c) *
          (ket (e (Function.update y j c))).ofLp (a, b) := by
      simp [map_smul, equivLIE_ket]
    rw [hsum, prodState_apply, ket_apply, Finset.sum_eq_single a]
    · by_cases hb : b = (e y).2
      · subst hb
        have heq : e (Function.update y j a) = (a, (e y).2) := by
          apply Prod.ext
          · simp [e]
          · ext ⟨r, hr⟩; simp [e, hr]
        simp [heq, ket_apply, e]
      · have hne : (a, b) ≠ e (Function.update y j a) := by
          intro h
          have h2 := congrArg Prod.snd h
          have heq2 : (e (Function.update y j a)).2 = (e y).2 := by
            ext ⟨r, hr⟩; simp [e, hr]
          exact hb (h2.trans heq2)
        simp [ket_apply, hne, hb]
    · intro c _ hc
      have hne : (a, b) ≠ e (Function.update y j c) := fun h ↦
        hc (by simpa [e] using (congrArg Prod.fst h).symm)
      simp [ket_apply, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hperm_pauli : ∀ (ω₀ : Circle) (h : Fin n → G) (η : Char (Fin n → G))
      (ψ : EuclideanSpace ℂ (Fin n → G)),
      equivLIE e.toEquiv
        (((phaseOp ω₀ * pauliX h * pauliZ η : UnitaryOp (Fin n → G)) : _ →L[ℂ] _) ψ) =
        ((phaseOp ω₀ * pauliX (e h) * pauliZ (charCongr e η) :
          UnitaryOp (G × ({ r : Fin n // r ≠ j } → G))) : _ →L[ℂ] _) (equivLIE e.toEquiv ψ) := by
    intro ω₀ h η ψ
    rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul, map_smul, map_smul, map_smul]
    congr 1
    have hmul : e.toEquiv (h * y) = e h * e.toEquiv y := map_mul e h y
    have hsym : e.symm (e.toEquiv y) = y := e.symm_apply_apply y
    simp only [unitaryOp_mul_apply, pauliZ_ket, pauliX_ket, phaseOp_apply, map_smul, equivLIE_ket,
      charCongr_apply, hsym, hmul]
  have hinv_t : tensorOp U⁻¹ (1 : UnitaryOp ({ r : Fin n // r ≠ j } → G)) =
      (tensorOp U (1 : UnitaryOp ({ r : Fin n // r ≠ j } → G)))⁻¹ := by
    rw [tensorOp_inv, inv_one]
  apply (equivLIE e.toEquiv).injective
  rw [unitaryOp_mul_apply, unitaryOp_mul_apply, hperm_oneQ, hperm_pauli, ← oneQuditUnitary_inv,
    hperm_oneQ, ← unitaryOp_mul_apply, ← unitaryOp_mul_apply, hinv_t, hEq, hperm_pauli]
  simp [MulEquiv.apply_symm_apply]

/-- Elementary multi-qudit gates for Theorem `main-theorem-2` (`main.tex:376-381`):
one-qudit Clifford gates and two-qudit automorphism gates on $G^n$. -/
public inductive OneOrTwoQuditGate (G : Type*) [CommGroup G] [Fintype G] (n : ℕ)
  | oneQudit (j : Fin n) (U : UnitaryOp G) (hU : U ∈ cliffordGroup G)
  | twoQuditAut (j k : Fin n) (hjk : j ≠ k) (τ : (G × G) ≃* (G × G))

/-- Evaluate a single `OneOrTwoQuditGate G n` in $\mathrm{U}(\mathbb{C}[G^n])$. -/
public noncomputable def evalOneOrTwoGate {G : Type*} [CommGroup G] [Fintype G] {n : ℕ} :
    OneOrTwoQuditGate G n → UnitaryOp (Fin n → G)
  | .oneQudit j U _ => oneQuditUnitary j U
  | .twoQuditAut j k hjk τ => autGate (evalLocalAutStep (.twoQudit j k hjk τ))


@[simp]
public theorem evalOneOrTwoGate_oneQudit {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (j : Fin n) (U : UnitaryOp G) (hU : U ∈ cliffordGroup G) :
    evalOneOrTwoGate (.oneQudit j U hU) = oneQuditUnitary j U := by
  rfl

@[simp]
public theorem evalOneOrTwoGate_twoQuditAut {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (j k : Fin n) (hjk : j ≠ k) (τ : (G × G) ≃* (G × G)) :
    evalOneOrTwoGate (.twoQuditAut j k hjk τ) =
      autGate (evalLocalAutStep (.twoQudit j k hjk τ)) := by
  rfl

/-- Every `OneOrTwoQuditGate` evaluates to a Clifford operator on $G^n$. -/
public theorem evalOneOrTwoGate_mem_cliffordGroup {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (g : OneOrTwoQuditGate G n) :
    evalOneOrTwoGate g ∈ cliffordGroup (Fin n → G) := by
  cases g with
  | oneQudit j U hU => exact oneQuditUnitary_mem_cliffordGroup j hU
  | twoQuditAut j k hjk τ => exact autGate_mem_cliffordGroup _

/-- Evaluate a list of `OneOrTwoQuditGate G n` as their unitary product. -/
public noncomputable def evalOneOrTwoCircuit {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (L : List (OneOrTwoQuditGate G n)) : UnitaryOp (Fin n → G) :=
  (L.map evalOneOrTwoGate).prod

@[simp]
public theorem evalOneOrTwoCircuit_nil {G : Type*} [CommGroup G] [Fintype G] {n : ℕ} :
    evalOneOrTwoCircuit ([] : List (OneOrTwoQuditGate G n)) = 1 := by
  rfl

@[simp]
public theorem evalOneOrTwoCircuit_cons {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (g : OneOrTwoQuditGate G n) (L : List (OneOrTwoQuditGate G n)) :
    evalOneOrTwoCircuit (g :: L) = evalOneOrTwoGate g * evalOneOrTwoCircuit L := by
  rfl

@[simp]
public theorem evalOneOrTwoCircuit_append {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (L₁ L₂ : List (OneOrTwoQuditGate G n)) :
    evalOneOrTwoCircuit (L₁ ++ L₂) = evalOneOrTwoCircuit L₁ * evalOneOrTwoCircuit L₂ := by
  simp [evalOneOrTwoCircuit]

public theorem evalOneOrTwoCircuit_mem_cliffordGroup {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (L : List (OneOrTwoQuditGate G n)) :
    evalOneOrTwoCircuit L ∈ cliffordGroup (Fin n → G) := by
  induction L with
  | nil => exact (cliffordGroup _).one_mem
  | cons g rest ih =>
    exact (cliffordGroup _).mul_mem (evalOneOrTwoGate_mem_cliffordGroup g) ih

/-! ### Case-1 disproof of the linear-in-$n$ bound in Theorem `main-theorem-2` (`main.tex:376`) -/

/-- Auxiliary: `(-1 : ℂˣ)` raised to a `ZMod 2` bit. -/
private def signBit (a : ZMod 2) : ℂˣ := if a = 0 then 1 else -1

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private theorem signBit_add (a b : ZMod 2) : signBit (a + b) = signBit a * signBit b := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [signBit, h10, h11]

private theorem signBit_inv (a : ZMod 2) : (signBit a)⁻¹ = signBit a := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> simp [signBit, h10]

private theorem signBit_injective : Function.Injective signBit := by
  intro a b h
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rfl
  · exfalso
    simp only [signBit, ↓reduceIte, h10] at h
    have h' := congrArg Units.val h
    norm_num at h'
  · exfalso
    simp only [signBit, ↓reduceIte, h10] at h
    have h' := congrArg Units.val h
    norm_num at h'
  · rfl

/-- Quadratic form on $\mathbb{Z}_2^n$ indexed by a strict upper-triangular binary matrix
$M : \{ (i, j) \mid i < j \} \to \mathbb{Z}_2$, mapping $x \mapsto \prod_{i < j}
(-1)^{M_{ij} x_i x_j}$. -/
private def upperTriQuad {n : ℕ} (M : { p : Fin n × Fin n // p.1 < p.2 } → ZMod 2) :
    QuadraticFormG (Fin n → Multiplicative (ZMod 2)) where
  toFun x := signBit (∑ p : { p : Fin n × Fin n // p.1 < p.2 },
    M p * Multiplicative.toAdd (x p.1.1) * Multiplicative.toAdd (x p.1.2))
  bichar_mul_left' x y z := by
    simp only [signBit_inv, ← signBit_add]
    congr 1
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hsub : ∀ a b : ZMod 2, a = b ↔ a + b = 0 := fun a b ↦ by
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
        simp [h10, h11]
    rw [hsub]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    simp only [Pi.mul_apply, toAdd_mul]
    generalize M p = m
    generalize Multiplicative.toAdd (x p.1.1) = x1
    generalize Multiplicative.toAdd (x p.1.2) = x2
    generalize Multiplicative.toAdd (y p.1.1) = y1
    generalize Multiplicative.toAdd (y p.1.2) = y2
    generalize Multiplicative.toAdd (z p.1.1) = z1
    generalize Multiplicative.toAdd (z p.1.2) = z2
    ring_nf
    simp only [show (2 : ZMod 2) = 0 from rfl, show (4 : ZMod 2) = 0 from rfl,
      show (6 : ZMod 2) = 0 from rfl, mul_zero, add_zero]

/-- The map $M \mapsto \text{symplectic image of } S_{\xi_M}$ is injective on strict
upper-triangular binary matrices of size $n$. -/
private theorem upperTriQuad_symplectic_injective (n : ℕ) :
    Function.Injective (fun M : { p : Fin n × Fin n // p.1 < p.2 } → ZMod 2 ↦
      cliffordToSymplectic (Fin n → Multiplicative (ZMod 2))
        ⟨quadPhaseGate (upperTriQuad M), quadPhaseGate_mem_cliffordGroup _⟩) := by
  intro M₁ M₂ hEq
  ext ⟨⟨i, j⟩, hij⟩
  let ei : Fin n → Multiplicative (ZMod 2) :=
    Function.update 1 i (Multiplicative.ofAdd (1 : ZMod 2))
  let ej : Fin n → Multiplicative (ZMod 2) :=
    Function.update 1 j (Multiplicative.ofAdd (1 : ZMod 2))
  have hpair := congrArg (fun φ : symplecticGroup (Fin n → Multiplicative (ZMod 2)) ↦
    (φ.1 (ei, 1)).2 ej) hEq
  simp only [cliffordToSymplectic_quadPhaseGate, mul_one, SymBichar.toChar_apply,
    QuadraticFormG.bichar_apply] at hpair
  have heval : ∀ M : { p : Fin n × Fin n // p.1 < p.2 } → ZMod 2,
      upperTriQuad M (ei * ej) * (upperTriQuad M ei * upperTriQuad M ej)⁻¹ =
        signBit (M ⟨(i, j), hij⟩) := by
    intro M
    change signBit _ * (signBit _ * signBit _)⁻¹ = signBit _
    simp only [signBit_inv, ← signBit_add]
    congr 1
    have hzero_i : ∀ p : { p : Fin n × Fin n // p.1 < p.2 },
        M p * Multiplicative.toAdd (ei p.1.1) * Multiplicative.toAdd (ei p.1.2) = 0 := by
      rintro ⟨⟨a, b⟩, hab⟩
      by_cases ha : a = i
      · subst ha
        have hb : b ≠ a := hab.ne'
        simp [ei, hb]
      · simp [ei, ha]
    have hzero_j : ∀ p : { p : Fin n × Fin n // p.1 < p.2 },
        M p * Multiplicative.toAdd (ej p.1.1) * Multiplicative.toAdd (ej p.1.2) = 0 := by
      rintro ⟨⟨a, b⟩, hab⟩
      by_cases ha : a = j
      · subst ha
        have hb : b ≠ a := hab.ne'
        simp [ej, hb]
      · simp [ej, ha]
    rw [Finset.sum_eq_zero (fun p _ ↦ hzero_i p), Finset.sum_eq_zero (fun p _ ↦ hzero_j p),
      add_zero, add_zero]
    rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
    · simp [ei, ej, hij.ne, hij.ne']
    · rintro ⟨⟨a, b⟩, hab⟩ _ hne
      by_cases ha : a = i
      · subst ha
        have hbj : b ≠ j := fun h ↦ hne (Subtype.ext (Prod.ext rfl h))
        have hba : b ≠ a := hab.ne'
        simp [ei, ej, hbj, hba]
      · by_cases haj : a = j
        · subst haj
          have hbi : b ≠ i := fun h ↦ by subst h; exact (lt_asymm hij hab).elim
          have hba : b ≠ a := hab.ne'
          simp [ei, ej, hbi, hba]
        · simp [ei, ej, ha, haj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [heval M₁, heval M₂] at hpair
  exact signBit_injective hpair

/-- Cardinality of strict upper-triangular pairs `{(i, j) : Fin n × Fin n | i < j}`. -/
public theorem card_strict_upper_pairs (n : ℕ) :
    Fintype.card { p : Fin n × Fin n // p.1 < p.2 } = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    let e : { p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2 } ≃
        { p : Fin m × Fin m // p.1 < p.2 } ⊕ Fin m :=
      { toFun := fun ⟨⟨a, b⟩, hab⟩ ↦
          if h : b.1 < m then
            Sum.inl ⟨(⟨a.1, lt_trans hab h⟩, ⟨b.1, h⟩), hab⟩
          else
            Sum.inr ⟨a.1, by have := b.2; have : a.1 < b.1 := hab; omega⟩
        invFun := fun s ↦ match s with
          | Sum.inl ⟨⟨a, b⟩, hab⟩ => ⟨(a.castSucc, b.castSucc), hab⟩
          | Sum.inr a => ⟨(a.castSucc, Fin.last m), by simp [Fin.lt_def, a.2]⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
          by_cases h : b.1 < m
          · simp [h]
          · have hb : b = Fin.last m := Fin.ext (by have := b.2; simp only [Fin.val_last]; omega)
            subst hb; simp
        right_inv := fun s ↦ by
          cases s with
          | inl x => rcases x with ⟨⟨a, b⟩, hab⟩; simp [b.2]
          | inr a => simp
            }
    rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin]
    have htri : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
      cases m with
      | zero => simp
      | succ k =>
        have h1 : (k + 1) * k / 2 + (k + 1) = ((k + 1) * k + 2 * (k + 1)) / 2 := by omega
        have h2 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        rw [Nat.add_sub_cancel, h1, h2]
    simpa using htri

/-- Exponential growth beat over quadratic polynomials: $2 k^2 + 6 k + 1 < 2^{k - 2}$ for all
$k \ge 20$. -/
private theorem quad_lt_two_pow_sub_two :
    ∀ k : ℕ, 20 ≤ k → 2 * k ^ 2 + 6 * k + 1 < 2 ^ (k - 2) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 2 ^ (m + 1 - 2) = 2 * 2 ^ (m - 2) := by
      have h1 : m + 1 - 2 = (m - 2) + 1 := by omega
      rw [h1, pow_succ, mul_comm]
    rw [hpow]
    nlinarith

/-- Symplectic action of a one-qudit Clifford operator `oneQuditUnitary j U` depends only on
`j` and `cliffordToSymplectic G ⟨U, hU⟩`. -/
private theorem cliffordToSymplectic_oneQuditUnitary_congr {G : Type*} [CommGroup G] [Fintype G]
    {n : ℕ} (j : Fin n) (U₁ U₂ : cliffordGroup G)
    (h : cliffordToSymplectic G U₁ = cliffordToSymplectic G U₂) :
    cliffordToSymplectic (Fin n → G)
        ⟨oneQuditUnitary j U₁.1, oneQuditUnitary_mem_cliffordGroup j U₁.2⟩ =
      cliffordToSymplectic (Fin n → G)
        ⟨oneQuditUnitary j U₂.1, oneQuditUnitary_mem_cliffordGroup j U₂.2⟩ := by
  have hker : U₁⁻¹ * U₂ ∈ (cliffordToSymplectic G).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  rw [(short_exact_pauli_clifford_symplectic G).2] at hker
  obtain ⟨⟨P, hP⟩, hP_eq⟩ := hker
  have hU2 : U₂.1 = U₁.1 * P := by
    have h1 : U₁.1⁻¹ * U₂.1 = P := (congrArg Subtype.val hP_eq.symm).trans (pauliIncl_apply ⟨P, hP⟩)
    calc U₂.1 = U₁.1 * (U₁.1⁻¹ * U₂.1) := by simp
      _ = U₁.1 * P := by rw [h1]
  have hP_one : oneQuditUnitary j P ∈ pauliGroup (Fin n → G) := by
    obtain ⟨ω, g, χ, rfl⟩ := mem_pauliGroup_iff.mp hP
    rw [mem_pauliGroup_iff]
    refine ⟨ω, Function.update 1 j g, χ.comp (Pi.evalMonoidHom (fun _ : Fin n ↦ G) j), ?_⟩
    classical
    apply unitaryOp_ext_ket; intro x
    rw [oneQuditUnitary_ket, unitaryOp_mul_apply, unitaryOp_mul_apply, pauliZ_ket, map_smul,
      pauliX_ket, map_smul, phaseOp_apply, Finset.sum_eq_single (g * x j)]
    · simp only [unitaryOp_mul_apply, pauliZ_ket, pauliX_ket, phaseOp_apply, map_smul,
        PiLp.smul_apply, smul_eq_mul, ket_apply, ↓reduceIte, mul_one, MonoidHom.comp_apply,
        Pi.evalMonoidHom_apply]
      rw [smul_smul]
      congr 2
      ext r; by_cases hr : r = j
      · subst hr; simp
      · simp [hr]
    · intro a _ ha
      simp [ket_apply, ha]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsplit : (⟨oneQuditUnitary j U₂.1, oneQuditUnitary_mem_cliffordGroup j U₂.2⟩ :
      cliffordGroup (Fin n → G)) =
      ⟨oneQuditUnitary j U₁.1, oneQuditUnitary_mem_cliffordGroup j U₁.2⟩ *
        pauliIncl (Fin n → G) ⟨oneQuditUnitary j P, hP_one⟩ := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, pauliIncl_apply]
    change oneQuditUnitary j U₂.1 = oneQuditUnitary j U₁.1 * oneQuditUnitary j P
    rw [← oneQuditUnitary_mul, hU2]
  have hP_ker : cliffordToSymplectic (Fin n → G)
      (pauliIncl (Fin n → G) ⟨oneQuditUnitary j P, hP_one⟩) = 1 := by
    rw [← MonoidHom.mem_ker, (short_exact_pauli_clifford_symplectic (Fin n → G)).2]
    exact ⟨_, rfl⟩
  rw [hsplit, map_mul, hP_ker, mul_one]

/-- Case-1 disproof of the linear-in-$n$ gate-count bound in Theorem `main-theorem-2`
(`main.tex:376`): on $G = \mathbb{Z}_2$, for every constant $C \in \mathbb{N}$ there exist
$n \in \mathbb{N}$ and $U \in \mathrm{Cliff}(\mathbb{Z}_2^n)$ that cannot be realized (even up to
global phase) by any circuit of length at most $C n$ of one-qudit Clifford gates and two-qudit
automorphism gates. -/
public theorem main_theorem_2_linear_bound_counterexample :
    ∀ C : ℕ, ∃ (n : ℕ) (U : UnitaryOp (Fin n → Multiplicative (ZMod 2))),
      U ∈ cliffordGroup (Fin n → Multiplicative (ZMod 2)) ∧
      ∀ (ω : Circle) (L : List (OneOrTwoQuditGate (Multiplicative (ZMod 2)) n)),
        L.length ≤ C * n → U ≠ phaseOp ω * evalOneOrTwoCircuit L := by
  classical
  intro C
  let G2 := Multiplicative (ZMod 2)
  let k : ℕ := 10 * C + 20
  obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, n = 2 ^ k := ⟨2 ^ k, rfl⟩
  have hk20 : 20 ≤ k := by omega
  have hn_pos : 0 < n := by rw [hn_eq]; positivity
  -- Build a finite superset `genSet` of all symplectic images of single OneOrTwoQuditGates
  let fOne : Fin n × symplecticGroup G2 → symplecticGroup (Fin n → G2) := fun p ↦
    let U := Classical.choose (cliffordToSymplectic_surjective G2 p.2)
    cliffordToSymplectic (Fin n → G2)
      ⟨oneQuditUnitary p.1 U.1, oneQuditUnitary_mem_cliffordGroup p.1 U.2⟩
  let fTwo : (Fin n × Fin n) × ((G2 × G2) ≃* (G2 × G2)) → symplecticGroup (Fin n → G2) := fun p ↦
    if h : p.1.1 ≠ p.1.2 then
      cliffordToSymplectic (Fin n → G2)
        ⟨autGate (evalLocalAutStep (.twoQudit p.1.1 p.1.2 h p.2)), autGate_mem_cliffordGroup _⟩
    else 1
  let genSet : Finset (symplecticGroup (Fin n → G2)) :=
    Finset.univ.image fOne ∪ Finset.univ.image fTwo
  have hgate_mem : ∀ g : OneOrTwoQuditGate G2 n,
      cliffordToSymplectic (Fin n → G2)
        ⟨evalOneOrTwoGate g, evalOneOrTwoGate_mem_cliffordGroup g⟩ ∈ genSet := by
    intro g
    cases g with
    | oneQudit j U hU =>
      apply Finset.mem_union_left
      rw [Finset.mem_image]
      refine ⟨(j, cliffordToSymplectic G2 ⟨U, hU⟩), Finset.mem_univ _, ?_⟩
      exact cliffordToSymplectic_oneQuditUnitary_congr j _ ⟨U, hU⟩
        (Classical.choose_spec (cliffordToSymplectic_surjective G2 _))
    | twoQuditAut j k' hjk τ =>
      apply Finset.mem_union_right
      rw [Finset.mem_image]
      refine ⟨((j, k'), τ), Finset.mem_univ _, ?_⟩
      simp [fTwo, hjk, evalOneOrTwoGate]
  -- Cardinality bound `genSet.card ≤ 48 * n^2`
  have hcard_sp2 : Fintype.card (symplecticGroup G2) ≤ 24 := by
    have hinj : Function.Injective (fun φ : symplecticGroup G2 ↦ φ.1.toEquiv) := by
      intro φ₁ φ₂ h
      apply Subtype.ext; apply MulEquiv.ext; intro x
      exact congrFun (congrArg Equiv.toFun h) x
    have hle := Fintype.card_le_of_injective _ hinj
    have hcard_perm : Fintype.card (Equiv.Perm (G2 × Char G2)) = 24 := by
      rw [Fintype.card_perm, Fintype.card_prod, card_char_eq]
      have hg2 : Fintype.card G2 = 2 := by simp [G2, ZMod.card]
      rw [hg2]; decide
    exact hcard_perm ▸ hle
  have hcard_aut2 : Fintype.card ((G2 × G2) ≃* (G2 × G2)) ≤ 24 := by
    have hinj : Function.Injective (fun τ : (G2 × G2) ≃* (G2 × G2) ↦ τ.toEquiv) := by
      intro τ₁ τ₂ h
      apply MulEquiv.ext; intro x
      exact congrFun (congrArg Equiv.toFun h) x
    have hle := Fintype.card_le_of_injective _ hinj
    have hcard_perm : Fintype.card (Equiv.Perm (G2 × G2)) = 24 := by
      rw [Fintype.card_perm, Fintype.card_prod]
      have hg2 : Fintype.card G2 = 2 := by simp [G2, ZMod.card]
      rw [hg2]; decide
    exact hcard_perm ▸ hle
  have hgen_card : genSet.card ≤ 48 * n ^ 2 := by
    have h1 : (Finset.univ.image fOne).card ≤ 24 * n := by
      calc (Finset.univ.image fOne).card ≤ Fintype.card (Fin n × symplecticGroup G2) :=
            Finset.card_image_le
        _ = n * Fintype.card (symplecticGroup G2) := by rw [Fintype.card_prod, Fintype.card_fin]
        _ ≤ n * 24 := Nat.mul_le_mul_left n hcard_sp2
        _ = 24 * n := mul_comm _ _
    have h2 : (Finset.univ.image fTwo).card ≤ 24 * n ^ 2 := by
      calc (Finset.univ.image fTwo).card ≤
            Fintype.card ((Fin n × Fin n) × ((G2 × G2) ≃* (G2 × G2))) := Finset.card_image_le
        _ = n * n * Fintype.card ((G2 × G2) ≃* (G2 × G2)) := by
            rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
        _ ≤ n * n * 24 := Nat.mul_le_mul_left _ hcard_aut2
        _ = 24 * n ^ 2 := by ring
    have h3 : genSet.card ≤ (Finset.univ.image fOne).card + (Finset.univ.image fTwo).card :=
      Finset.card_union_le _ _
    have hn_le : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
    nlinarith
  -- Finite set `reachSet` of all symplectic images of circuits of length `≤ C * n`
  let prodFin : ∀ l : ℕ, (Fin l → genSet) → symplecticGroup (Fin n → G2) :=
    fun l w ↦ (List.ofFn (fun i : Fin l ↦ (w i).1)).prod
  let reachSet : Finset (symplecticGroup (Fin n → G2)) :=
    (Finset.range (C * n + 1)).biUnion (fun l ↦ Finset.univ.image (prodFin l))
  have hcirc_mem : ∀ L : List (OneOrTwoQuditGate G2 n), L.length ≤ C * n →
      cliffordToSymplectic (Fin n → G2)
        ⟨evalOneOrTwoCircuit L, evalOneOrTwoCircuit_mem_cliffordGroup L⟩ ∈ reachSet := by
    intro L hlen
    rw [Finset.mem_biUnion]
    refine ⟨L.length, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_image]
    let w : Fin L.length → genSet := fun i ↦
      ⟨cliffordToSymplectic (Fin n → G2)
        ⟨evalOneOrTwoGate (L.get i), evalOneOrTwoGate_mem_cliffordGroup _⟩,
        hgate_mem (L.get i)⟩
    refine ⟨w, Finset.mem_univ _, ?_⟩
    have hprod_list : ∀ M : List (OneOrTwoQuditGate G2 n),
        (M.map (fun g ↦ cliffordToSymplectic (Fin n → G2)
          ⟨evalOneOrTwoGate g, evalOneOrTwoGate_mem_cliffordGroup g⟩)).prod =
        cliffordToSymplectic (Fin n → G2)
          ⟨evalOneOrTwoCircuit M, evalOneOrTwoCircuit_mem_cliffordGroup M⟩ := by
      intro M
      induction M with
      | nil =>
        change 1 = cliffordToSymplectic (Fin n → G2) 1
        exact (map_one _).symm
      | cons g rest ih =>
        rw [List.map_cons, List.prod_cons, ih, ← map_mul]
        exact congrArg (cliffordToSymplectic (Fin n → G2)) (Subtype.ext rfl)
    have hofFn : List.ofFn (fun i : Fin L.length ↦ (w i).1) =
        L.map (fun g ↦ cliffordToSymplectic (Fin n → G2)
          ⟨evalOneOrTwoGate g, evalOneOrTwoGate_mem_cliffordGroup g⟩) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [w]
    dsimp only [prodFin]
    rw [hofFn, hprod_list]
  -- Cardinality bound `reachSet.card < 2^(n * (n - 1) / 2)`
  have hreach_card : reachSet.card ≤ (C * n + 1) * (48 * n ^ 2) ^ (C * n) := by
    calc reachSet.card ≤ ∑ l ∈ Finset.range (C * n + 1), (Finset.univ.image (prodFin l)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ l ∈ Finset.range (C * n + 1), (48 * n ^ 2) ^ (C * n) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hle : l ≤ C * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          calc (Finset.univ.image (prodFin l)).card ≤ Fintype.card (Fin l → genSet) :=
                Finset.card_image_le
            _ = genSet.card ^ l := by rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
            _ ≤ (48 * n ^ 2) ^ l := Nat.pow_le_pow_left hgen_card l
            _ ≤ (48 * n ^ 2) ^ (C * n) := Nat.pow_le_pow_right (by positivity) hle
      _ = (C * n + 1) * (48 * n ^ 2) ^ (C * n) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hstrict : (C * n + 1) * (48 * n ^ 2) ^ (C * n) < 2 ^ (n * (n - 1) / 2) := by
    have h1 : C * n + 1 ≤ 2 ^ (2 * k) := by
      have hC1 : C + 1 ≤ n := by
        have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
        omega
      calc C * n + 1 ≤ (C + 1) * n := by nlinarith
        _ ≤ n * n := Nat.mul_le_mul_right n hC1
        _ = 2 ^ (2 * k) := by rw [hn_eq, ← pow_add, two_mul]
    have h2 : 48 * n ^ 2 ≤ 2 ^ (2 * k + 6) := by
      calc 48 * n ^ 2 ≤ 64 * n ^ 2 := by omega
        _ = 2 ^ 6 * (2 ^ k) ^ 2 := by rw [hn_eq]; norm_num
        _ = 2 ^ (2 * k + 6) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hpow_le : (C * n + 1) * (48 * n ^ 2) ^ (C * n) ≤
        2 ^ (2 * k + (2 * k + 6) * (C * n)) := by
      calc (C * n + 1) * (48 * n ^ 2) ^ (C * n)
          ≤ 2 ^ (2 * k) * (2 ^ (2 * k + 6)) ^ (C * n) :=
            Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 _)
        _ = 2 ^ (2 * k + (2 * k + 6) * (C * n)) := by rw [← pow_mul, ← pow_add]
    have hexp_lt : 2 * k + (2 * k + 6) * (C * n) < n * (n - 1) / 2 := by
      have hhalf : 2 ^ (k - 2) * n ≤ n * (n - 1) / 2 := by
        have hsub : 2 ^ (k - 1) ≤ n - 1 := by
          have : n = 2 * 2 ^ (k - 1) := by
            have hk1 : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hn_eq, hk1, pow_succ, mul_comm]
          have hpos' : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
          omega
        have h2mul : 2 * (2 ^ (k - 2) * n) ≤ n * (n - 1) := by
          have hk2 : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := by
            have : k - 1 = (k - 2) + 1 := by omega
            rw [this, pow_succ, mul_comm]
          calc 2 * (2 ^ (k - 2) * n) = n * (2 * 2 ^ (k - 2)) := by ring
            _ = n * 2 ^ (k - 1) := by rw [hk2]
            _ ≤ n * (n - 1) := Nat.mul_le_mul_left n hsub
        omega
      have hquad := quad_lt_two_pow_sub_two k hk20
      have h2k_le_n : 2 * k ≤ n := by
        have : 2 * k < 2 ^ (k - 2) := by omega
        have hsub_le : 2 ^ (k - 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hC_le_k : C ≤ k := by omega
      have hbd1 : 2 * k + (2 * k + 6) * (C * n) ≤ (2 * k ^ 2 + 6 * k + 1) * n := by
        have hstep : (2 * k + 6) * (C * n) ≤ (2 * k + 6) * (k * n) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n hC_le_k)
        nlinarith
      have hbd2 : (2 * k ^ 2 + 6 * k + 1) * n < 2 ^ (k - 2) * n :=
        Nat.mul_lt_mul_of_pos_right hquad hn_pos
      omega
    exact lt_of_le_of_lt hpow_le (Nat.pow_lt_pow_right (by norm_num) hexp_lt)
  -- Pigeonhole: find `M` whose symplectic image lies outside `reachSet`
  let fM : ({ p : Fin n × Fin n // p.1 < p.2 } → ZMod 2) → symplecticGroup (Fin n → G2) :=
    fun M ↦ cliffordToSymplectic (Fin n → G2)
      ⟨quadPhaseGate (upperTriQuad M), quadPhaseGate_mem_cliffordGroup _⟩
  have hcard_dom : Fintype.card ({ p : Fin n × Fin n // p.1 < p.2 } → ZMod 2) =
      2 ^ (n * (n - 1) / 2) := by
    rw [Fintype.card_fun, ZMod.card, card_strict_upper_pairs]
  have hex_M : ∃ M : { p : Fin n × Fin n // p.1 < p.2 } → ZMod 2, fM M ∉ reachSet := by
    by_contra hall
    push Not at hall
    have hsub : Finset.univ.image fM ⊆ reachSet := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨M, _, rfl⟩
      exact hall M
    have hle1 : (Finset.univ.image fM).card ≤ reachSet.card := Finset.card_le_card hsub
    have hcard_img : (Finset.univ.image fM).card = 2 ^ (n * (n - 1) / 2) := by
      rw [Finset.card_image_of_injective _ (upperTriQuad_symplectic_injective n), Finset.card_univ,
        hcard_dom]
    omega
  obtain ⟨M, hM_not⟩ := hex_M
  refine ⟨n, quadPhaseGate (upperTriQuad M), quadPhaseGate_mem_cliffordGroup _, ?_⟩
  intro ω L hlen hEq
  apply hM_not
  have hsymp : fM M = cliffordToSymplectic (Fin n → G2)
      ⟨evalOneOrTwoCircuit L, evalOneOrTwoCircuit_mem_cliffordGroup L⟩ := by
    have hphase_ker : cliffordToSymplectic (Fin n → G2)
        ⟨phaseOp ω, pauliGroup_le_cliffordGroup _ (phaseOp_mem_pauliGroup ω)⟩ = 1 := by
      have hmem : (⟨phaseOp ω, pauliGroup_le_cliffordGroup _ (phaseOp_mem_pauliGroup ω)⟩ :
          cliffordGroup (Fin n → G2)) ∈ (pauliIncl (Fin n → G2)).range :=
        ⟨⟨phaseOp ω, phaseOp_mem_pauliGroup ω⟩, Subtype.ext (pauliIncl_apply _)⟩
      rw [← (short_exact_pauli_clifford_symplectic (Fin n → G2)).2] at hmem
      exact hmem
    have hsub : (⟨quadPhaseGate (upperTriQuad M), quadPhaseGate_mem_cliffordGroup _⟩ :
        cliffordGroup (Fin n → G2)) =
        ⟨phaseOp ω, pauliGroup_le_cliffordGroup _ (phaseOp_mem_pauliGroup ω)⟩ *
        ⟨evalOneOrTwoCircuit L, evalOneOrTwoCircuit_mem_cliffordGroup L⟩ := Subtype.ext hEq
    change cliffordToSymplectic (Fin n → G2)
        ⟨quadPhaseGate (upperTriQuad M), quadPhaseGate_mem_cliffordGroup _⟩ = _
    rw [hsub, map_mul, hphase_ker, one_mul]
  rw [hsymp]
  exact hcirc_mem L hlen


end Papers.arxiv_2402_13994
