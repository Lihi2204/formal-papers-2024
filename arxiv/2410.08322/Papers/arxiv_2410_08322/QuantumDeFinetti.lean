module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krumnow, Zoltán Zimborás, Jens
   Eisert, "Extendibility of fermionic states and rigorous ground state approximations of
   interacting fermionic systems", arXiv:2410.08322 (v1), https://arxiv.org/abs/2410.08322.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2410_08322.QuantumDefs
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.FockSpace.WickContraction
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Lebesgue.GaussianBall

/-!
# Finite Quantum de Finetti Theorem for Distinguishable Particles

Formalization under standard Lean axioms of symmetric extendibility and the finite quantum
de Finetti bounds for distinguishable particles (Section 6, Eqs. `eq:sym1` and `eq:sym2` of
`arXiv:2410.08322v1`), via Chiribella's measure-and-prepare channel on the symmetric subspace,
Gaussian–spherical moments, and Carathéodory spherical designs.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

namespace Papers.arxiv_2410_08322

/-! ### 1. Symmetric Extendibility and Permutation Matrices -/

/-- A bipartite state `ω` on `S × S` is `(n, k)`-extendible for distinguishable particles if
there is a density matrix `ρ` on `(Fin n ⊕ Fin k) → S` with `twoSiteRdm ρ (inl i) (inr j) = ω`. -/
def IsDistinguishableExtendible {S : Type*} [Fintype S] (n k : ℕ)
    (ω : Matrix (S × S) (S × S) ℂ) : Prop :=
  ∃ ρ : Matrix (Fin n ⊕ Fin k → S) (Fin n ⊕ Fin k → S) ℂ,
    ρ.IsDensityMatrix ∧ ∀ (i : Fin n) (j : Fin k),
      twoSiteRdm ρ (Sum.inl i) (Sum.inr j) (by simp) = ω

/-- Characterization of `IsDistinguishableExtendible`. -/
theorem isDistinguishableExtendible_iff {S : Type*} [Fintype S] (n k : ℕ)
    (ω : Matrix (S × S) (S × S) ℂ) :
    IsDistinguishableExtendible n k ω ↔
      ∃ ρ : Matrix (Fin n ⊕ Fin k → S) (Fin n ⊕ Fin k → S) ℂ,
        ρ.IsDensityMatrix ∧ ∀ (i : Fin n) (j : Fin k),
          twoSiteRdm ρ (Sum.inl i) (Sum.inr j) (by simp) = ω := Iff.rfl

private lemma twoSiteRdm_submatrix_arrowCongr {V V' S : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] [Fintype S] (e : V' ≃ V)
    (ρ : Matrix (V → S) (V → S) ℂ) (i j : V') (hij : i ≠ j) :
    twoSiteRdm (ρ.submatrix (Equiv.arrowCongr e (Equiv.refl S))
        (Equiv.arrowCongr e (Equiv.refl S))) i j hij =
      twoSiteRdm ρ (e i) (e j) (e.injective.ne hij) := by
  ext p q; rw [twoSiteRdm_apply, twoSiteRdm_apply]
  let ec : {v : V' // v ∉ ({i, j} : Finset V')} ≃ {v : V // v ∉ ({e i, e j} : Finset V)} :=
    ⟨fun v ↦ ⟨e v.1, by simpa [e.injective.eq_iff] using v.2⟩,
     fun v ↦ ⟨e.symm v.1, fun hv ↦ v.2 <| by
       simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
       rcases hv with h | h <;> [left; right] <;> simpa using congrArg e h⟩,
     fun v ↦ Subtype.ext (e.symm_apply_apply v.1), fun v ↦ Subtype.ext (e.apply_symm_apply v.1)⟩
  refine Fintype.sum_equiv (Equiv.arrowCongr ec (Equiv.refl S)) _ _ fun ζ ↦ ?_
  have hcfg (r : S × S) :
      Equiv.arrowCongr e (Equiv.refl S) (fun v ↦ if h₁ : v = i then r.1
        else if h₂ : v = j then r.2 else ζ ⟨v, by simp [h₁, h₂]⟩) =
      fun v ↦ if h₁ : v = e i then r.1 else if h₂ : v = e j then r.2
        else Equiv.arrowCongr ec (Equiv.refl S) ζ ⟨v, by simp [h₁, h₂]⟩ := by
    funext v; simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply]
    by_cases h₁ : v = e i
    · subst h₁; simp
    · have h₁' : e.symm v ≠ i := fun h ↦ h₁ (by simpa using congrArg e h)
      by_cases h₂ : v = e j
      · subst h₂; simp [h₁, hij.symm]
      · have h₂' : e.symm v ≠ j := fun h ↦ h₂ (by simpa using congrArg e h)
        simp only [h₁, h₂, h₁', h₂', ↓reduceDIte]; rfl
  simp only [Matrix.submatrix_apply, hcfg]

/-- Swapping the two parties turns an `(n, k)`-extendible state into a `(k, n)`-extendible state
for the swapped bipartite state. -/
theorem IsDistinguishableExtendible.symm {S : Type*} [Fintype S] {n k : ℕ}
    {ω : Matrix (S × S) (S × S) ℂ} (h : IsDistinguishableExtendible n k ω) :
    IsDistinguishableExtendible k n (ω.submatrix Prod.swap Prod.swap) := by
  obtain ⟨ρ, hρ, hmarg⟩ := h
  let e := Equiv.arrowCongr (Equiv.sumComm (Fin k) (Fin n)) (Equiv.refl S)
  refine ⟨ρ.submatrix e e, (Matrix.isDensityMatrix_submatrix_equiv e).mpr hρ, fun j i ↦ ?_⟩
  rw [twoSiteRdm_submatrix_arrowCongr (Equiv.sumComm (Fin k) (Fin n)) ρ (Sum.inl j) (Sum.inr i)]
  exact (twoSiteRdm_swap_eq ρ (Sum.inl i) (Sum.inr j) (by simp)).trans (by rw [hmarg i j])

/-- Extendibility is monotone downward in both copy counts. -/
theorem IsDistinguishableExtendible.mono {S : Type*} [Fintype S] {n k n' k' : ℕ}
    (hn : n' ≤ n) (hk : k' ≤ k) {ω : Matrix (S × S) (S × S) ℂ}
    (h : IsDistinguishableExtendible n k ω) : IsDistinguishableExtendible n' k' ω := by
  obtain ⟨ρ, hρ, hmarg⟩ := h
  let emb : (Fin n' ⊕ Fin k') ↪ (Fin n ⊕ Fin k) :=
    ⟨Sum.map (Fin.castLE hn) (Fin.castLE hk), fun a b hab ↦ by
      cases a <;> cases b <;> simp_all [Fin.ext_iff]⟩
  let C : Finset (Fin n ⊕ Fin k) := Finset.univ.map emb
  let eC : (Fin n' ⊕ Fin k') ≃ C :=
    Equiv.ofBijective (fun v ↦ ⟨emb v, Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun _ _ h ↦ emb.injective (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦ by
        obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hy; exact ⟨v, rfl⟩⟩
  let eA := Equiv.arrowCongr eC (Equiv.refl S)
  refine ⟨(subsetRdm C ρ).submatrix eA eA,
    (Matrix.isDensityMatrix_submatrix_equiv eA).mpr (subsetRdm_isDensityMatrix hρ), fun i j ↦ ?_⟩
  rw [← hmarg (Fin.castLE hn i) (Fin.castLE hk j)]
  ext p q; rw [twoSiteRdm_apply, twoSiteRdm_apply]
  simp_rw [Matrix.submatrix_apply, subsetRdm_apply]
  have heC (v : Fin n ⊕ Fin k) (hv : v ∈ C) : emb (eC.symm ⟨v, hv⟩) = v :=
    congrArg Subtype.val (eC.apply_symm_apply ⟨v, hv⟩)
  let S₁ := {v : Fin n' ⊕ Fin k' // v ∉ ({Sum.inl i, Sum.inr j} : Finset (Fin n' ⊕ Fin k'))}
  let S₂ := {v : Fin n ⊕ Fin k // v ∉ C}
  let T := {v : Fin n ⊕ Fin k // v ∉ ({emb (Sum.inl i), emb (Sum.inr j)} : Finset (Fin n ⊕ Fin k))}
  let cfg (p : (S₁ → S) × (S₂ → S)) (r : S × S) : Fin n ⊕ Fin k → S :=
    fun v ↦ if hv : v ∈ C then eA (fun w ↦ if h₁ : w = Sum.inl i then r.1
      else if h₂ : w = Sum.inr j then r.2 else p.1 ⟨w, by simp [h₁, h₂]⟩) ⟨v, hv⟩ else p.2 ⟨v, hv⟩
  refine (Fintype.sum_prod_type (f := fun ζ : (S₁ → S) × (S₂ → S) ↦
    ρ (cfg ζ p) (cfg ζ q))).symm.trans ?_
  let eProd : ((S₁ → S) × (S₂ → S)) ≃ (T → S) :=
    ⟨fun ⟨ζ₁, ζ₂⟩ v ↦ if hv : v.1 ∈ C then ζ₁ ⟨eC.symm ⟨v.1, hv⟩, fun hm ↦ v.2 <| by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with h | h
        · exact Or.inl (by rw [← heC v.1 hv, h])
        · exact Or.inr (by rw [← heC v.1 hv, h])⟩ else ζ₂ ⟨v.1, hv⟩,
     fun ζ ↦ (fun v ↦ ζ ⟨emb v.1, fun hm ↦ v.2 <| by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        exact hm.imp (fun h ↦ emb.injective h) (fun h ↦ emb.injective h)⟩,
      fun v ↦ ζ ⟨v.1, fun hm ↦ v.2 <| by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h <;> rw [h] <;> exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩),
     fun ⟨ζ₁, ζ₂⟩ ↦ Prod.ext (funext fun v ↦ by
        have hv : emb v.1 ∈ C := Finset.mem_map.mpr ⟨v.1, Finset.mem_univ _, rfl⟩
        simp only [hv, ↓reduceDIte]; congr 1; exact Subtype.ext (eC.symm_apply_apply v.1))
       (funext fun v ↦ by simp [v.2]),
     fun ζ ↦ funext fun v ↦ by
      by_cases hv : v.1 ∈ C
      · simp only [hv, ↓reduceDIte]; congr 1; exact Subtype.ext (heC v.1 hv)
      · simp [hv]⟩
  refine Fintype.sum_equiv eProd _ _ fun ⟨ζ₁, ζ₂⟩ ↦ ?_
  have hcfg (r : S × S) : cfg (ζ₁, ζ₂) r =
      fun v ↦ if h₁ : v = emb (Sum.inl i) then r.1 else if h₂ : v = emb (Sum.inr j) then r.2
        else eProd (ζ₁, ζ₂) ⟨v, by simp [h₁, h₂]⟩ := by
    funext v; by_cases hv : v ∈ C
    · have hveq := heC v hv
      have hiff (u : Fin n' ⊕ Fin k') : eC.symm ⟨v, hv⟩ = u ↔ v = emb u :=
        ⟨fun h ↦ by rw [← hveq, h], fun h ↦ emb.injective (hveq.trans h)⟩
      simp only [cfg, hv, ↓reduceDIte, eA, Equiv.arrowCongr_apply, Function.comp_apply,
        Equiv.refl_apply]
      by_cases h1 : v = emb (Sum.inl i)
      · have h1' : eC.symm ⟨v, hv⟩ = Sum.inl i := (hiff _).mpr h1
        simp only [h1', ↓reduceDIte]
        simp only [h1, ↓reduceDIte]
      · by_cases h2 : v = emb (Sum.inr j)
        · have h2' : eC.symm ⟨v, hv⟩ = Sum.inr j := (hiff _).mpr h2
          simp only [h2', ↓reduceDIte]
          simp only [h2, emb.injective.eq_iff, ↓reduceDIte]
        · have h1' : eC.symm ⟨v, hv⟩ ≠ Sum.inl i := mt (hiff _).mp h1
          have h2' : eC.symm ⟨v, hv⟩ ≠ Sum.inr j := mt (hiff _).mp h2
          simp only [h1', h2', ↓reduceDIte]
          simp only [h1, h2, ↓reduceDIte]
          change ζ₁ ⟨eC.symm ⟨v, hv⟩, _⟩ = if hv' : v ∈ C then ζ₁ ⟨eC.symm ⟨v, hv'⟩, _⟩ else _
          simp only [hv, ↓reduceDIte]
    · have hne (u : Fin n' ⊕ Fin k') : v ≠ emb u := fun h ↦
        hv (h ▸ Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩)
      simp [cfg, hv, hne (Sum.inl i), hne (Sum.inr j), eProd]
  exact congrArg₂ ρ (hcfg p) (hcfg q)

/-- Equivalence splitting configurations on `Fin 1 ⊕ Fin k → S` into `S × (Fin k → S)`. -/
def splitOneEquiv (S : Type*) (k : ℕ) : (S × (Fin k → S)) ≃ (Fin 1 ⊕ Fin k → S) :=
  ⟨fun p ↦ Sum.elim (fun _ ↦ p.1) p.2, fun f ↦ (f (Sum.inl 0), fun j ↦ f (Sum.inr j)),
   fun _ ↦ by ext <;> rfl, fun f ↦ funext fun v ↦ by
     cases v with | inl i => rw [Fin.eq_zero i]; rfl | inr _ => rfl⟩

/-- Permutation matrix acting on `Fin m → D` via `x ↦ y ∘ π`. -/
def permMatrix {D : Type*} [DecidableEq D] {m : ℕ} (π : Equiv.Perm (Fin m)) :
    Matrix (Fin m → D) (Fin m → D) ℂ :=
  Matrix.of fun x y ↦ if x = y ∘ π then 1 else 0

/-- Entry formula for `permMatrix`. -/
@[simp] theorem permMatrix_apply {D : Type*} [DecidableEq D] {m : ℕ} (π : Equiv.Perm (Fin m))
    (x y : Fin m → D) : permMatrix π x y = if x = y ∘ π then 1 else 0 := rfl

/-- The identity permutation gives the identity matrix. -/
@[simp] theorem permMatrix_one {D : Type*} [DecidableEq D] {m : ℕ} :
    permMatrix (D := D) (1 : Equiv.Perm (Fin m)) = 1 := by ext x y; simp [Matrix.one_apply]

/-- Composition law for permutation matrices: `P_{π₁} P_{π₂} = P_{π₂ * π₁}`. -/
theorem permMatrix_mul {D : Type*} [Fintype D] [DecidableEq D] {m : ℕ}
    (π₁ π₂ : Equiv.Perm (Fin m)) :
    permMatrix (D := D) π₁ * permMatrix π₂ = permMatrix (π₂ * π₁) := by
  ext x z; rw [Matrix.mul_apply, permMatrix_apply,
    Finset.sum_eq_single_of_mem (z ∘ π₂) (Finset.mem_univ _) fun y _ hy ↦ by simp [hy]]
  simp only [permMatrix_apply, ↓reduceIte, mul_one]; congr 1

/-- Conjugate transpose of a permutation matrix is the inverse permutation matrix. -/
theorem permMatrix_conjTranspose {D : Type*} [DecidableEq D] {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (permMatrix (D := D) π)ᴴ = permMatrix π⁻¹ := by
  ext x y; simp only [Matrix.conjTranspose_apply, permMatrix_apply, apply_ite star, star_one,
    star_zero]
  exact if_congr ⟨by rintro rfl; funext i; simp, by rintro rfl; funext i; simp⟩ rfl rfl

/-- `permMatrix π` is unitary (`P_π P_πᴴ = 1`). -/
theorem permMatrix_mul_conjTranspose {D : Type*} [Fintype D] [DecidableEq D] {m : ℕ}
    (π : Equiv.Perm (Fin m)) : permMatrix (D := D) π * (permMatrix π)ᴴ = 1 := by
  rw [permMatrix_conjTranspose, permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- `permMatrix π` is unitary (`P_πᴴ P_π = 1`). -/
theorem permMatrix_conjTranspose_mul {D : Type*} [Fintype D] [DecidableEq D] {m : ℕ}
    (π : Equiv.Perm (Fin m)) : (permMatrix (D := D) π)ᴴ * permMatrix π = 1 := by
  rw [permMatrix_conjTranspose, permMatrix_mul, mul_inv_cancel, permMatrix_one]

/-- Left multiplication by `permMatrix π` permutes rows by `π⁻¹`. -/
theorem permMatrix_mul_apply {D : Type*} [Fintype D] [DecidableEq D] {m : ℕ}
    (π : Equiv.Perm (Fin m)) (A : Matrix (Fin m → D) (Fin m → D) ℂ) (x z : Fin m → D) :
    (permMatrix (D := D) π * A) x z = A (x ∘ ↑π⁻¹) z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (x ∘ ↑π⁻¹) (Finset.mem_univ _)
    fun y _ hy ↦ by simp [show x ≠ y ∘ π from fun h ↦ hy (by rw [h]; funext i; simp)]]
  have hx : x = (x ∘ ↑π⁻¹) ∘ π := by funext i; simp
  rw [permMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h, one_mul]

/-- Right multiplication by `permMatrix π` permutes columns by `π`. -/
theorem mul_permMatrix_apply {D : Type*} [Fintype D] [DecidableEq D] {m : ℕ}
    (π : Equiv.Perm (Fin m)) (A : Matrix (Fin m → D) (Fin m → D) ℂ) (x z : Fin m → D) :
    (A * permMatrix (D := D) π) x z = A x (z ∘ π) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (z ∘ π) (Finset.mem_univ _)
    fun y _ hy ↦ by simp [hy]]; simp

private lemma one_kron_perm_mul_apply {A D : Type*} [Fintype A] [DecidableEq A]
    [Fintype D] [DecidableEq D] {m : ℕ} (π : Equiv.Perm (Fin m))
    (M : Matrix (A × (Fin m → D)) (A × (Fin m → D)) ℂ) (p q : A × (Fin m → D)) :
    (((1 : Matrix A A ℂ) ⊗ₖ permMatrix (D := D) π) * M) p q = M (p.1, p.2 ∘ ↑π⁻¹) q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem p.1 (Finset.mem_univ _)
    fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.kroneckerMap_apply, Ne.symm ha],
    Finset.sum_eq_single_of_mem (p.2 ∘ ↑π⁻¹) (Finset.mem_univ _) fun u _ hu ↦ by
      simp [Matrix.kroneckerMap_apply,
        show p.2 ≠ u ∘ π from fun h ↦ hu (by rw [h]; funext i; simp)]]
  have hp : p.2 = (p.2 ∘ ↑π⁻¹) ∘ π := by funext i; simp
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, permMatrix_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd hp h, mul_one, one_mul]

private lemma mul_one_kron_perm_apply {A D : Type*} [Fintype A] [DecidableEq A]
    [Fintype D] [DecidableEq D] {m : ℕ} (π : Equiv.Perm (Fin m))
    (M : Matrix (A × (Fin m → D)) (A × (Fin m → D)) ℂ) (p q : A × (Fin m → D)) :
    (M * ((1 : Matrix A A ℂ) ⊗ₖ permMatrix (D := D) π)) p q = M p (q.1, q.2 ∘ π) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem q.1 (Finset.mem_univ _)
    fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.kroneckerMap_apply, ha],
    Finset.sum_eq_single_of_mem (q.2 ∘ π) (Finset.mem_univ _) fun u _ hu ↦ by
      simp [Matrix.kroneckerMap_apply, hu]]
  simp [Matrix.kroneckerMap_apply]

/-- Symmetrization of a `(1, k)`-extendible state into a permutation-invariant density matrix on
`S × (Fin k → S)` whose two-site marginal with each copy equals `ω`. -/
theorem IsDistinguishableExtendible.exists_permInvariant_extension {S : Type*} [Fintype S]
    [DecidableEq S] {k : ℕ} {ω : Matrix (S × S) (S × S) ℂ}
    (h : IsDistinguishableExtendible 1 k ω) :
    ∃ ρ : Matrix (S × (Fin k → S)) (S × (Fin k → S)) ℂ,
      ρ.IsDensityMatrix ∧
      (∀ π : Equiv.Perm (Fin k),
        ((1 : Matrix S S ℂ) ⊗ₖ permMatrix π) * ρ * ((1 : Matrix S S ℂ) ⊗ₖ permMatrix π)ᴴ = ρ) ∧
      ∀ j : Fin k,
        twoSiteRdm (ρ.submatrix (splitOneEquiv S k).symm (splitOneEquiv S k).symm)
          (Sum.inl 0) (Sum.inr j) (by simp) = ω := by
  obtain ⟨ρ₀, hρ₀, hmarg⟩ := h
  let σ₀ := ρ₀.submatrix (splitOneEquiv S k) (splitOneEquiv S k)
  let U : Equiv.Perm (Fin k) → Matrix (S × (Fin k → S)) (S × (Fin k → S)) ℂ :=
    fun π ↦ (1 : Matrix S S ℂ) ⊗ₖ permMatrix π
  have hU_mul (π₁ π₂ : Equiv.Perm (Fin k)) : U π₁ * U π₂ = U (π₂ * π₁) := by
    simp only [U, ← Matrix.mul_kronecker_mul, Matrix.mul_one, permMatrix_mul]
  have hU_conj (π : Equiv.Perm (Fin k)) : (U π)ᴴ = U π⁻¹ := by
    simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      permMatrix_conjTranspose]
  have hU_unit (π : Equiv.Perm (Fin k)) : (U π)ᴴ * U π = 1 := by
    rw [hU_conj, hU_mul, mul_inv_cancel]; simp [U]
  let w : ℝ := (k.factorial : ℝ)⁻¹
  have hwsum : ∑ _π : Equiv.Perm (Fin k), w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  let ρ := ∑ π : Equiv.Perm (Fin k), w • (U π * σ₀ * (U π)ᴴ)
  have hρ_dm : ρ.IsDensityMatrix := by
    change ρ ∈ {M : Matrix _ _ ℂ | M.IsDensityMatrix}
    exact Matrix.convex_setOf_isDensityMatrix.sum_mem
      (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) hwsum fun π _ ↦
        ((Matrix.isDensityMatrix_submatrix_equiv _).mpr hρ₀).conj_of_conjTranspose_mul_self
          (hU_unit π)
  refine ⟨ρ, hρ_dm, fun τ ↦ ?_, fun j ↦ ?_⟩
  · simp only [ρ, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine (Finset.sum_congr rfl fun π _ ↦ ?_).trans
      (Equiv.sum_comp (Equiv.mulRight τ) fun π ↦ w • (U π * σ₀ * (U π)ᴴ))
    congr 1; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (U τ * U π * σ₀),
      ← Matrix.conjTranspose_mul, hU_mul]; rfl
  · have hlin : twoSiteRdm (ρ.submatrix (splitOneEquiv S k).symm (splitOneEquiv S k).symm)
        (Sum.inl 0) (Sum.inr j) (by simp) =
      ∑ π : Equiv.Perm (Fin k), w • twoSiteRdm ((U π * σ₀ * (U π)ᴴ).submatrix
        (splitOneEquiv S k).symm (splitOneEquiv S k).symm) (Sum.inl 0) (Sum.inr j) (by simp) := by
      ext p q; simp only [ρ, twoSiteRdm_apply, Matrix.submatrix_apply, Matrix.sum_apply,
        Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]; exact Finset.sum_comm
    have hterm (π : Equiv.Perm (Fin k)) :
        twoSiteRdm ((U π * σ₀ * (U π)ᴴ).submatrix (splitOneEquiv S k).symm
            (splitOneEquiv S k).symm) (Sum.inl 0) (Sum.inr j) (by simp) = ω := by
      have hent : (U π * σ₀ * (U π)ᴴ).submatrix (splitOneEquiv S k).symm
            (splitOneEquiv S k).symm =
          ρ₀.submatrix
            (Equiv.arrowCongr (Equiv.sumCongr (Equiv.refl (Fin 1)) π) (Equiv.refl S))
            (Equiv.arrowCongr (Equiv.sumCongr (Equiv.refl (Fin 1)) π) (Equiv.refl S)) := by
        ext f g; simp only [Matrix.submatrix_apply, hU_conj, U]
        rw [mul_one_kron_perm_apply, one_kron_perm_mul_apply]; dsimp only [σ₀]
        rw [Matrix.submatrix_apply]; congr 1 <;> funext v <;> cases v with
        | inl i => rw [Fin.eq_zero i]; rfl
        | inr i => simp [splitOneEquiv]
      rw [hent, twoSiteRdm_submatrix_arrowCongr]; exact hmarg 0 (π j)
    rw [hlin]; simp_rw [hterm, ← Finset.sum_smul, hwsum, one_smul]

/-! ### 2. Symmetric Subspace Projector & Gaussian Wick Moment Identity -/

/-- Orthogonal projector onto the symmetric subspace of `(ℂ^D)^{⊗ m}`. -/
def symProj (D : Type*) [DecidableEq D] (m : ℕ) : Matrix (Fin m → D) (Fin m → D) ℂ :=
  (m.factorial : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin m), permMatrix π

/-- Definition of `symProj`. -/
theorem symProj_def (D : Type*) [DecidableEq D] (m : ℕ) :
    symProj D m = (m.factorial : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin m), permMatrix π := rfl

/-- Left multiplication by any permutation matrix fixes `symProj`. -/
theorem permMatrix_mul_symProj {D : Type*} [Fintype D] [DecidableEq D] {m : ℕ}
    (τ : Equiv.Perm (Fin m)) : permMatrix τ * symProj D m = symProj D m := by
  rw [symProj_def, Matrix.mul_smul, Finset.mul_sum]; congr 1
  simp_rw [permMatrix_mul]; exact Equiv.sum_comp (Equiv.mulRight τ) (permMatrix (D := D))

/-- Right multiplication by any permutation matrix fixes `symProj`. -/
theorem symProj_mul_permMatrix {D : Type*} [Fintype D] [DecidableEq D] {m : ℕ}
    (τ : Equiv.Perm (Fin m)) : symProj D m * permMatrix τ = symProj D m := by
  rw [symProj_def, Matrix.smul_mul, Finset.sum_mul]; congr 1
  simp_rw [permMatrix_mul]; exact Equiv.sum_comp (Equiv.mulLeft τ) (permMatrix (D := D))

/-- `symProj D m` is Hermitian. -/
theorem symProj_isHermitian (D : Type*) [DecidableEq D] (m : ℕ) : (symProj D m).IsHermitian := by
  rw [Matrix.IsHermitian, symProj_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    show star ((m.factorial : ℂ)⁻¹) = (m.factorial : ℂ)⁻¹ by simp]; congr 1
  simp_rw [permMatrix_conjTranspose]
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m))) (permMatrix (D := D))

/-- `symProj D m` is idempotent. -/
theorem symProj_mul_self (D : Type*) [Fintype D] [DecidableEq D] (m : ℕ) :
    symProj D m * symProj D m = symProj D m := by
  conv_lhs => arg 1; rw [symProj_def]
  rw [Matrix.smul_mul, Finset.sum_mul,
    Finset.sum_congr rfl fun π _ ↦ permMatrix_mul_symProj (D := D) π,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, ← mul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_smul]

/-- Rank-one outer product `|v⟩⟨v|` associated to a vector `v : D → ℂ`. -/
def pureState {D : Type*} (v : D → ℂ) : Matrix D D ℂ := Matrix.of fun a b ↦ v a * star (v b)

/-- Entry formula for `pureState`. -/
@[simp] theorem pureState_apply {D : Type*} (v : D → ℂ) (a b : D) :
    pureState v a b = v a * star (v b) := rfl

/-- `pureState v` is positive semidefinite for every vector `v`. -/
theorem pureState_posSemidef {D : Type*} [Finite D] (v : D → ℂ) : (pureState v).PosSemidef := by
  rw [show pureState v = (Matrix.of fun (_ : Unit) (a : D) ↦ star (v a))ᴴ *
      Matrix.of fun (_ : Unit) (a : D) ↦ star (v a) by ext a b; simp [Matrix.mul_apply]]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Trace of `pureState v` equals `∑ a, ‖v a‖ ^ 2`. -/
theorem trace_pureState {D : Type*} [Fintype D] (v : D → ℂ) :
    (pureState v).trace = ((∑ a : D, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    simp [Matrix.diag_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `pureState v` is a density matrix whenever `v` is a unit vector. -/
theorem pureState_isDensityMatrix {D : Type*} [Fintype D] {v : D → ℂ}
    (hv : ∑ a : D, ‖v a‖ ^ 2 = 1) : (pureState v).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨pureState_posSemidef v, by rw [trace_pureState, hv]; simp⟩

/-- `m`-fold tensor power `(|v⟩⟨v|)^{⊗ m}` on `Fin m → D`. -/
def pureTensorPow {D : Type*} (v : D → ℂ) (m : ℕ) : Matrix (Fin m → D) (Fin m → D) ℂ :=
  Matrix.piKronecker fun _ : Fin m ↦ pureState v

/-- Definition of `pureTensorPow`. -/
theorem pureTensorPow_def {D : Type*} (v : D → ℂ) (m : ℕ) :
    pureTensorPow v m = Matrix.piKronecker fun _ : Fin m ↦ pureState v := rfl

/-- Entry formula for `pureTensorPow`. -/
@[simp] theorem pureTensorPow_apply {D : Type*} (v : D → ℂ) (m : ℕ) (x y : Fin m → D) :
    pureTensorPow v m x y = ∏ i : Fin m, (v (x i) * star (v (y i))) := by
  simp [pureTensorPow, Matrix.piKronecker_apply]

private lemma card_perm_comp_eq {D : Type*} [Fintype D] [DecidableEq D] {m : ℕ} (x y : Fin m → D) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦ x = y ∘ π).card =
      if ∀ a : D, (Finset.univ.filter fun i : Fin m ↦ x i = a).card =
          (Finset.univ.filter fun i : Fin m ↦ y i = a).card
      then ∏ a : D, (Finset.univ.filter fun i : Fin m ↦ x i = a).card.factorial else 0 := by
  let hfib (π : Equiv.Perm (Fin m)) (hπ : x = y ∘ π) (a : D) :
      {i : Fin m // x i = a} ≃ {j : Fin m // y j = a} :=
    ⟨fun i ↦ ⟨π i.1, by rw [← Function.comp_apply (f := y), ← hπ, i.2]⟩,
     fun j ↦ ⟨π.symm j.1, by
       have h := congrFun hπ (π.symm j.1); rw [Function.comp_apply, π.apply_symm_apply] at h
       exact h.trans j.2⟩,
     fun i ↦ Subtype.ext (π.symm_apply_apply i.1), fun j ↦ Subtype.ext (π.apply_symm_apply j.1)⟩
  split_ifs with hcount
  · let eFib : {π : Equiv.Perm (Fin m) // x = y ∘ π} ≃
        ∀ a : D, {i : Fin m // x i = a} ≃ {j : Fin m // y j = a} :=
      ⟨fun ⟨π, hπ⟩ a ↦ hfib π hπ a,
       fun f ↦ ⟨(Equiv.sigmaFiberEquiv x).symm.trans
          ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv y)),
          funext fun i ↦ ((f (x i) ⟨i, rfl⟩).2).symm⟩,
       fun _ ↦ Subtype.ext <| Equiv.ext fun _ ↦ rfl,
       fun _ ↦ funext fun _ ↦ Equiv.ext fun ⟨_, hi⟩ ↦ by subst hi; rfl⟩
    rw [← Fintype.card_subtype, Fintype.card_congr eFib, Fintype.card_pi]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hcard : Fintype.card {i : Fin m // x i = a} = Fintype.card {j : Fin m // y j = a} := by
      simpa [Fintype.card_subtype] using hcount a
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq hcard).symm),
      Fintype.card_perm, Fintype.card_subtype]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro π _ hπ; apply hcount; intro a
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]; exact Fintype.card_congr (hfib π hπ a)

private lemma exp_neg_pi_norm_sq_eq (u : ℂ) :
    (Real.exp (-Real.pi * ‖u‖ ^ 2) : ℂ) =
      Complex.exp (-(Real.pi : ℂ) * (u - 0) * (starRingEnd ℂ u - 0)) := by
  rw [sub_zero, sub_zero, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_exp]; push_cast; rfl

private lemma integrable_pow_mul_conj_pow_exp_neg_pi (a b : ℕ) :
    Integrable (fun u : ℂ ↦ u ^ a * star u ^ b * (Real.exp (-Real.pi * ‖u‖ ^ 2) : ℂ)) volume :=
  (Complex.integrable_pow_mul_conj_pow_exp_wick a b 0 0).congr <|
    ae_of_all _ fun u ↦ by dsimp only; rw [← exp_neg_pi_norm_sq_eq u]; rfl

private lemma integral_pow_mul_conj_pow_exp_neg_pi (a b : ℕ) :
    (∫ u : ℂ, u ^ a * star u ^ b * (Real.exp (-Real.pi * ‖u‖ ^ 2) : ℂ)) =
      if a = b then (a.factorial : ℂ) * (Real.pi : ℂ)⁻¹ ^ a else 0 := by
  rw [show (fun u : ℂ ↦ u ^ a * star u ^ b * (Real.exp (-Real.pi * ‖u‖ ^ 2) : ℂ)) =
      fun u : ℂ ↦ u ^ a * starRingEnd ℂ u ^ b *
        Complex.exp (-(Real.pi : ℂ) * (u - 0) * (starRingEnd ℂ u - 0)) from
      funext fun u ↦ by rw [← exp_neg_pi_norm_sq_eq u]; rfl,
    Complex.integral_pow_mul_conj_pow_exp_wick]
  split_ifs with hab
  · subst hab
    rw [min_self, Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (Nat.lt_succ_self a))
      fun k hk hka ↦ by
        simp [Nat.sub_ne_zero_of_lt
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hka)]]
    simp
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkle : k ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hka : k < a
    · simp [Nat.sub_ne_zero_of_lt hka]
    · have hkb : k < b := lt_of_le_of_ne (hkle.trans (min_le_right a b)) fun heq ↦
        hab ((le_antisymm (hkle.trans (min_le_left a b)) (not_lt.mp hka)).symm.trans heq)
      simp [Nat.sub_ne_zero_of_lt hkb]

private lemma matrix_eq_sum_single {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℂ) :
    M = ∑ x : m, ∑ y : n, M x y • Matrix.single x y (1 : ℂ) := by
  ext x y; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun _ _ hx ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [hx],
    Finset.sum_eq_single_of_mem y (Finset.mem_univ _) fun _ _ hy ↦ by simp [hy]]; simp

private lemma gaussian_entry_eq_prod {D : Type*} [Fintype D] [DecidableEq D] {m : ℕ}
    (x y : Fin m → D) (v : D → ℂ) :
    (Real.exp (-Real.pi * ∑ a : D, ‖v a‖ ^ 2) • pureTensorPow v m) x y =
      ∏ a : D, (v a ^ (Finset.univ.filter fun i : Fin m ↦ x i = a).card *
        star (v a) ^ (Finset.univ.filter fun i : Fin m ↦ y i = a).card *
        (Real.exp (-Real.pi * ‖v a‖ ^ 2) : ℂ)) := by
  simp only [Matrix.smul_apply, Complex.real_smul, pureTensorPow_apply, Finset.mul_sum,
    Real.exp_sum, Complex.ofReal_prod, Finset.prod_mul_distrib]
  have hpf (f : Fin m → D) (g : D → ℂ) :
      ∏ i : Fin m, g (f i) = ∏ a : D, g a ^ (Finset.univ.filter fun i : Fin m ↦ f i = a).card := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hpf x v, hpf y (fun a ↦ star (v a))]; ring

private lemma integrable_complexGaussian_pureTensorPow {D : Type*} [Fintype D] [DecidableEq D]
    (m : ℕ) :
    Integrable (fun v : D → ℂ ↦
      Real.exp (-Real.pi * ∑ a : D, ‖v a‖ ^ 2) • pureTensorPow v m) volume := by
  rw [show (fun v : D → ℂ ↦ Real.exp (-Real.pi * ∑ a : D, ‖v a‖ ^ 2) • pureTensorPow v m) =
      fun v ↦ ∑ x : Fin m → D, ∑ y : Fin m → D,
        ((Real.exp (-Real.pi * ∑ a : D, ‖v a‖ ^ 2) • pureTensorPow v m) x y) •
          Matrix.single x y (1 : ℂ) from funext fun v ↦ matrix_eq_sum_single _]
  refine integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ ?_
  simp_rw [gaussian_entry_eq_prod]
  exact (Integrable.fintype_prod fun a ↦ integrable_pow_mul_conj_pow_exp_neg_pi _ _).smul_const _

/-- Complex Gaussian Wick moment formula: integrating `exp (-π ‖v‖²) (|v⟩⟨v|)^{⊗ m}` over
`v : D → ℂ` yields `(m! / π^m) • symProj D m`. -/
theorem complexGaussian_moment_eq_symProj (D : Type*) [Fintype D] [DecidableEq D] (m : ℕ) :
    (∫ v : D → ℂ, Real.exp (-Real.pi * ∑ a : D, ‖v a‖ ^ 2) • pureTensorPow v m) =
      ((m.factorial : ℂ) / (Real.pi : ℂ) ^ m) • symProj D m := by
  ext x y
  let ev : Matrix (Fin m → D) (Fin m → D) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M x y, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  change ev (∫ v : D → ℂ, Real.exp (-Real.pi * ∑ a : D, ‖v a‖ ^ 2) • pureTensorPow v m) = _
  rw [← ev.integral_comp_comm (integrable_complexGaussian_pureTensorPow (D := D) m)]
  simp_rw [show ∀ v : D → ℂ, ev (Real.exp (-Real.pi * ∑ a : D, ‖v a‖ ^ 2) • pureTensorPow v m) =
      ∏ a : D, (v a ^ (Finset.univ.filter fun i : Fin m ↦ x i = a).card *
        star (v a) ^ (Finset.univ.filter fun i : Fin m ↦ y i = a).card *
        (Real.exp (-Real.pi * ‖v a‖ ^ 2) : ℂ)) from fun v ↦ gaussian_entry_eq_prod x y v]
  rw [integral_fintype_prod_volume_eq_prod
    (f := fun a (u : ℂ) ↦ u ^ (Finset.univ.filter fun i : Fin m ↦ x i = a).card *
      star u ^ (Finset.univ.filter fun i : Fin m ↦ y i = a).card *
      (Real.exp (-Real.pi * ‖u‖ ^ 2) : ℂ))]
  simp_rw [integral_pow_mul_conj_pow_exp_neg_pi]
  have hsym : (((m.factorial : ℂ) / (Real.pi : ℂ) ^ m) • symProj D m) x y =
      ((Real.pi : ℂ) ^ m)⁻¹ *
        ((Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦ x = y ∘ π).card : ℂ) := by
    simp only [Matrix.smul_apply, smul_eq_mul, symProj_def, Matrix.sum_apply, permMatrix_apply,
      Finset.sum_boole]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
  rw [hsym, card_perm_comp_eq]; split_ifs with hcount
  · have hsum_c : ∑ a : D, (Finset.univ.filter fun i : Fin m ↦ x i = a).card = m := by
      rw [← Finset.card_biUnion (fun a _ b _ hab ↦
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hab (h1.symm.trans h2))]
      convert Finset.card_fin m; ext i; simp
    calc ∏ a : D, (if (Finset.univ.filter fun i : Fin m ↦ x i = a).card =
            (Finset.univ.filter fun i : Fin m ↦ y i = a).card
          then ((Finset.univ.filter fun i : Fin m ↦ x i = a).card.factorial : ℂ) *
            (Real.pi : ℂ)⁻¹ ^ (Finset.univ.filter fun i : Fin m ↦ x i = a).card else 0)
        = (∏ a : D, ((Finset.univ.filter fun i : Fin m ↦ x i = a).card.factorial : ℂ)) *
            (Real.pi : ℂ)⁻¹ ^ (∑ a : D, (Finset.univ.filter fun i : Fin m ↦ x i = a).card) := by
          rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun a _ ↦ ite_eq_left_iff.mpr fun hn ↦ absurd (hcount a) hn
      _ = _ := by rw [hsum_c, Nat.cast_prod, inv_pow, mul_comm]
  · push Not at hcount; obtain ⟨a₀, ha₀⟩ := hcount
    rw [Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀]), Nat.cast_zero, mul_zero]

/-! ### 3. Spherical `m`-th Moment and Finite Spherical `(k + 1)`-Design -/

private def radialGauss (k : ℕ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ (2 * k + 1) * Real.exp (-Real.pi * r ^ 2)

private lemma integrableOn_pow_mul_exp_neg_pi_sq (n : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ n * Real.exp (-Real.pi * r ^ 2)) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_sq Real.pi_pos (s := (n : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n])).congr_fun
    (fun r _ ↦ by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi

private lemma tendsto_pow_mul_exp_neg_pi_sq (n : ℕ) :
    Tendsto (fun r : ℝ ↦ r ^ n * Real.exp (-Real.pi * r ^ 2)) atTop (𝓝 0) := by
  have hlo := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg Real.pi_pos (n : ℝ)
  have ht : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2) * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  refine (show Tendsto (fun x : ℝ ↦ (x ^ (n : ℝ) * Real.exp (-Real.pi * x ^ 2)) /
      Real.exp (-(1 / 2) * x) * Real.exp (-(1 / 2) * x)) atTop (𝓝 0) by
    simpa only [mul_zero] using hlo.tendsto_div_nhds_zero.mul ht).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  rw [Real.rpow_natCast, div_mul_cancel₀ _ (Real.exp_ne_zero _)]

private lemma radialGauss_eq (k : ℕ) :
    radialGauss k = (k.factorial : ℝ) / (2 * Real.pi ^ (k + 1)) := by
  have hd (x : ℝ) : HasDerivAt (fun r : ℝ ↦ -Real.pi * r ^ 2) (-2 * Real.pi * x) x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 x).const_mul (-Real.pi)
  induction k with
  | zero =>
    have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun r : ℝ ↦ -(2 * Real.pi)⁻¹ *
        Real.exp (-Real.pi * r ^ 2)) (x ^ 1 * Real.exp (-Real.pi * x ^ 2)) x := fun x _ ↦ by
      convert (hd x).exp.const_mul (-(2 * Real.pi)⁻¹) using 1; field_simp [Real.pi_ne_zero]
    have h0 := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (integrableOn_pow_mul_exp_neg_pi_sq 1)
      (by simpa using (tendsto_pow_mul_exp_neg_pi_sq 0).const_mul (-(2 * Real.pi)⁻¹))
    simpa [radialGauss, zero_add] using h0
  | succ k ih =>
    let F : ℝ → ℝ := fun r ↦ -(2 * Real.pi)⁻¹ * r ^ (2 * k + 2) * Real.exp (-Real.pi * r ^ 2)
    let F' : ℝ → ℝ := fun r ↦ r ^ (2 * (k + 1) + 1) * Real.exp (-Real.pi * r ^ 2) -
      ((k + 1 : ℝ) / Real.pi) * (r ^ (2 * k + 1) * Real.exp (-Real.pi * r ^ 2))
    have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (F' x) x := fun x _ ↦ by
      convert ((hasDerivAt_pow (2 * k + 2) x).const_mul (-(2 * Real.pi)⁻¹)).mul (hd x).exp using 1
      dsimp only [F']; rw [show x ^ (2 * (k + 1) + 1) = x ^ (2 * k + 2) * x by ring]
      push_cast; field_simp [Real.pi_ne_zero]; ring
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      ((integrableOn_pow_mul_exp_neg_pi_sq _).sub
        ((integrableOn_pow_mul_exp_neg_pi_sq _).const_mul _))
      (by simpa only [mul_zero, F, mul_assoc] using
        (tendsto_pow_mul_exp_neg_pi_sq (2 * k + 2)).const_mul (-(2 * Real.pi)⁻¹))
    rw [show F 0 = 0 by simp [F], sub_zero] at hftc
    have hsub : ∫ r in Ioi (0 : ℝ), F' r =
        radialGauss (k + 1) - ((k + 1 : ℝ) / Real.pi) * radialGauss k := by
      dsimp only [F', radialGauss]
      rw [integral_sub (integrableOn_pow_mul_exp_neg_pi_sq _)
        ((integrableOn_pow_mul_exp_neg_pi_sq _).const_mul _), integral_const_mul]
    rw [sub_eq_zero.mp (hsub.symm.trans hftc), ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp [Real.pi_ne_zero]; ring

private lemma measurePreserving_toLp_complex (D : Type*) [Fintype D] :
    MeasurePreserving (WithLp.toLp 2 : (D → ℂ) → EuclideanSpace ℂ D) volume volume := by
  let e : (D → ℂ) ≃L[ℝ] EuclideanSpace ℂ D := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : D ↦ ℂ)).symm
  let μ' : Measure (EuclideanSpace ℂ D) := Measure.map e volume
  have hhaar : μ'.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have hsmul : μ' = Measure.addHaarScalarFactor μ' volume • volume :=
    Measure.isAddLeftInvariant_eq_smul μ' volume
  have hvol1 : ∫ x : EuclideanSpace ℂ D, Real.exp (-Real.pi * ‖x‖ ^ 2) = 1 := by
    simpa [div_self Real.pi_ne_zero] using
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℂ D) Real.pi_pos
  have hmu1 : ∫ x : EuclideanSpace ℂ D, Real.exp (-Real.pi * ‖x‖ ^ 2) ∂μ' = 1 := by
    rw [integral_map e.continuous.measurable.aemeasurable
      (by fun_prop : Continuous fun x : EuclideanSpace ℂ D ↦
        Real.exp (-Real.pi * ‖x‖ ^ 2)).aestronglyMeasurable]
    simp_rw [show ∀ v : D → ℂ, Real.exp (-Real.pi * ‖e v‖ ^ 2) =
        ∏ a : D, Real.exp (-Real.pi * ‖v a‖ ^ 2) from fun v ↦ by
      change Real.exp (-Real.pi * ‖WithLp.toLp 2 v‖ ^ 2) = _
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]]
    rw [integral_fintype_prod_volume_eq_pow (fun u : ℂ ↦ Real.exp (-Real.pi * ‖u‖ ^ 2))]
    have hc := congrArg Complex.reCLM (integral_pow_mul_conj_pow_exp_neg_pi 0 0)
    simp only [pow_zero, one_mul, ↓reduceIte, Nat.factorial_zero, Nat.cast_one, mul_one] at hc
    rw [← Complex.reCLM.integral_comp_comm
      (by simpa using integrable_pow_mul_conj_pow_exp_neg_pi 0 0)] at hc
    simp only [Complex.reCLM_apply, Complex.ofReal_re, Complex.one_re] at hc; rw [hc, one_pow]
  have hc1 : (Measure.addHaarScalarFactor μ' volume : ℝ) = 1 := by
    rwa [hsmul, integral_smul_nnreal_measure, hvol1, NNReal.smul_def, smul_eq_mul, mul_one] at hmu1
  refine ⟨e.continuous.measurable, ?_⟩
  change μ' = volume; rw [hsmul, NNReal.coe_eq_one.mp hc1, one_smul]

private lemma nontrivial_euclideanSpace_complex (D : Type*) [Nonempty D] :
    Nontrivial (EuclideanSpace ℂ D) := by
  obtain ⟨a₀⟩ := ‹Nonempty D›
  exact ⟨⟨0, WithLp.toLp 2 (fun _ ↦ (1 : ℂ)), fun h ↦
    zero_ne_one (congrFun (congrArg WithLp.ofLp h) a₀)⟩⟩

/-- Normalized uniform probability measure on the unit sphere in `EuclideanSpace ℂ D`. -/
def normalizedSphereMeasure (D : Type*) [Fintype D] :
    Measure (Metric.sphere (0 : EuclideanSpace ℂ D) 1) :=
  ((volume : Measure (EuclideanSpace ℂ D)).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℂ D)).toSphere

/-- Exact `m`-th moment over the unit sphere in `ℂ^D`: the spherical average of `(|u⟩⟨u|)^{⊗ m}`
equals `C(m + |D| - 1, m)⁻¹ • symProj D m`. -/
theorem sphere_moment_eq_symProj (D : Type*) [Fintype D] [DecidableEq D] [Nonempty D] (m : ℕ) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℂ D) 1,
        pureTensorPow (fun a ↦ (u : EuclideanSpace ℂ D).ofLp a) m ∂normalizedSphereMeasure D) =
      ((Nat.choose (m + Fintype.card D - 1) m : ℝ)⁻¹ : ℂ) • symProj D m := by
  have := nontrivial_euclideanSpace_complex D
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ D) = 2 * Fintype.card D := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ D), Complex.finrank_real_complex,
      finrank_euclideanSpace]
  have hdpos : 1 ≤ Fintype.card D := Fintype.card_pos
  have hmp := measurePreserving_toLp_complex D
  let e : (D → ℂ) ≃ᵐ EuclideanSpace ℂ D := MeasurableEquiv.toLp 2 (D → ℂ)
  have hgauss_int : Integrable (fun x : EuclideanSpace ℂ D ↦
      Real.exp (-Real.pi * ‖x‖ ^ 2) • pureTensorPow (fun a ↦ x.ofLp a) m) volume := by
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    exact (integrable_complexGaussian_pureTensorPow (D := D) m).congr
      (ae_of_all _ fun v ↦ by simp [EuclideanSpace.norm_sq_eq])
  have hgauss_val : (∫ x : EuclideanSpace ℂ D,
      Real.exp (-Real.pi * ‖x‖ ^ 2) • pureTensorPow (fun a ↦ x.ofLp a) m) =
      ((m.factorial : ℂ) / (Real.pi : ℂ) ^ m) • symProj D m := by
    rw [← hmp.integral_comp e.measurableEmbedding]
    convert complexGaussian_moment_eq_symProj D m using 2 with v; simp [EuclideanSpace.norm_sq_eq]
  have hpolar := TauCeti.integral_eq_integral_toSphere_integral_Ioi
    (μ := (volume : Measure (EuclideanSpace ℂ D))) _ hgauss_int
  have hray (u : Metric.sphere (0 : EuclideanSpace ℂ D) 1) :
      (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (EuclideanSpace ℂ D) - 1) •
        (Real.exp (-Real.pi * ‖r • (u : EuclideanSpace ℂ D)‖ ^ 2) •
          pureTensorPow (fun a ↦ (r • (u : EuclideanSpace ℂ D)).ofLp a) m)) =
      radialGauss (Fintype.card D - 1 + m) •
        pureTensorPow (fun a ↦ (u : EuclideanSpace ℂ D).ofLp a) m := by
    have hu : ‖(u : EuclideanSpace ℂ D)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hfun : EqOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ (EuclideanSpace ℂ D) - 1) •
        (Real.exp (-Real.pi * ‖r • (u : EuclideanSpace ℂ D)‖ ^ 2) •
          pureTensorPow (fun a ↦ (r • (u : EuclideanSpace ℂ D)).ofLp a) m))
        (fun r : ℝ ↦ (r ^ (2 * (Fintype.card D - 1 + m) + 1) * Real.exp (-Real.pi * r ^ 2)) •
          pureTensorPow (fun a ↦ (u : EuclideanSpace ℂ D).ofLp a) m) (Ioi 0) := fun r hr ↦ by
      have hnorm : ‖r • (u : EuclideanSpace ℂ D)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr), hu, mul_one]
      have hpt : pureTensorPow (fun a ↦ (r • (u : EuclideanSpace ℂ D)).ofLp a) m =
          (r ^ (2 * m)) • pureTensorPow (fun a ↦ (u : EuclideanSpace ℂ D).ofLp a) m := by
        ext x y; simp only [pureTensorPow_apply, Matrix.smul_apply, Complex.real_smul]
        calc ∏ i : Fin m, ((r • (u : EuclideanSpace ℂ D)).ofLp (x i) *
              star ((r • (u : EuclideanSpace ℂ D)).ofLp (y i)))
            = ∏ i : Fin m, (((r : ℂ) * (r : ℂ)) * ((u : EuclideanSpace ℂ D).ofLp (x i) *
                star ((u : EuclideanSpace ℂ D).ofLp (y i)))) := Finset.prod_congr rfl fun i _ ↦ by
              simp only [WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul, star_mul',
                RCLike.star_def, Complex.conj_ofReal]; ring
          _ = ((r ^ (2 * m) : ℝ) : ℂ) * _ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                ← sq, ← pow_mul, Complex.ofReal_pow]
      dsimp only; rw [hnorm, hpt, smul_smul, smul_smul]; congr 1
      rw [show 2 * (Fintype.card D - 1 + m) + 1 =
        Module.finrank ℝ (EuclideanSpace ℂ D) - 1 + 2 * m by omega, pow_add]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_smul_const]; rfl
  simp_rw [hray] at hpolar; rw [integral_smul, hgauss_val] at hpolar
  have hmass : radialGauss (Fintype.card D - 1) *
      ((volume : Measure (EuclideanSpace ℂ D)).toSphere.real Set.univ) = 1 := by
    have hv1 : ∫ x : EuclideanSpace ℂ D, Real.exp (-Real.pi * ‖x‖ ^ 2) = 1 := by
      simpa [div_self Real.pi_ne_zero] using
        GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℂ D) Real.pi_pos
    have hpol0 := TauCeti.integral_eq_integral_toSphere_integral_Ioi
      (μ := (volume : Measure (EuclideanSpace ℂ D))) _
      (Integrable.of_integral_ne_zero (hv1 ▸ one_ne_zero))
    rw [hv1] at hpol0
    have hray0 (u : Metric.sphere (0 : EuclideanSpace ℂ D) 1) :
        (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (EuclideanSpace ℂ D) - 1) •
          Real.exp (-Real.pi * ‖r • (u : EuclideanSpace ℂ D)‖ ^ 2)) =
        radialGauss (Fintype.card D - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr), mem_sphere_zero_iff_norm.mp u.2, mul_one,
        show Module.finrank ℝ (EuclideanSpace ℂ D) - 1 = 2 * (Fintype.card D - 1) + 1 by omega]; rfl
    simp_rw [hray0] at hpol0; rw [integral_const, smul_eq_mul, mul_comm] at hpol0; exact hpol0.symm
  have hmass_inv : (((volume : Measure (EuclideanSpace ℂ D)).toSphere Set.univ)⁻¹).toReal =
      radialGauss (Fintype.card D - 1) := by
    rw [ENNReal.toReal_inv]; rw [measureReal_def] at hmass
    exact (eq_inv_of_mul_eq_one_left hmass).symm
  have hrm_pos : 0 < radialGauss (Fintype.card D - 1 + m) := by rw [radialGauss_eq]; positivity
  rw [normalizedSphereMeasure, integral_smul_measure, hmass_inv,
    show (∫ u : Metric.sphere (0 : EuclideanSpace ℂ D) 1,
      pureTensorPow (fun a ↦ (u : EuclideanSpace ℂ D).ofLp a) m
      ∂(volume : Measure (EuclideanSpace ℂ D)).toSphere) =
        (radialGauss (Fintype.card D - 1 + m))⁻¹ •
          (((m.factorial : ℂ) / (Real.pi : ℂ) ^ m) • symProj D m) by
      rw [hpolar, inv_smul_smul₀ hrm_pos.ne']]
  ext x y; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc]; congr 1; rw [radialGauss_eq, radialGauss_eq]
  have hch_c : ((m + Fintype.card D - 1).choose m : ℂ) *
      ((m.factorial : ℂ) * ((Fintype.card D - 1).factorial : ℂ)) =
      ((Fintype.card D - 1 + m).factorial : ℂ) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ m + Fintype.card D - 1 by omega)
    rw [show m + Fintype.card D - 1 - m = Fintype.card D - 1 by omega,
      show (m + Fintype.card D - 1).factorial = (Fintype.card D - 1 + m).factorial by
        congr 1; omega] at h1
    exact_mod_cast (by simpa [mul_assoc] using h1)
  have hpow : (Real.pi : ℂ) ^ (Fintype.card D - 1 + m + 1) =
      (Real.pi : ℂ) ^ (Fintype.card D - 1 + 1) * (Real.pi : ℂ) ^ m := by
    rw [← pow_add]; congr 1; omega
  push_cast; rw [hpow, ← hch_c]
  field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne',
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]

private lemma isCompact_convexHull_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  by_cases hKne : K.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hKne
    let N := Module.finrank ℝ E
    let simpSet : Set (Fin (N + 1) → ℝ) :=
      (Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) 1) ∩ {w | ∑ i, w i = 1}
    have hsimp : IsCompact simpSet :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
        (isClosed_eq (by fun_prop) continuous_const)
    let f : (Fin (N + 1) → ℝ) × (Fin (N + 1) → E) → E := fun p ↦ ∑ i : Fin (N + 1), p.1 i • p.2 i
    suffices convexHull ℝ K = f '' (simpSet ×ˢ Set.pi Set.univ (fun _ : Fin (N + 1) ↦ K)) from
      this ▸ (hsimp.prod (isCompact_univ_pi fun _ ↦ hK)).image (by fun_prop)
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (by
      rintro _ ⟨⟨w, g⟩, ⟨⟨hw_mem, hw₁⟩, hg⟩, rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (fun i _ ↦ (hw_mem i (Set.mem_univ i)).1) hw₁
        fun i _ ↦ subset_convexHull ℝ K (hg i (Set.mem_univ i)))
    rw [convexHull_eq_union] at hx; simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨t, htK, hind, hxt⟩ := hx; rw [t.convexHull_eq] at hxt; obtain ⟨w, hw₀, hw₁, hsum⟩ := hxt
    have hcard : t.card ≤ N + 1 := by
      simpa [Fintype.card_coe] using
        hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    let e := t.equivFin
    let w' : Fin (N + 1) → ℝ := fun i ↦ if hi : i.1 < t.card then w (e.symm ⟨i.1, hi⟩).1 else 0
    let g' : Fin (N + 1) → E := fun i ↦ if hi : i.1 < t.card then (e.symm ⟨i.1, hi⟩).1 else y₀
    have hpad_real (F : Fin (N + 1) → ℝ) (h0 : ∀ i : Fin (N + 1), ¬ i.1 < t.card → F i = 0) :
        ∑ i : Fin (N + 1), F i = ∑ j : Fin t.card, F (Fin.castLE hcard j) := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hcard)) (Finset.subset_univ _),
        Finset.sum_image (fun _ _ _ _ heq ↦ Fin.castLE_injective hcard heq)]
      exact fun i _ hi ↦ h0 i fun hlt ↦
        hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hpad_E (F : Fin (N + 1) → E) (h0 : ∀ i : Fin (N + 1), ¬ i.1 < t.card → F i = 0) :
        ∑ i : Fin (N + 1), F i = ∑ j : Fin t.card, F (Fin.castLE hcard j) := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hcard)) (Finset.subset_univ _),
        Finset.sum_image (fun _ _ _ _ heq ↦ Fin.castLE_injective hcard heq)]
      exact fun i _ hi ↦ h0 i fun hlt ↦
        hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hw'_nn (i : Fin (N + 1)) : 0 ≤ w' i := by
      dsimp only [w']
      by_cases hi : i.1 < t.card
      · simp only [hi, ↓reduceDIte]; exact hw₀ _ (e.symm ⟨i.1, hi⟩).2
      · simp only [hi, ↓reduceDIte, le_rfl]
    have hw'_sum : ∑ i : Fin (N + 1), w' i = 1 := by
      rw [hpad_real w' (fun i hi ↦ by simp [w', hi]),
        show ∑ j : Fin t.card, w' (Fin.castLE hcard j) = ∑ j : Fin t.card, w (e.symm j).1 from
          Finset.sum_congr rfl fun j _ ↦ by simp [w', j.2],
        Equiv.sum_comp e.symm (fun y : t ↦ w y.1), Finset.sum_coe_sort t w, hw₁]
    refine ⟨(w', g'), ⟨⟨fun i _ ↦ ⟨hw'_nn i, hw'_sum ▸ Finset.single_le_sum (fun j _ ↦ hw'_nn j)
      (Finset.mem_univ i)⟩, hw'_sum⟩, fun i _ ↦ by
        dsimp only [g']
        by_cases hi : i.1 < t.card
        · simp only [hi, ↓reduceDIte]; exact htK (e.symm ⟨i.1, hi⟩).2
        · simp only [hi, ↓reduceDIte]; exact hy₀⟩, ?_⟩
    dsimp only [f]; rw [hpad_E _ (fun i hi ↦ by simp [w', hi]),
      show ∑ j : Fin t.card, w' (Fin.castLE hcard j) • g' (Fin.castLE hcard j) =
        ∑ j : Fin t.card, w (e.symm j).1 • (e.symm j).1 from
        Finset.sum_congr rfl fun j _ ↦ by simp [w', g', j.2],
      Equiv.sum_comp e.symm (fun y : t ↦ w y.1 • y.1), Finset.sum_coe_sort t (fun y ↦ w y • y)]
    rw [t.centerMass_eq_of_sum_1 id hw₁] at hsum; exact hsum
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne, convexHull_empty]; exact isCompact_empty

/-- Existence of a finite spherical `m`-design on `ℂ^D` (via Carathéodory's theorem): there exist
finitely many unit vectors `v : Fin R → D → ℂ` and convex weights `w : Fin R → ℝ` reproducing the
exact `m`-th moment `C(m + |D| - 1, m)⁻¹ • symProj D m`. -/
theorem exists_finite_spherical_design (D : Type*) [Fintype D] [DecidableEq D] [Nonempty D]
    (m : ℕ) :
    ∃ (R : ℕ) (w : Fin R → ℝ) (v : Fin R → D → ℂ),
      (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧ (∀ r, ∑ a : D, ‖v r a‖ ^ 2 = 1) ∧
      (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) m) =
        ((Nat.choose (m + Fintype.card D - 1) m : ℝ)⁻¹ : ℂ) • symProj D m := by
  have := nontrivial_euclideanSpace_complex D
  let f : Metric.sphere (0 : EuclideanSpace ℂ D) 1 → Matrix (Fin m → D) (Fin m → D) ℂ :=
    fun u ↦ pureTensorPow (fun a ↦ (u : EuclideanSpace ℂ D).ofLp a) m
  have hf_cont : Continuous f := by
    rw [show f = fun u ↦ ∑ x : Fin m → D, ∑ y : Fin m → D,
        (f u x y) • Matrix.single x y (1 : ℂ) from funext fun u ↦ matrix_eq_sum_single (f u)]
    have hcoord (a : D) : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℂ D) 1 ↦
        (u : EuclideanSpace ℂ D).ofLp a :=
      (PiLp.continuous_apply 2 (fun _ : D ↦ ℂ) a).comp continuous_subtype_val
    have hent (x y : Fin m → D) : Continuous fun u ↦ f u x y := by
      simp_rw [f, pureTensorPow_apply]; fun_prop
    fun_prop
  have hprob : IsProbabilityMeasure (normalizedSphereMeasure D) :=
    ⟨by rw [normalizedSphereMeasure, smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
        (measure_ne_top _ _)]⟩
  have hmem : (∫ u, f u ∂normalizedSphereMeasure D) ∈ convexHull ℝ (Set.range f) :=
    (convex_convexHull ℝ (Set.range f)).integral_mem
      (isCompact_convexHull_of_isCompact (isCompact_range hf_cont)).isClosed
      (ae_of_all _ fun u ↦ subset_convexHull ℝ _ ⟨u, rfl⟩)
      (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
  rw [sphere_moment_eq_symProj D m, convexHull_eq] at hmem
  rcases hmem with ⟨ι, s, w₀, z, hw₀, hw₁, hz, hsum⟩
  let e := s.equivFin
  let u : Fin s.card → Metric.sphere (0 : EuclideanSpace ℂ D) 1 :=
    fun r ↦ (hz (e.symm r).1 (e.symm r).2).choose
  refine ⟨s.card, fun r ↦ w₀ (e.symm r).1, fun r a ↦ (u r : EuclideanSpace ℂ D).ofLp a,
    fun r ↦ hw₀ _ (e.symm r).2,
    by rw [Equiv.sum_comp e.symm (fun x : s ↦ w₀ x.1), Finset.sum_coe_sort s w₀, hw₁],
    fun r ↦ by rw [← EuclideanSpace.norm_sq_eq (u r : EuclideanSpace ℂ D),
      mem_sphere_zero_iff_norm.mp (u r).2, one_pow], ?_⟩
  rw [← hsum, s.centerMass_eq_of_sum_1 z hw₁, ← Finset.sum_coe_sort s (fun x ↦ w₀ x • z x),
    ← Equiv.sum_comp e.symm (fun x : s ↦ w₀ x.1 • z x.1)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change (w₀ (e.symm r).1 : ℂ) • f (u r) = w₀ (e.symm r).1 • z (e.symm r).1
  rw [(hz (e.symm r).1 (e.symm r).2).choose_spec]; ext x y; simp [Complex.real_smul]

/-! ### 4. Chiribella's Measure-and-Prepare Channel and Symmetric Purification -/

/-- Chiribella's measure-and-prepare channel associated to a weighted ensemble `(w, v)` of
vectors in `ℂ^D`, mapping operators on `(ℂ^D)^{⊗ k}` to operators on `ℂ^D`. -/
def measureAndPrepare {D : Type*} [Fintype D] {R : ℕ} (k : ℕ) (w : Fin R → ℝ)
    (v : Fin R → D → ℂ) (X : Matrix (Fin k → D) (Fin k → D) ℂ) : Matrix D D ℂ :=
  (Nat.choose (k + Fintype.card D - 1) k : ℂ) •
    ∑ r : Fin R, (w r : ℂ) • (pureTensorPow (v r) k * X).trace • pureState (v r)

/-- Exact Chiribella depolarizing channel identity on the symmetric subspace: for any `(k + 1)`-
design `(w, v)` and any operator `X` supported on `symProj D k`, `measureAndPrepare` outputs the
depolarized single-copy marginal with depolarizing weight `k / (k + |D|)`. -/
theorem measureAndPrepare_eq_depolarized_marginal {D : Type*} [Fintype D] [DecidableEq D]
    [Nonempty D] {R k : ℕ} [NeZero k] {w : Fin R → ℝ} {v : Fin R → D → ℂ}
    (hdes : (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) (k + 1)) =
      ((Nat.choose (k + Fintype.card D) (k + 1) : ℝ)⁻¹ : ℂ) • symProj D (k + 1))
    {X : Matrix (Fin k → D) (Fin k → D) ℂ} (hX : symProj D k * X * symProj D k = X) :
    measureAndPrepare k w v X =
      ((k : ℂ) / (k + Fintype.card D : ℂ)) • Matrix.marginal (0 : Fin k) X +
        ((Fintype.card D : ℂ) / (k + Fintype.card D : ℂ)) •
          (X.trace • (((Fintype.card D : ℂ)⁻¹) • (1 : Matrix D D ℂ))) := by
  have hX_row (π : Equiv.Perm (Fin k)) (x y : Fin k → D) : X (x ∘ π) y = X x y := by
    have h1 : permMatrix (D := D) π⁻¹ * X = X := by
      rw [← hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, permMatrix_mul_symProj]
    simpa [permMatrix_mul_apply] using congrFun (congrFun h1 x) y
  have hX_col (π : Equiv.Perm (Fin k)) (x y : Fin k → D) : X x (y ∘ π) = X x y := by
    have h1 : X * permMatrix (D := D) π = X := by
      rw [← hX, Matrix.mul_assoc, symProj_mul_permMatrix]
    simpa [mul_permMatrix_apply] using congrFun (congrFun h1 x) y
  have hmarg_eq (i₀ : Fin k) : Matrix.marginal i₀ X = Matrix.marginal (0 : Fin k) X := by
    ext a b; rw [Matrix.marginal_apply, Matrix.marginal_apply]
    let σ := Equiv.swap i₀ (0 : Fin k)
    let eSub : {j : Fin k // j ≠ i₀} ≃ {j : Fin k // j ≠ 0} :=
      ⟨fun j ↦ ⟨σ j.1, fun h ↦ j.2 (σ.injective (by simpa [σ] using h))⟩,
       fun j ↦ ⟨σ j.1, fun h ↦ j.2 (σ.injective (by simpa [σ] using h))⟩,
       fun j ↦ Subtype.ext (Equiv.swap_apply_self _ _ _),
       fun j ↦ Subtype.ext (Equiv.swap_apply_self _ _ _)⟩
    refine Fintype.sum_equiv (Equiv.arrowCongr eSub (Equiv.refl D)) _ _ fun ζ ↦ ?_
    have hcfg (c : D) : (Matrix.piSplitRight i₀ fun _ ↦ D).symm (ζ, c) ∘ σ =
        (Matrix.piSplitRight (0 : Fin k) fun _ ↦ D).symm
          (Equiv.arrowCongr eSub (Equiv.refl D) ζ, c) := by
      funext j; by_cases hj : j = 0
      · subst hj; simp [σ]
      · have hσj : σ j ≠ i₀ := fun h ↦ hj (σ.injective (by simpa [σ] using h))
        simp [Function.comp_apply, Matrix.piSplitRight_symm_apply_ne hσj,
          Matrix.piSplitRight_symm_apply_ne hj, eSub]
    rw [← hX_row σ, ← hX_col σ, hcfg a, hcfg b]
  have hterm0 (a b : D) (σ : Equiv.Perm (Fin k)) :
      (∑ x : Fin k → D, ∑ y : Fin k → D,
        permMatrix (Equiv.Perm.decomposeFin.symm (0, σ)) (Fin.cons a x) (Fin.cons b y) * X y x) =
      (X.trace • (1 : Matrix D D ℂ)) a b := by
    rw [Finset.sum_comm]; by_cases hab : a = b
    · subst hab
      have hinner (y : Fin k → D) :
          (∑ x : Fin k → D, permMatrix (Equiv.Perm.decomposeFin.symm (0, σ))
            (Fin.cons a x) (Fin.cons a y) * X y x) = X y (y ∘ σ) := by
        rw [Finset.sum_eq_single_of_mem (y ∘ σ) (Finset.mem_univ _) fun x _ hx ↦ by
          simp [show Fin.cons a x ≠ Fin.cons a y ∘ Equiv.Perm.decomposeFin.symm (0, σ) from
            fun h ↦ hx <| funext fun i ↦ by
              simpa [Equiv.Perm.decomposeFin_symm_apply_succ] using congrFun h i.succ]]
        have hcons : Fin.cons a (y ∘ σ) = Fin.cons a y ∘ Equiv.Perm.decomposeFin.symm (0, σ) :=
          funext fun u ↦ Fin.cases (by simp)
            (fun i ↦ by simp [Equiv.Perm.decomposeFin_symm_apply_succ]) u
        simp [hcons]
      simp_rw [hinner, hX_col σ]; simp [Matrix.trace]
    · simp only [Matrix.smul_apply, Matrix.one_apply, hab, ↓reduceIte, smul_zero]
      exact Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun x _ ↦ by
        simp [show Fin.cons a x ≠ Fin.cons b y ∘ Equiv.Perm.decomposeFin.symm (0, σ) from
          fun h ↦ hab (by simpa using congrFun h 0)]
  have hterm_succ (a b : D) (j₀ : Fin k) (σ : Equiv.Perm (Fin k)) :
      (∑ x : Fin k → D, ∑ y : Fin k → D,
        permMatrix (Equiv.Perm.decomposeFin.symm (j₀.succ, σ)) (Fin.cons a x) (Fin.cons b y) *
          X y x) = Matrix.marginal (0 : Fin k) X a b := by
    let i₀ : Fin k := σ⁻¹ j₀; rw [Finset.sum_comm]
    have hinner (y : Fin k → D) :
        (∑ x : Fin k → D, permMatrix (Equiv.Perm.decomposeFin.symm (j₀.succ, σ))
          (Fin.cons a x) (Fin.cons b y) * X y x) =
        if y j₀ = a then X y (Function.update (y ∘ σ) i₀ b) else 0 := by
      split_ifs with hya
      · rw [Finset.sum_eq_single_of_mem (Function.update (y ∘ σ) i₀ b) (Finset.mem_univ _)
          fun x _ hx ↦ by
            simp [show Fin.cons a x ≠ Fin.cons b y ∘ Equiv.Perm.decomposeFin.symm (j₀.succ, σ) from
              fun h ↦ hx <| funext fun i ↦ by
                have hu := congrFun h i.succ
                rw [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ] at hu
                by_cases hi : i = i₀
                · subst hi; simpa [i₀] using hu
                · have hne : (σ i).succ ≠ j₀.succ := fun h' ↦
                    hi (σ.injective (by simpa [i₀] using Fin.succ_injective k h'))
                  simpa [hi, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne] using hu]]
        have hcons : Fin.cons a (Function.update (y ∘ σ) i₀ b) =
            Fin.cons b y ∘ Equiv.Perm.decomposeFin.symm (j₀.succ, σ) :=
          funext fun u ↦ Fin.cases (by simp [hya]) (fun i ↦ by
            rw [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ]
            by_cases hi : i = i₀
            · subst hi; simp [i₀]
            · have hne : (σ i).succ ≠ j₀.succ := fun h ↦
                hi (σ.injective (by simpa [i₀] using Fin.succ_injective k h))
              simp [hi, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne]) u
        simp [hcons]
      · exact Finset.sum_eq_zero fun x _ ↦ by
          simp [show Fin.cons a x ≠ Fin.cons b y ∘ Equiv.Perm.decomposeFin.symm (j₀.succ, σ) from
            fun h ↦ hya (by simpa using (congrFun h 0).symm)]
    simp_rw [hinner]; rw [← hmarg_eq i₀, Matrix.marginal_apply,
      ← Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl D))]
    have hsimp (y : Fin k → D) :
        (if (Equiv.arrowCongr σ (Equiv.refl D) y) j₀ = a then
          X (Equiv.arrowCongr σ (Equiv.refl D) y)
            (Function.update (Equiv.arrowCongr σ (Equiv.refl D) y ∘ σ) i₀ b) else 0) =
        if y i₀ = a then X y (Function.update y i₀ b) else 0 := by
      have h1 : (Equiv.arrowCongr σ (Equiv.refl D) y) j₀ = y i₀ := by
        simp [Equiv.arrowCongr_apply, i₀]
      have h2 : Equiv.arrowCongr σ (Equiv.refl D) y ∘ σ = y := by
        funext i; simp [Equiv.arrowCongr_apply]
      rw [h1, h2]
      split_ifs with h
      · exact hX_row σ⁻¹ y _
      · rfl
    simp_rw [hsimp, ← Finset.sum_filter]
    refine Finset.sum_bij (fun y _ ↦ fun j : {j : Fin k // j ≠ i₀} ↦ y j.1)
      (fun _ _ ↦ Finset.mem_univ _) (fun y₁ hy₁ y₂ hy₂ h ↦ funext fun j ↦ by
        by_cases hj : j = i₀
        · subst hj; exact (Finset.mem_filter.mp hy₁).2.trans (Finset.mem_filter.mp hy₂).2.symm
        · exact congrFun h ⟨j, hj⟩)
      (fun ζ _ ↦ ⟨(Matrix.piSplitRight i₀ fun _ ↦ D).symm (ζ, a), by simp,
        funext fun j ↦ by simp [Matrix.piSplitRight_symm_apply_ne j.2]⟩) (fun y hy ↦ by
      have hya : y i₀ = a := (Finset.mem_filter.mp hy).2
      exact congrArg₂ X (funext fun j ↦ by
          by_cases hj : j = i₀; · subst hj; simp [hya]
          · simp [Matrix.piSplitRight_symm_apply_ne hj])
        (funext fun j ↦ by
          by_cases hj : j = i₀; · subst hj; simp
          · simp [hj, Matrix.piSplitRight_symm_apply_ne hj]))
  ext a b
  have hlhs : measureAndPrepare k w v X a b =
      (Nat.choose (k + Fintype.card D - 1) k : ℂ) *
        ((Nat.choose (k + Fintype.card D) (k + 1) : ℝ)⁻¹ : ℂ) * ((k + 1).factorial : ℂ)⁻¹ *
        ((k.factorial : ℂ) * (X.trace • (1 : Matrix D D ℂ)) a b +
          ((k : ℂ) * (k.factorial : ℂ)) * Matrix.marginal (0 : Fin k) X a b) := by
    simp only [measureAndPrepare, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have htr :
        (∑ r : Fin R, (w r : ℂ) * ((pureTensorPow (v r) k * X).trace * pureState (v r) a b)) =
        ∑ x : Fin k → D, ∑ y : Fin k → D,
          (∑ r : Fin R, (w r : ℂ) * pureTensorPow (v r) (k + 1) (Fin.cons a x) (Fin.cons b y)) *
            X y x := by
      simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      have hcons : pureTensorPow (v r) (k + 1) (Fin.cons a x) (Fin.cons b y) =
          pureState (v r) a b * pureTensorPow (v r) k x y := by
        rw [pureTensorPow_apply, Fin.prod_univ_succ]; simp
      rw [hcons]; ring
    have hdes_xy (x y : Fin k → D) :
        (∑ r : Fin R, (w r : ℂ) * pureTensorPow (v r) (k + 1) (Fin.cons a x) (Fin.cons b y)) *
          X y x =
        ((Nat.choose (k + Fintype.card D) (k + 1) : ℝ)⁻¹ : ℂ) * ((k + 1).factorial : ℂ)⁻¹ *
          ∑ π : Equiv.Perm (Fin (k + 1)), permMatrix π (Fin.cons a x) (Fin.cons b y) * X y x := by
      have h1 := congrFun (congrFun hdes (Fin.cons a x)) (Fin.cons b y)
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1
      rw [h1, symProj_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mul_assoc, mul_assoc,
        Finset.sum_mul, ← mul_assoc]
    rw [htr]; simp_rw [hdes_xy, ← Finset.mul_sum]
    rw [show (∑ x : Fin k → D, ∑ y : Fin k → D, ∑ π : Equiv.Perm (Fin (k + 1)),
          permMatrix π (Fin.cons a x) (Fin.cons b y) * X y x) =
        ∑ π : Equiv.Perm (Fin (k + 1)), ∑ x : Fin k → D, ∑ y : Fin k → D,
          permMatrix π (Fin.cons a x) (Fin.cons b y) * X y x by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm],
      ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp_rw [hterm0, hterm_succ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hlhs]; have hd_pos : 1 ≤ Fintype.card D := Fintype.card_pos
  have hbinom_c : ((k + 1 : ℂ) * (Nat.choose (k + Fintype.card D) (k + 1) : ℂ)) =
      ((k + Fintype.card D : ℂ) * (Nat.choose (k + Fintype.card D - 1) k : ℂ)) := by
    have hnat : (k + 1) * Nat.choose (k + Fintype.card D) (k + 1) =
        (k + Fintype.card D) * Nat.choose (k + Fintype.card D - 1) k := by
      have := Nat.add_one_mul_choose_eq (k + Fintype.card D - 1) k
      rw [show k + Fintype.card D - 1 + 1 = k + Fintype.card D by omega] at this; linarith
    exact_mod_cast hnat
  have hkd_ne : (k + Fintype.card D : ℂ) ≠ 0 := by
    exact_mod_cast (show k + Fintype.card D ≠ 0 by omega)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, Complex.ofReal_natCast]
  have hcoeff : (Nat.choose (k + Fintype.card D - 1) k : ℂ) *
      (Nat.choose (k + Fintype.card D) (k + 1) : ℂ)⁻¹ *
      (((k : ℂ) + 1) * (k.factorial : ℂ))⁻¹ * (k.factorial : ℂ) = (k + Fintype.card D : ℂ)⁻¹ := by
    have h1 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h3 : (Nat.choose (k + Fintype.card D) (k + 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    field_simp [h1, h2, h3, hkd_ne]; linear_combination -hbinom_c
  calc _ = ((Nat.choose (k + Fintype.card D - 1) k : ℂ) *
          (Nat.choose (k + Fintype.card D) (k + 1) : ℂ)⁻¹ *
          (((k : ℂ) + 1) * (k.factorial : ℂ))⁻¹ * (k.factorial : ℂ)) *
          (X.trace * (1 : Matrix D D ℂ) a b +
            (k : ℂ) * Matrix.marginal (0 : Fin k) X a b) := by ring
    _ = (k + Fintype.card D : ℂ)⁻¹ *
          (X.trace * (1 : Matrix D D ℂ) a b + (k : ℂ) * Matrix.marginal (0 : Fin k) X a b) := by
        rw [hcoeff]
    _ = _ := by field_simp [Nat.cast_ne_zero.mpr (show Fintype.card D ≠ 0 by omega), hkd_ne]; ring

/-- Canonical symmetric purification of a permutation-invariant density matrix `ρ` on
`S × (Fin k → S)`: yields a pure density matrix `Φ` on `(S × S) × (Fin k → S × S)` supported on
`1_{S×S} ⊗ symProj (S × S) k` whose partial trace over the purifying registers recovers `ρ`. -/
theorem exists_sym_purification {S : Type*} [Fintype S] [DecidableEq S] {k : ℕ}
    {ρ : Matrix (S × (Fin k → S)) (S × (Fin k → S)) ℂ} (hρ : ρ.IsDensityMatrix)
    (hinv : ∀ π : Equiv.Perm (Fin k),
      ((1 : Matrix S S ℂ) ⊗ₖ permMatrix π) * ρ * ((1 : Matrix S S ℂ) ⊗ₖ permMatrix π)ᴴ = ρ) :
    ∃ Φ : Matrix ((S × S) × (Fin k → S × S)) ((S × S) × (Fin k → S × S)) ℂ,
      Φ.IsDensityMatrix ∧
      ((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ symProj (S × S) k) * Φ *
        ((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ symProj (S × S) k) = Φ ∧
      ∀ (a b : S) (x y : Fin k → S),
        (∑ a' : S, ∑ z : Fin k → S,
            Φ ((a, a'), fun i ↦ (x i, z i)) ((b, a'), fun i ↦ (y i, z i))) = ρ (a, x) (b, y) := by
  let P := cfc Real.sqrt ρ
  have hP_herm : Pᴴ = P :=
    (Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ Real.sqrt_nonneg t).isHermitian.eq
  have hP_sq : P * P = ρ := by
    have : IsSelfAdjoint ρ := Matrix.isHermitian_iff_isSelfAdjoint.mp hρ.isHermitian
    calc P * P = cfc (fun t : ℝ ↦ Real.sqrt t * Real.sqrt t) ρ :=
          (cfc_mul (hf := Real.continuous_sqrt.continuousOn)
            (hg := Real.continuous_sqrt.continuousOn)).symm
      _ = cfc (fun t : ℝ ↦ t) ρ := cfc_congr fun t ht ↦
            Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hρ.posSemidef.nonneg ht)
      _ = ρ := cfc_id' ℝ ρ
  have hP_inv (π : Equiv.Perm (Fin k)) (a b : S) (x y : Fin k → S) :
      P (a, x ∘ π) (b, y ∘ π) = P (a, x) (b, y) := by
    let U : Matrix (S × (Fin k → S)) (S × (Fin k → S)) ℂ := (1 : Matrix S S ℂ) ⊗ₖ permMatrix π⁻¹
    have hU : Uᴴ * U = 1 := by
      simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        permMatrix_conjTranspose, inv_inv, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        permMatrix_mul, inv_mul_cancel, permMatrix_one, Matrix.one_kronecker_one]
    have hent := congrFun (congrFun (show U * P * Uᴴ = P by
      rw [← Matrix.cfc_conj_of_conjTranspose_mul_self hU Real.sqrt_zero ρ, hinv π⁻¹]) (a, x)) (b, y)
    rw [show Uᴴ = (1 : Matrix S S ℂ) ⊗ₖ permMatrix π by
      simp [U, Matrix.conjTranspose_kronecker, permMatrix_conjTranspose]] at hent
    dsimp only [U] at hent; rw [mul_one_kron_perm_apply, one_kron_perm_mul_apply] at hent
    simpa using hent
  let ψ : (S × S) × (Fin k → S × S) → ℂ :=
    fun u ↦ P (u.1.1, fun i ↦ (u.2 i).1) (u.1.2, fun i ↦ (u.2 i).2)
  let Φ := pureState ψ
  refine ⟨Φ, pureState_isDensityMatrix ?_, ?_, fun a b x y ↦ ?_⟩
  · let eI : ((S × S) × (Fin k → S × S)) ≃ (S × (Fin k → S)) × (S × (Fin k → S)) :=
      ⟨fun u ↦ ((u.1.1, fun i ↦ (u.2 i).1), (u.1.2, fun i ↦ (u.2 i).2)),
       fun p ↦ ((p.1.1, p.2.1), fun i ↦ (p.1.2 i, p.2.2 i)),
       fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
    have htr : ((∑ u, ‖ψ u‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← trace_pureState ψ, Matrix.trace, ← Equiv.sum_comp eI.symm, Fintype.sum_prod_type]
      simp_rw [Matrix.diag_apply, show ∀ p q : S × (Fin k → S),
          pureState ψ (eI.symm (p, q)) (eI.symm (p, q)) = P p q * P q p from fun p q ↦ by
        simp only [pureState_apply, ψ, eI, Equiv.coe_fn_symm_mk]; congr 1
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hP_herm q) p]
      exact (show _ = (P * P).trace from rfl).trans (by rw [hP_sq, hρ.trace])
    exact Complex.ofReal_injective (by simpa using htr)
  · have hleft (π : Equiv.Perm (Fin k)) :
        ((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ permMatrix π) * Φ = Φ := by
      ext ⟨p, z⟩ ⟨q, w⟩; rw [one_kron_perm_mul_apply]; simp only [Φ, pureState_apply, ψ]
      exact congrArg (· * _) (hP_inv π⁻¹ p.1 p.2 (fun i ↦ (z i).1) (fun i ↦ (z i).2))
    have hPleft : ((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ symProj (S × S) k) * Φ = Φ := by
      rw [show (1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ symProj (S × S) k = ((k.factorial : ℂ)⁻¹) •
          ∑ π : Equiv.Perm (Fin k), ((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ permMatrix π) by
        ext ⟨a, x⟩ ⟨b, y⟩
        simp only [symProj_def, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.sum_apply,
          smul_eq_mul]; rw [← mul_left_comm, Finset.mul_sum],
        Matrix.smul_mul, Finset.sum_mul]; simp_rw [hleft]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ, ← mul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]
    have hPright : Φ * ((1 : Matrix (S × S) (S × S) ℂ) ⊗ₖ symProj (S × S) k) = Φ := by
      have := congrArg Matrix.conjTranspose hPleft
      rwa [Matrix.conjTranspose_mul, (pureState_posSemidef ψ).isHermitian.eq,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        (symProj_isHermitian (S × S) k).eq] at this
    rw [hPleft, hPright]
  · refine (Fintype.sum_prod_type (f := fun p : S × (Fin k → S) ↦
        Φ ((a, p.1), fun i ↦ (x i, p.2 i)) ((b, p.1), fun i ↦ (y i, p.2 i)))).symm.trans ?_
    simp_rw [show ∀ p : S × (Fin k → S),
        Φ ((a, p.1), fun i ↦ (x i, p.2 i)) ((b, p.1), fun i ↦ (y i, p.2 i)) =
          P (a, x) p * P p (b, y) from fun p ↦ by
      simp only [Φ, pureState_apply, ψ]; congr 1
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hP_herm p) (b, y)]
    exact congrFun (congrFun hP_sq (a, x)) (b, y)

/-! ### 5. Finite Quantum de Finetti Theorems -/

private def blockMap {A B₁ B₂ : Type*} (Φ : Matrix B₁ B₁ ℂ → Matrix B₂ B₂ ℂ)
    (M : Matrix (A × B₁) (A × B₁) ℂ) : Matrix (A × B₂) (A × B₂) ℂ :=
  Matrix.of fun p q ↦ Φ (Matrix.of fun x y ↦ M (p.1, x) (q.1, y)) p.2 q.2

private def traceAux {S : Type*} [Fintype S]
    (M : Matrix ((S × S) × (S × S)) ((S × S) × (S × S)) ℂ) : Matrix (S × S) (S × S) ℂ :=
  Matrix.of fun p q ↦ ∑ a' : S, ∑ b' : S, M ((p.1, a'), (p.2, b')) ((q.1, a'), (q.2, b'))

private lemma traceAux_kronecker {S : Type*} [Fintype S] (α β : Matrix (S × S) (S × S) ℂ) :
    traceAux (α ⊗ₖ β) = α.partialTraceRight ⊗ₖ β.partialTraceRight := by
  ext p q
  simp only [traceAux, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.partialTraceRight_apply]
  rw [Finset.sum_mul_sum]

private lemma isBipartiteSeparable_of_posSemidef_sum {S : Type*} [Fintype S] [Nonempty S]
    {R : ℕ} (c : Fin R → ℝ) (A B : Fin R → Matrix S S ℂ)
    (hc : ∀ r, 0 ≤ c r) (hA : ∀ r, (A r).PosSemidef) (hB : ∀ r, (B r).IsDensityMatrix)
    (htr : (∑ r : Fin R, (c r : ℂ) • (A r ⊗ₖ B r)).trace = 1) :
    IsBipartiteSeparable (∑ r : Fin R, (c r : ℂ) • (A r ⊗ₖ B r)) := by
  classical
  let t : Fin R → ℝ := fun r ↦ c r * (A r).trace.re
  have htr_re (r : Fin R) : 0 ≤ (A r).trace.re := by
    rw [← schattenNorm_one_eq_re_trace_of_posSemidef (hA r)]; exact Matrix.schattenNorm_nonneg 1 _
  have htr_coe (r : Fin R) : (A r).trace = ((A r).trace.re : ℂ) := by
    have h := congrArg (fun X : Matrix S S ℂ ↦ X.trace.im) (hA r).isHermitian.eq
    simp only [Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_im] at h
    exact Complex.ext rfl (by simp; linarith)
  have htsum : ∑ r : Fin R, t r = 1 := by
    have h1 := congrArg Complex.re htr
    simp only [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker, smul_eq_mul,
      Complex.re_sum, Complex.one_re] at h1
    rw [← h1]; exact Finset.sum_congr rfl fun r _ ↦ by
      rw [(hB r).trace, mul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
  let α : Fin R → Matrix S S ℂ := fun r ↦
    if (A r).trace.re = 0 then ((Fintype.card S : ℝ)⁻¹ : ℝ) • (1 : Matrix S S ℂ)
    else ((A r).trace.re)⁻¹ • A r
  have hα (r : Fin R) : (α r).IsDensityMatrix := by
    dsimp only [α]; split_ifs with h0
    · exact Matrix.isDensityMatrix_inv_card_smul_one
    · have hpos : 0 < (A r).trace.re := lt_of_le_of_ne (htr_re r) (Ne.symm h0)
      refine Matrix.isDensityMatrix_iff.mpr
        ⟨by simpa [Complex.real_smul] using (hA r).smul (inv_nonneg.mpr hpos.le), ?_⟩
      rw [Matrix.trace_smul, Complex.real_smul, htr_coe r]; exact_mod_cast inv_mul_cancel₀ h0
  rw [show (∑ r : Fin R, (c r : ℂ) • (A r ⊗ₖ B r)) = ∑ r : Fin R, t r • (α r ⊗ₖ B r) from
    Finset.sum_congr rfl fun r _ ↦ by
      dsimp only [α, t]; split_ifs with h0
      · simp [((hA r).re_trace_eq_zero_iff).mp h0]
      · ext p q
        simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Complex.real_smul, smul_eq_mul]
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr h0]]
  exact isBipartiteSeparable_sum_smul Finset.univ t (fun r ↦ α r ⊗ₖ B r)
    (fun r _ ↦ mul_nonneg (hc r) (htr_re r)) htsum fun r _ ↦
      subset_convexHull ℝ _ ⟨α r, B r, hα r, hB r, rfl⟩

/-- One-sided finite quantum de Finetti theorem (sharper constant `2 d² / (k + d²)`): every
`(1, k)`-extendible bipartite state on `S × S` (`d = |S|`) is within trace distance
`2 d² / (k + d²)` of a bipartite separable state. -/
theorem finite_quantum_deFinetti_one_sided {S : Type*} [Fintype S] [DecidableEq S] {k : ℕ}
    (hk : 1 ≤ k) {ω : Matrix (S × S) (S × S) ℂ} (hω : IsDistinguishableExtendible 1 k ω) :
    ∃ σ : Matrix (S × S) (S × S) ℂ,
      IsBipartiteSeparable σ ∧
        Matrix.schattenNorm 1 (ω - σ) ≤
          (2 * (Fintype.card S : ℝ) ^ 2) / ((k : ℝ) + (Fintype.card S : ℝ) ^ 2) := by
  have : NeZero k := ⟨Nat.one_le_iff_ne_zero.mp hk⟩
  obtain ⟨ρ, hρ, hinv, hmarg⟩ := hω.exists_permInvariant_extension
  have : Nonempty S := ⟨(hρ.nonempty.some).1⟩
  have hω_dm : ω.IsDensityMatrix := hmarg 0 ▸ twoSiteRdm_isDensityMatrix
    ((Matrix.isDensityMatrix_submatrix_equiv _).mpr hρ) _ _ (by simp)
  obtain ⟨Φ, hΦ_dm, hΦ_sym, hΦ_tr⟩ := exists_sym_purification hρ hinv
  let D := S × S
  obtain ⟨R, w, v, hw₀, _, hv, hdes⟩ := exists_finite_spherical_design D (k + 1)
  have hdes' : (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) (k + 1)) =
      ((Nat.choose (k + Fintype.card D) (k + 1) : ℝ)⁻¹ : ℂ) • symProj D (k + 1) := by
    simpa [show k + 1 + Fintype.card D - 1 = k + Fintype.card D by omega] using hdes
  have hblock_sym (p q : D) :
      symProj D k * (Matrix.of fun x y ↦ Φ (p, x) (q, y)) * symProj D k =
        Matrix.of fun x y ↦ Φ (p, x) (q, y) := by
    ext x y; refine (show (((1 : Matrix D D ℂ) ⊗ₖ symProj D k) * Φ *
        ((1 : Matrix D D ℂ) ⊗ₖ symProj D k)) (p, x) (q, y) =
        (symProj D k * (Matrix.of fun x' y' ↦ Φ (p, x') (q, y')) * symProj D k) x y by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single_of_mem q.1 (Finset.mem_univ _) fun a _ ha ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [show (a, _) ≠ q from fun h ↦ ha (congrArg Prod.fst h)],
        Finset.sum_eq_single_of_mem q.2 (Finset.mem_univ _) fun b _ hb ↦
          Finset.sum_eq_zero fun _ _ ↦ by
            simp [show (q.1, b) ≠ q from fun h ↦ hb (congrArg Prod.snd h)]]
      simp [Finset.sum_mul]).symm.trans (congrFun (congrFun hΦ_sym (p, x)) (q, y))
  let M₀ := blockMap (Matrix.marginal (0 : Fin k)) Φ
  let S_big := blockMap (measureAndPrepare k w v) Φ
  let T_big : Matrix (D × D) (D × D) ℂ :=
    Φ.partialTraceRight ⊗ₖ (((Fintype.card D : ℂ)⁻¹) • (1 : Matrix D D ℂ))
  have hdiff_big : M₀ - S_big =
      ((Fintype.card D : ℂ) / (k + Fintype.card D : ℂ)) • (M₀ - T_big) := by
    have hchan : S_big = ((k : ℂ) / (k + Fintype.card D : ℂ)) • M₀ +
        ((Fintype.card D : ℂ) / (k + Fintype.card D : ℂ)) • T_big := by
      ext ⟨p, a⟩ ⟨q, b⟩
      simp only [S_big, M₀, T_big, blockMap, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.kroneckerMap_apply, Matrix.partialTraceRight_apply, smul_eq_mul]
      rw [measureAndPrepare_eq_depolarized_marginal hdes' (hblock_sym p q)]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
        Matrix.of_apply, Matrix.marginal_apply]; rfl
    have hkd : (k + Fintype.card D : ℂ) ≠ 0 := by
      exact_mod_cast (show k + Fintype.card D ≠ 0 by positivity)
    rw [hchan]; ext p q
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hkd]; ring
  have htrM₀ : traceAux M₀ = ω := by
    rw [← hmarg 0]; ext ⟨a, s₀⟩ ⟨b, t₀⟩
    simp only [traceAux, M₀, blockMap, Matrix.of_apply, Matrix.marginal_apply, twoSiteRdm_apply,
      Matrix.submatrix_apply]
    let eZ : ({i : Fin k // i ≠ 0} → D) ≃
        ({i : Fin k // i ≠ 0} → S) × ({i : Fin k // i ≠ 0} → S) :=
      ⟨fun ζ ↦ (fun i ↦ (ζ i).1, fun i ↦ (ζ i).2), fun p i ↦ (p.1 i, p.2 i),
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine (Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun s₀' _ ↦
      (Equiv.sum_comp eZ.symm _).symm.trans (Fintype.sum_prod_type _)).trans ?_
    have hreord :
        (∑ a' : S, ∑ s₀' : S, ∑ ζ₁ : {i : Fin k // i ≠ 0} → S, ∑ ζ₂ : {i : Fin k // i ≠ 0} → S,
          Φ ((a, a'), (Matrix.piSplitRight 0 fun _ ↦ D).symm (eZ.symm (ζ₁, ζ₂), (s₀, s₀')))
            ((b, a'), (Matrix.piSplitRight 0 fun _ ↦ D).symm (eZ.symm (ζ₁, ζ₂), (t₀, s₀')))) =
        ∑ ζ₁ : {i : Fin k // i ≠ 0} → S, ∑ a' : S, ∑ y : Fin k → S,
          Φ ((a, a'), fun i ↦ ((Matrix.piSplitRight 0 fun _ ↦ S).symm (ζ₁, s₀) i, y i))
            ((b, a'), fun i ↦ ((Matrix.piSplitRight 0 fun _ ↦ S).symm (ζ₁, t₀) i, y i)) := by
      rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ζ₁ _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_; rw [Finset.sum_comm]
      refine (Fintype.sum_prod_type (f := fun p : ({i : Fin k // i ≠ 0} → S) × S ↦
        Φ ((a, a'), (Matrix.piSplitRight 0 fun _ ↦ D).symm (eZ.symm (ζ₁, p.1), (s₀, p.2)))
          ((b, a'), (Matrix.piSplitRight 0 fun _ ↦ D).symm
            (eZ.symm (ζ₁, p.1), (t₀, p.2))))).symm.trans ?_
      refine Fintype.sum_equiv (Matrix.piSplitRight (0 : Fin k) fun _ ↦ S).symm _ _
        fun ⟨ζ₂, s₀'⟩ ↦ ?_
      congr 1 <;> refine Prod.ext rfl (funext fun i ↦ ?_) <;> (
        by_cases hi : i = 0; · subst hi; simp
        · simp [Matrix.piSplitRight_symm_apply_ne hi, eZ])
    rw [hreord]; simp_rw [hΦ_tr]
    let eCompl : {i : Fin k // i ≠ 0} ≃
        {v : Fin 1 ⊕ Fin k // v ∉ ({Sum.inl 0, Sum.inr 0} : Finset (Fin 1 ⊕ Fin k))} :=
      ⟨fun i ↦ ⟨Sum.inr i.1, by simp [i.2]⟩,
       fun | ⟨Sum.inl u, hv⟩ => absurd (by simp [Fin.eq_zero u]) hv
           | ⟨Sum.inr j, hv⟩ => ⟨j, by simpa using hv⟩,
       fun _ ↦ rfl,
       fun | ⟨Sum.inl u, hv⟩ => absurd (by simp [Fin.eq_zero u]) hv
           | ⟨Sum.inr _, _⟩ => rfl⟩
    refine Fintype.sum_equiv (Equiv.arrowCongr eCompl (Equiv.refl S)) _ _ fun ζ₁ ↦ ?_
    congr 1 <;> refine Prod.ext (by simp [splitOneEquiv]) (funext fun i ↦ ?_) <;> (
      by_cases hi : i = 0; · subst hi; simp [splitOneEquiv]
      · simp [hi, splitOneEquiv, Matrix.piSplitRight_symm_apply_ne hi, eCompl])
  let σ := traceAux S_big; let τ := traceAux T_big
  have hτ_dm : τ.IsDensityMatrix := by
    rw [show τ = Φ.partialTraceRight.partialTraceRight ⊗ₖ
        (((Fintype.card D : ℂ)⁻¹) • (1 : Matrix D D ℂ)).partialTraceRight from
      traceAux_kronecker _ _]
    have h1 : Φ.partialTraceRight.partialTraceRight.IsDensityMatrix :=
      Matrix.isDensityMatrix_iff.mpr ⟨hΦ_dm.posSemidef.partialTraceRight.partialTraceRight, by
        rw [Matrix.trace_partialTraceRight, Matrix.trace_partialTraceRight, hΦ_dm.trace]⟩
    have h2' : (((Fintype.card D : ℂ)⁻¹) • (1 : Matrix D D ℂ)).IsDensityMatrix := by
      rw [show ((Fintype.card D : ℂ)⁻¹) • (1 : Matrix D D ℂ) =
          ((Fintype.card D : ℝ)⁻¹ : ℝ) • (1 : Matrix D D ℂ) by ext p q; simp [Complex.real_smul]]
      exact Matrix.isDensityMatrix_inv_card_smul_one
    have h2 : (((Fintype.card D : ℂ)⁻¹) • (1 : Matrix D D ℂ)).partialTraceRight.IsDensityMatrix :=
      Matrix.isDensityMatrix_iff.mpr
        ⟨h2'.posSemidef.partialTraceRight, by rw [Matrix.trace_partialTraceRight, h2'.trace]⟩
    exact Matrix.isDensityMatrix_iff.mpr ⟨h1.posSemidef.kronecker h2.posSemidef, by
      rw [Matrix.trace_kronecker, h1.trace, h2.trace, mul_one]⟩
  have hdiff_c : ω - σ = ((Fintype.card D : ℂ) / (k + Fintype.card D : ℂ)) • (ω - τ) := by
    rw [← htrM₀]
    have hsub : ∀ X Y : Matrix (D × D) (D × D) ℂ, traceAux (X - Y) = traceAux X - traceAux Y :=
      fun X Y ↦ by ext p q; simp [traceAux, Finset.sum_sub_distrib]
    have hsm : ∀ (c : ℂ) (X : Matrix (D × D) (D × D) ℂ), traceAux (c • X) = c • traceAux X :=
      fun c X ↦ by ext p q; simp [traceAux, Finset.mul_sum]
    rw [← hsub, hdiff_big, hsm, hsub]
  have hσ_sep : IsBipartiteSeparable σ := by
    let uVec (r : Fin R) : (Fin k → D) → ℂ := fun x ↦ ∏ i : Fin k, v r (x i)
    let K (r : Fin R) : Matrix D (D × (Fin k → D)) ℂ :=
      Matrix.of fun p q ↦ if p = q.1 then star (uVec r q.2) else 0
    let A (r : Fin R) : Matrix D D ℂ := K r * Φ * (K r)ᴴ
    have hA_entry (r : Fin R) (p q : D) :
        A r p q = (pureTensorPow (v r) k * Matrix.of fun x y ↦ Φ (p, x) (q, y)).trace := by
      have hKF (z : D × (Fin k → D)) :
          (K r * Φ) p z = ∑ x : Fin k → D, star (uVec r x) * Φ (p, x) z := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type,
          Finset.sum_eq_single_of_mem p (Finset.mem_univ _)
          fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [K, Ne.symm ha]]; simp [K]
      rw [show A r p q = ∑ z : D × (Fin k → D), (K r * Φ) p z * (K r)ᴴ z q from Matrix.mul_apply,
        Fintype.sum_prod_type (f := fun z : D × (Fin k → D) ↦ (K r * Φ) p z * (K r)ᴴ z q),
        Finset.sum_eq_single_of_mem q (Finset.mem_univ _)
          fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [Matrix.conjTranspose_apply, K, Ne.symm ha]]
      simp_rw [hKF]
      simp only [Matrix.conjTranspose_apply, K, Matrix.of_apply, ↓reduceIte, star_star,
        Finset.sum_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        pureTensorPow_apply, uVec, Finset.prod_mul_distrib, star_prod]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hS_eq : S_big = ∑ r : Fin R,
        (((Nat.choose (k + Fintype.card D - 1) k : ℝ) * w r : ℝ) : ℂ) •
          (A r ⊗ₖ pureState (v r)) := by
      ext ⟨p, a⟩ ⟨q, b⟩
      simp only [S_big, blockMap, measureAndPrepare, Matrix.of_apply, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.kroneckerMap_apply, smul_eq_mul, Finset.mul_sum,
        Complex.ofReal_mul, Complex.ofReal_natCast, hA_entry]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hσ_eq : σ = ∑ r : Fin R, (((Nat.choose (k + Fintype.card D - 1) k : ℝ) * w r : ℝ) : ℂ) •
        ((A r).partialTraceRight ⊗ₖ (pureState (v r)).partialTraceRight) := by
      dsimp only [σ]; rw [hS_eq]; ext p q
      simp only [traceAux, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        ← traceAux_kronecker]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.mul_sum]
    have hσ_tr : σ.trace = 1 := by
      have h1 := congrArg Matrix.trace hdiff_c
      simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hω_dm.trace, hτ_dm.trace,
        sub_self, mul_zero] at h1; exact (sub_eq_zero.mp h1).symm
    rw [hσ_eq]
    exact isBipartiteSeparable_of_posSemidef_sum
      (fun r ↦ (Nat.choose (k + Fintype.card D - 1) k : ℝ) * w r)
      (fun r ↦ (A r).partialTraceRight) (fun r ↦ (pureState (v r)).partialTraceRight)
      (fun r ↦ mul_nonneg (Nat.cast_nonneg _) (hw₀ r))
      (fun r ↦ (hΦ_dm.posSemidef.mul_mul_conjTranspose_same (K r)).partialTraceRight)
      (fun r ↦ Matrix.isDensityMatrix_iff.mpr
        ⟨(pureState_posSemidef (v r)).partialTraceRight, by
          rw [Matrix.trace_partialTraceRight, (pureState_isDensityMatrix (hv r)).trace]⟩)
      (by rw [← hσ_eq, hσ_tr])
  refine ⟨σ, hσ_sep, ?_⟩
  have hdiff : ω - σ =
      (((Fintype.card S : ℝ) ^ 2) / ((k : ℝ) + (Fintype.card S : ℝ) ^ 2)) • (ω - τ) := by
    rw [hdiff_c]; ext p q
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, D, Fintype.card_prod]
    push_cast; ring
  rw [hdiff, schattenNorm_one_real_smul, abs_of_nonneg (by positivity)]
  calc ((Fintype.card S : ℝ) ^ 2 / ((k : ℝ) + (Fintype.card S : ℝ) ^ 2)) *
        Matrix.schattenNorm 1 (ω - τ)
      ≤ ((Fintype.card S : ℝ) ^ 2 / ((k : ℝ) + (Fintype.card S : ℝ) ^ 2)) * 2 :=
        mul_le_mul_of_nonneg_left
          (schattenNorm_one_sub_le_two_of_isDensityMatrix hω_dm hτ_dm) (by positivity)
    _ = (2 * (Fintype.card S : ℝ) ^ 2) / ((k : ℝ) + (Fintype.card S : ℝ) ^ 2) := by ring

/-- One-sided finite quantum de Finetti theorem with `2 d² / k` bound. -/
theorem finite_quantum_deFinetti_two_div_k {S : Type*} [Fintype S] [DecidableEq S] {k : ℕ}
    (hk : 1 ≤ k) {ω : Matrix (S × S) (S × S) ℂ} (hω : IsDistinguishableExtendible 1 k ω) :
    ∃ σ : Matrix (S × S) (S × S) ℂ,
      IsBipartiteSeparable σ ∧
        Matrix.schattenNorm 1 (ω - σ) ≤ (2 * (Fintype.card S : ℝ) ^ 2) / (k : ℝ) := by
  obtain ⟨σ, hσ, hbd⟩ := finite_quantum_deFinetti_one_sided hk hω
  exact ⟨σ, hσ, hbd.trans (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hk)
    (le_add_of_nonneg_right (sq_nonneg _)))⟩

/-- One-sided finite quantum de Finetti theorem with the `4 d² / k` bound. -/
theorem finite_quantum_deFinetti_four_div_k {S : Type*} [Fintype S] [DecidableEq S] {k : ℕ}
    (hk : 1 ≤ k) {ω : Matrix (S × S) (S × S) ℂ} (hω : IsDistinguishableExtendible 1 k ω) :
    ∃ σ : Matrix (S × S) (S × S) ℂ,
      IsBipartiteSeparable σ ∧
        Matrix.schattenNorm 1 (ω - σ) ≤ (4 * (Fintype.card S : ℝ) ^ 2) / (k : ℝ) := by
  obtain ⟨σ, hσ, hbd⟩ := finite_quantum_deFinetti_two_div_k hk hω
  exact ⟨σ, hσ, hbd.trans (div_le_div_of_nonneg_right
    (by linarith [sq_nonneg (Fintype.card S : ℝ)]) (Nat.cast_nonneg k))⟩

private lemma isBipartiteSeparable_swap {S : Type*} [Fintype S]
    {σ : Matrix (S × S) (S × S) ℂ} (hσ : IsBipartiteSeparable σ) :
    IsBipartiteSeparable (σ.submatrix Prod.swap Prod.swap) := by
  let f : Matrix (S × S) (S × S) ℂ →ₗ[ℝ] Matrix (S × S) (S × S) ℂ :=
    { toFun := fun M ↦ M.submatrix Prod.swap Prod.swap
      map_add' := fun _ _ ↦ by ext p q; simp
      map_smul' := fun _ _ ↦ by ext p q; simp }
  have hmem : f σ ∈ convexHull ℝ (f '' {τ : Matrix (S × S) (S × S) ℂ |
      ∃ (α β : Matrix S S ℂ), α.IsDensityMatrix ∧ β.IsDensityMatrix ∧ τ = α ⊗ₖ β}) := by
    rw [← LinearMap.image_convexHull]; exact Set.mem_image_of_mem f hσ
  refine convexHull_mono ?_ hmem
  rintro _ ⟨_, ⟨α, β, hα, hβ, rfl⟩, rfl⟩
  exact ⟨β, α, hβ, hα, by ext p q; simp [f, Matrix.kroneckerMap_apply, mul_comm]⟩

/-- Two-sided finite quantum de Finetti theorem: every `(n, k)`-extendible bipartite state on
`S × S` (`n, k ≥ 1`) is within trace distance `2 d² / max n k` of a bipartite separable state. -/
theorem finite_quantum_deFinetti_two_sided {S : Type*} [Fintype S] [DecidableEq S] {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) {ω : Matrix (S × S) (S × S) ℂ}
    (hω : IsDistinguishableExtendible n k ω) :
    ∃ σ : Matrix (S × S) (S × S) ℂ,
      IsBipartiteSeparable σ ∧
        Matrix.schattenNorm 1 (ω - σ) ≤ (2 * (Fintype.card S : ℝ) ^ 2) / (max n k : ℝ) := by
  rcases le_total n k with hnk | hkn
  · rw [show (max n k : ℝ) = (k : ℝ) by exact_mod_cast max_eq_right hnk]
    exact finite_quantum_deFinetti_two_div_k hk (hω.mono hn le_rfl)
  · rw [show (max n k : ℝ) = (n : ℝ) by exact_mod_cast max_eq_left hkn]
    obtain ⟨σ', hσ', hbd⟩ := finite_quantum_deFinetti_two_div_k hn (hω.symm.mono hk le_rfl)
    refine ⟨σ'.submatrix Prod.swap Prod.swap, isBipartiteSeparable_swap hσ', ?_⟩
    rw [← schattenNorm_one_submatrix_equiv (ω - σ'.submatrix Prod.swap Prod.swap)
      (Equiv.prodComm S S) (Equiv.prodComm S S)]
    convert hbd using 2; ext p q; simp

/-- Unconditional non-degenerate witness for `IsDistinguishableExtendible`: for all `n, k : ℕ`,
the pure product state `|0, 0⟩⟨0, 0|` on `Fin 2 × Fin 2` is an `(n, k)`-extendible bipartite
density matrix distinct from the maximally mixed state `(1 / 4) • 1`. -/
theorem exists_isDistinguishableExtendible_nondegenerate (n k : ℕ) :
    ∃ ω : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ω.IsDensityMatrix ∧ IsDistinguishableExtendible n k ω ∧ ω ≠ ((1 : ℂ) / 4) • 1 := by
  let e₀ : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  have he₀ : ∑ a : Fin 2, ‖e₀ a‖ ^ 2 = 1 := by simp [e₀]
  have hσ₀ : (pureState e₀).IsDensityMatrix := pureState_isDensityMatrix he₀
  let ω : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pureState e₀ ⊗ₖ pureState e₀
  have hω_dm : ω.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨hσ₀.posSemidef.kronecker hσ₀.posSemidef, by rw [Matrix.trace_kronecker, hσ₀.trace, mul_one]⟩
  have hω_ext : IsDistinguishableExtendible n k ω := by
    refine ⟨Matrix.piKronecker fun _ : Fin n ⊕ Fin k ↦ pureState e₀,
      Matrix.isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.piKronecker fun _ ↦ hσ₀.posSemidef, by
        rw [Matrix.trace_piKronecker]; exact Finset.prod_eq_one fun _ _ ↦ hσ₀.trace⟩,
      fun i j ↦ twoSiteRdm_piKronecker _ (Sum.inl i) (Sum.inr j) (by simp) fun _ _ _ ↦ hσ₀.trace⟩
  have hω_ne : ω ≠ ((1 : ℂ) / 4) • 1 := by
    intro h
    have h0 := congrFun (congrFun h (0, 0)) (0, 0)
    simp only [ω, Matrix.kroneckerMap_apply, pureState_apply, e₀, ↓reduceIte, star_one, mul_one,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at h0
    norm_num at h0
  exact ⟨ω, hω_dm, hω_ext, hω_ne⟩

end Papers.arxiv_2410_08322
