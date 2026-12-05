module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliette Favereau, Mathieu Hoyrup, "Local
   generation of tilings: the even bicolor Wang tilesets", arXiv:2411.08939,
   https://arxiv.org/abs/2411.08939. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08939.LatticeAndShifts
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Abel

/-!
# Dynamical Mixing Hierarchy on `ℤ^d` Subshifts

This module formalizes the dynamical mixing properties on `ℤ^d`-subshifts (`IsTransitive`,
`IsStronglyIrreducible`, `IsMixing`, `IsWeaklyMixing`), Furstenberg's return-time filter step and
the shifted-cube `Q_n` characterization of weak mixing, the implication chain
`IsStronglyIrreducible → IsMixing → IsWeaklyMixing → IsTransitive`, and preservation under factor
maps and weak conjugacies under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08939.IsTransitive`, `IsStronglyIrreducible`, `IsMixing`,
  `IsWeaklyMixing`: pattern transitivity, strong irreducibility, mixing, and weak mixing.
* `Papers.arxiv_2411_08939.isTransitive_iff_open`: equivalence of pattern transitivity and open
  topological transitivity over discrete alphabets.
* `Papers.arxiv_2411_08939.isMixing_of_cubeS_independent`: criterion for `IsMixing` via
  independence of shifted cubes `cubeS d k`.
* `Papers.arxiv_2411_08939.IsStronglyIrreducible.isMixing`, `IsMixing.isWeaklyMixing`,
  `IsWeaklyMixing.isTransitive`: dynamical implication hierarchy.
* `Papers.arxiv_2411_08939.isWeaklyMixing_iff_forall_cubeQ_independent`,
  `isWeaklyMixing_of_forall_cubeS_independent`: shifted-cube characterization of weak mixing.
* `Papers.arxiv_2411_08939.IsTransitive.of_isFactorMap`,
  `IsTransitive.of_isSubshiftWeaklyConjugate`, `IsWeaklyMixing.of_isFactorMap`,
  `IsWeaklyMixing.of_isSubshiftWeaklyConjugate`, `IsMixing.of_isFactorMap`,
  `IsMixing.of_isSubshiftWeaklyConjugate`: preservation under factor maps and weak conjugacies.

## Source correspondence

* `arXiv:2411.08939` (`content2.tex`, Section 2.3, Definition 2.1):
  transitivity, strong irreducibility, mixing, weak mixing, shifted-cube characterization,
  implication chain, and invariance under factors and weak conjugacies.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_08939

open Set SymbolicDynamics.FullShift

section DynamicalProperties

variable {d e : ℕ} {α α₁ α₂ : Type*} [TopologicalSpace α]
  [TopologicalSpace α₁] [TopologicalSpace α₂]

/-- A subshift `X ⊆ α^{ℤ^d}` is transitive if every pair of valid finite patterns appears in a
common valid configuration. -/
def IsTransitive (X : Subshift α (Zd d)) : Prop :=
  ∀ (F G : Finset (Zd d)) (π : (↑F : Set (Zd d)) → α) (π' : (↑G : Set (Zd d)) → α),
    IsValidPattern X π → IsValidPattern X π' →
      ∃ p : Zd d, ∃ x ∈ X, AppearsAt π 0 x ∧ AppearsAt π' p x

/-- Over a discrete alphabet, pattern transitivity of `X` is equivalent to topological open-set
transitivity `∀ U V, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty → ∃ p, (U ∩ σ⁻ᵖ(V)).Nonempty`.
-/
theorem isTransitive_iff_open [DiscreteTopology α] {X : Subshift α (Zd d)} :
    IsTransitive X ↔ ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
      ∃ p : Zd d, (U ∩ X.restrictShift p ⁻¹' V).Nonempty := by
  refine ⟨fun htr U V hU hV ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ ↦ ?_, ?_⟩
  · obtain ⟨U', hU'_open, hU'_eq⟩ := isOpen_induced_iff.mp hU
    have hx₀' : x₀.1 ∈ U' := by rw [← hU'_eq] at hx₀; exact hx₀
    obtain ⟨F, u, hu, hF_pi⟩ := isOpen_pi_iff.mp hU'_open x₀.1 hx₀'
    obtain ⟨V', hV'_open, hV'_eq⟩ := isOpen_induced_iff.mp hV
    have hy₀' : y₀.1 ∈ V' := by rw [← hV'_eq] at hy₀; exact hy₀
    obtain ⟨G, v, hv, hG_pi⟩ := isOpen_pi_iff.mp hV'_open y₀.1 hy₀'
    obtain ⟨p, x, hxX, hxF, hxG⟩ := htr F G (fun q ↦ x₀.1 q.1) (fun q ↦ y₀.1 q.1)
      ⟨x₀.1, x₀.2, fun _ ↦ rfl⟩ ⟨y₀.1, y₀.2, fun _ ↦ rfl⟩
    refine ⟨p, ⟨x, hxX⟩, ?_, ?_⟩
    · rw [← hU'_eq]
      exact hF_pi fun i hi ↦ by
        have hxi : x i = x₀.1 i := by simpa using hxF ⟨i, hi⟩
        change x i ∈ u i; rw [hxi]; exact (hu i hi).2
    · change X.restrictShift p ⟨x, hxX⟩ ∈ V
      rw [← hV'_eq]
      exact hG_pi fun j hj ↦ by change x (p + j) ∈ v j; rw [hxG ⟨j, hj⟩]; exact (hv j hj).2
  · intro hopen F G π π' ⟨x₁, hx₁, hπ₁'⟩ ⟨x₂, hx₂, hπ₂'⟩
    obtain ⟨p, x, hxU, hxV⟩ := hopen
      (Subtype.val ⁻¹' patternCylinder π) (Subtype.val ⁻¹' patternCylinder π')
      ((isOpen_patternCylinder F.finite_toSet π).preimage continuous_subtype_val)
      ((isOpen_patternCylinder G.finite_toSet π').preimage continuous_subtype_val)
      ⟨⟨x₁, hx₁⟩, hπ₁'⟩ ⟨⟨x₂, hx₂⟩, hπ₂'⟩
    exact ⟨p, x.1, x.2, by simpa using hxU, hxV⟩

/-- A subshift `X ⊆ α^{ℤ^d}` is strongly irreducible if there exists `n ∈ ℕ` such that all disjoint
regions `F, G ⊆ ℤ^d` with `d(F, G) ≥ n` are independent. -/
def IsStronglyIrreducible (X : Subshift α (Zd d)) : Prop :=
  ∃ n : ℕ, ∀ F G : Set (Zd d), Disjoint F G → HasMinSetDist F G n → AreIndependent X F G

/-- A subshift `X ⊆ α^{ℤ^d}` is mixing if for every diameter bound `m ∈ ℕ`, there exists `n ∈ ℕ`
such that all disjoint regions `F, G ⊆ ℤ^d` with `diam(F) ≤ m`, `diam(G) ≤ m`, and `d(F, G) ≥ n`
are independent. -/
def IsMixing (X : Subshift α (Zd d)) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ F G : Set (Zd d),
    Disjoint F G → HasBoundedDiam F m → HasBoundedDiam G m → HasMinSetDist F G n →
      AreIndependent X F G

/-- Criterion for `IsMixing` via independence of shifted cubes `cubeS d k`. -/
theorem isMixing_of_cubeS_independent {X : Subshift α (Zd d)}
    (h : ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ p : Zd d, N ≤ zdDist p 0 →
      AreIndependent X (cubeS d k : Set (Zd d)) (shiftSet p (cubeS d k : Set (Zd d)))) :
    IsMixing X := by
  intro m
  obtain ⟨N, hN⟩ := h (2 * m + 1) (by omega)
  refine ⟨N, fun F G _ hFd hGd hdist ↦ ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨Set.empty_disjoint G, fun _ _ _ ⟨y, hy, hyG⟩ ↦ ⟨y, hy, fun q ↦ q.2.elim, hyG⟩⟩
  rcases G.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · exact ⟨Set.disjoint_empty F, fun _ _ ⟨x, hx, hxF⟩ _ ↦ ⟨x, hx, hxF, fun q ↦ q.2.elim⟩⟩
  have hsub : ∀ (H : Set (Zd d)) (r₀ : Zd d), r₀ ∈ H → HasBoundedDiam H m →
      H ⊆ shiftSet (r₀ - fun _ ↦ (m : ℤ)) (cubeS d (2 * m + 1) : Set (Zd d)) :=
    fun H r₀ hr₀ hHd p hp ↦ by
      rw [mem_shiftSet_iff, Finset.mem_coe, mem_cubeS_iff]; intro i
      have := (natAbs_sub_le_zdDist p r₀ i).trans (hHd p hp r₀ hr₀)
      change 0 ≤ p i - (r₀ i - (m : ℤ)) ∧ p i - (r₀ i - (m : ℤ)) < (2 * m + 1 : ℕ); omega
  let a : Zd d := p₀ - fun _ ↦ (m : ℤ)
  let b : Zd d := q₀ - fun _ ↦ (m : ℤ)
  have hba : N ≤ zdDist (b - a) 0 := by
    have heq : zdDist (b - a) 0 = zdDist p₀ q₀ := by
      rw [zdDist_comm p₀ q₀]
      have hba_eq : b - a = q₀ - p₀ := by dsimp [a, b]; abel
      rw [hba_eq]; simpa [sub_eq_add_neg, add_comm] using zdDist_add_left (-p₀) q₀ p₀
    exact heq ▸ hdist p₀ hp₀ q₀ hq₀
  have hind := (hN (b - a) hba).shift a
  have hab : a + (b - a) = b := by abel
  rw [← shiftSet_add, hab] at hind
  exact hind.mono (hsub F p₀ hp₀ hFd) (hsub G q₀ hq₀ hGd)

/-- Every strongly irreducible subshift is mixing. -/
theorem IsStronglyIrreducible.isMixing {X : Subshift α (Zd d)} (h : IsStronglyIrreducible X) :
    IsMixing X := by
  rcases h with ⟨n, hn⟩; exact fun _ ↦ ⟨n, fun F G hFG _ _ hdist ↦ hn F G hFG hdist⟩

/-- A subshift `X ⊆ α^{ℤ^d}` is weakly mixing if its Cartesian square `prodSubshift X X` is
transitive. -/
def IsWeaklyMixing (X : Subshift α (Zd d)) : Prop := IsTransitive (prodSubshift X X)

/-- For `d ≥ 1`, every mixing subshift is weakly mixing. -/
theorem IsMixing.isWeaklyMixing {X : Subshift α (Zd d)} (hd : 1 ≤ d) (hmix : IsMixing X) :
    IsWeaklyMixing X := by
  intro F G π π' ⟨z₁, hz₁, hπ⟩ ⟨z₂, hz₂, hπ'⟩
  let M : ℕ := max (F.sup fun q ↦ zdDist q 0) (G.sup fun q ↦ zdDist q 0)
  have hF_le : ∀ q ∈ F, zdDist q 0 ≤ M := fun q hq ↦
    (Finset.le_sup (f := fun r ↦ zdDist r 0) hq).trans (le_max_left _ _)
  have hG_le : ∀ q ∈ G, zdDist q 0 ≤ M := fun q hq ↦
    (Finset.le_sup (f := fun r ↦ zdDist r 0) hq).trans (le_max_right _ _)
  have hF_diam : HasBoundedDiam (F : Set (Zd d)) (2 * M) := fun q₁ hq₁ q₂ hq₂ ↦ by
    have h₁ := hF_le q₁ hq₁; have h₂ : zdDist 0 q₂ ≤ M := zdDist_comm 0 q₂ ▸ hF_le q₂ hq₂
    have htr := zdDist_triangle q₁ 0 q₂; omega
  obtain ⟨n, hn⟩ := hmix (2 * M)
  let p : Zd d := fun _ ↦ (2 * M + n + 1 : ℤ)
  have hG_diam : HasBoundedDiam (shiftSet p (G : Set (Zd d))) (2 * M) := fun r₁ hr₁ r₂ hr₂ ↦ by
    have hg₁ := hG_le (r₁ - p) (mem_shiftSet_iff.mp hr₁)
    have hg₂ : zdDist 0 (r₂ - p) ≤ M := zdDist_comm 0 (r₂ - p) ▸
      hG_le (r₂ - p) (mem_shiftSet_iff.mp hr₂)
    have heq : zdDist r₁ r₂ = zdDist (r₁ - p) (r₂ - p) := by
      simpa [sub_eq_add_neg, add_comm] using (zdDist_add_left (-p) r₁ r₂).symm
    have htr := zdDist_triangle (r₁ - p) 0 (r₂ - p); omega
  have hdist : HasMinSetDist (F : Set (Zd d)) (shiftSet p (G : Set (Zd d))) (n + 1) :=
    fun q hq r hr ↦ by
      let i₀ : Fin d := ⟨0, hd⟩
      have hqi := (natAbs_sub_le_zdDist q 0 i₀).trans (hF_le q hq)
      have hri := (natAbs_sub_le_zdDist (r - p) 0 i₀).trans
        (hG_le (r - p) (mem_shiftSet_iff.mp hr))
      have hqri := natAbs_sub_le_zdDist q r i₀
      have hp₀ : p i₀ = (2 * M + n + 1 : ℤ) := rfl
      change (q i₀ - 0).natAbs ≤ M at hqi; change (r i₀ - p i₀ - 0).natAbs ≤ M at hri; omega
  have hind : AreIndependent X (F : Set (Zd d)) (shiftSet p (G : Set (Zd d))) :=
    hn _ _ (hdist.disjoint_of_pos (by omega)) hF_diam hG_diam fun q hq r hr ↦ by
      have := hdist q hq r hr; omega
  obtain ⟨x, hxX, hxF, hxG⟩ := hind.2
    (fun q ↦ (z₁ q.1).1) (fun r ↦ (shift (-p) (fun s ↦ (z₂ s).1)) r.1)
    ⟨fun s ↦ (z₁ s).1, hz₁.1, fun _ ↦ rfl⟩
    ⟨shift (-p) (fun s ↦ (z₂ s).1), X.mapsTo (-p) hz₂.1, fun _ ↦ rfl⟩
  obtain ⟨y, hyX, hyF, hyG⟩ := hind.2
    (fun q ↦ (z₁ q.1).2) (fun r ↦ (shift (-p) (fun s ↦ (z₂ s).2)) r.1)
    ⟨fun s ↦ (z₁ s).2, hz₁.2, fun _ ↦ rfl⟩
    ⟨shift (-p) (fun s ↦ (z₂ s).2), X.mapsTo (-p) hz₂.2, fun _ ↦ rfl⟩
  refine ⟨p, fun s ↦ (x s, y s), ⟨hxX, hyX⟩, fun q ↦ ?_, fun q ↦ ?_⟩
  · rw [zero_add]; exact (Prod.ext (hxF q) (hyF q)).trans (hπ q)
  · have hpq : p + q.1 ∈ shiftSet p (G : Set (Zd d)) := by simp [q.2]
    have hx' := hxG ⟨p + q.1, hpq⟩; have hy' := hyG ⟨p + q.1, hpq⟩
    simp only [shift_apply, neg_add_cancel_left] at hx' hy'
    exact (Prod.ext hx' hy').trans (hπ' q)

/-- Every weakly mixing subshift is transitive. -/
theorem IsWeaklyMixing.isTransitive {X : Subshift α (Zd d)} (h : IsWeaklyMixing X) :
    IsTransitive X := by
  intro F G π π' ⟨x₁, hx₁, hπ₁⟩ ⟨x₂, hx₂, hπ₂⟩
  obtain ⟨p, z, hz, hz₀, hzp⟩ := h F G (fun q ↦ (π q, π q)) (fun q ↦ (π' q, π' q))
    ⟨fun r ↦ (x₁ r, x₁ r), ⟨hx₁, hx₁⟩, fun q ↦ Prod.ext (hπ₁ q) (hπ₁ q)⟩
    ⟨fun r ↦ (x₂ r, x₂ r), ⟨hx₂, hx₂⟩, fun q ↦ Prod.ext (hπ₂ q) (hπ₂ q)⟩
  exact ⟨p, fun r ↦ (z r).1, hz.1, fun q ↦ congrArg Prod.fst (hz₀ q),
    fun q ↦ congrArg Prod.fst (hzp q)⟩

/-- Furstenberg's return-time filter step for weakly mixing subshifts over discrete alphabets. -/
theorem IsWeaklyMixing.exists_open_return_subset [DiscreteTopology α] {X : Subshift α (Zd d)}
    (hwm : IsWeaklyMixing X) {U₁ V₁ U₂ V₂ : Set X}
    (hU₁ : IsOpen U₁) (hV₁ : IsOpen V₁) (hU₂ : IsOpen U₂) (hV₂ : IsOpen V₂)
    (hU₁ne : U₁.Nonempty) (hV₁ne : V₁.Nonempty) (hU₂ne : U₂.Nonempty) (hV₂ne : V₂.Nonempty) :
    ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧
      ∀ q : Zd d, (A ∩ X.restrictShift q ⁻¹' B).Nonempty →
        (U₁ ∩ X.restrictShift q ⁻¹' V₁).Nonempty ∧ (U₂ ∩ X.restrictShift q ⁻¹' V₂).Nonempty := by
  let e := prodSubshiftHomeomorph X X
  obtain ⟨x₁, hx₁⟩ := hU₁ne; obtain ⟨y₁, hy₁⟩ := hV₁ne
  obtain ⟨x₂, hx₂⟩ := hU₂ne; obtain ⟨y₂, hy₂⟩ := hV₂ne
  obtain ⟨p, z, hzW₁, hzW₂⟩ := isTransitive_iff_open.mp hwm
    (e ⁻¹' (U₁ ×ˢ V₁)) (e ⁻¹' (U₂ ×ˢ V₂))
    ((hU₁.prod hV₁).preimage e.continuous) ((hU₂.prod hV₂).preimage e.continuous)
    ⟨e.symm (x₁, y₁), by simp [hx₁, hy₁]⟩ ⟨e.symm (x₂, y₂), by simp [hx₂, hy₂]⟩
  have hz₁ : (e z).1 ∈ U₁ ∧ (e z).2 ∈ V₁ := hzW₁
  have hz₂ : X.restrictShift p (e z).1 ∈ U₂ ∧ X.restrictShift p (e z).2 ∈ V₂ := by
    have hmem : e ((prodSubshift X X).restrictShift p z) ∈ U₂ ×ˢ V₂ := hzW₂
    rw [prodSubshiftHomeomorph_restrictShift] at hmem
    exact hmem
  refine ⟨U₁ ∩ X.restrictShift p ⁻¹' U₂, V₁ ∩ X.restrictShift p ⁻¹' V₂,
    hU₁.inter (hU₂.preimage (X.continuous_restrictShift p)),
    hV₁.inter (hV₂.preimage (X.continuous_restrictShift p)),
    ⟨(e z).1, hz₁.1, hz₂.1⟩, ⟨(e z).2, hz₁.2, hz₂.2⟩, fun q ⟨w, hwA, hwB⟩ ↦ ?_⟩
  refine ⟨⟨w, hwA.1, hwB.1⟩, ⟨X.restrictShift p w, hwA.2, ?_⟩⟩
  have hcomm : X.restrictShift q (X.restrictShift p w) = X.restrictShift p (X.restrictShift q w) :=
    by rw [← X.restrictShift_add, add_comm, X.restrictShift_add]
  change X.restrictShift q (X.restrictShift p w) ∈ V₂; exact hcomm ▸ hwB.2

private theorem IsWeaklyMixing.exists_open_forall_return [DiscreteTopology α]
    {X : Subshift α (Zd d)} (hwm : IsWeaklyMixing X) :
    ∀ (k : ℕ) (U V : Fin (k + 1) → Set X),
      (∀ i, IsOpen (U i)) → (∀ i, IsOpen (V i)) →
      (∀ i, (U i).Nonempty) → (∀ i, (V i).Nonempty) →
      ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧
        ∀ q : Zd d, (A ∩ X.restrictShift q ⁻¹' B).Nonempty →
          ∀ i : Fin (k + 1), (U i ∩ X.restrictShift q ⁻¹' V i).Nonempty
  | 0, U, V, hU, hV, hUne, hVne =>
      ⟨U 0, V 0, hU 0, hV 0, hUne 0, hVne 0, fun _ hq i ↦ by rw [Fin.eq_zero i]; exact hq⟩
  | k + 1, U, V, hU, hV, hUne, hVne => by
      obtain ⟨A₀, B₀, hA₀, hB₀, hA₀ne, hB₀ne, hIH⟩ :=
        hwm.exists_open_forall_return k (fun i ↦ U i.castSucc) (fun i ↦ V i.castSucc)
          (fun i ↦ hU i.castSucc) (fun i ↦ hV i.castSucc)
          (fun i ↦ hUne i.castSucc) (fun i ↦ hVne i.castSucc)
      obtain ⟨A, B, hA, hB, hAne, hBne, hstep⟩ :=
        hwm.exists_open_return_subset hA₀ hB₀ (hU (Fin.last (k + 1))) (hV (Fin.last (k + 1)))
          hA₀ne hB₀ne (hUne (Fin.last (k + 1))) (hVne (Fin.last (k + 1)))
      exact ⟨A, B, hA, hB, hAne, hBne, fun q hq i ↦
        Fin.lastCases (hstep q hq).2 (fun j ↦ hIH q (hstep q hq).1 j) i⟩

private theorem IsWeaklyMixing.infinite_of_isOpen_nonempty [DiscreteTopology α]
    {X : Subshift α (Zd d)} (hwm : IsWeaklyMixing X) (hnt : Nontrivial X)
    {W : Set X} (hW : IsOpen W) (hWne : W.Nonempty) : W.Infinite := by
  intro hfin
  obtain ⟨x₀, hx₀⟩ := hWne
  have hsing_open : IsOpen ({x₀} : Set X) := by
    have heq : ({x₀} : Set X) = W \ (W \ {x₀}) := by
      ext y; simp only [mem_singleton_iff, mem_sdiff]
      exact ⟨fun h ↦ ⟨h ▸ hx₀, fun ⟨_, hne⟩ ↦ hne h⟩,
        fun ⟨hyW, hnot⟩ ↦ by_contra fun hne ↦ hnot ⟨hyW, hne⟩⟩
    exact heq ▸ hW.sdiff hfin.sdiff.isClosed
  obtain ⟨y₀, hy₀⟩ := exists_ne x₀
  obtain ⟨A, B, hA, hB, hAne, hBne, hret⟩ := hwm.exists_open_return_subset
    hsing_open hsing_open hsing_open isClosed_singleton.isOpen_compl
    (singleton_nonempty x₀) (singleton_nonempty x₀) (singleton_nonempty x₀) ⟨y₀, hy₀⟩
  obtain ⟨q, hq⟩ := isTransitive_iff_open.mp hwm.isTransitive A B hA hB hAne hBne
  rcases hret q hq with ⟨⟨_, rfl, hz₁⟩, ⟨_, rfl, hz₂⟩⟩; exact hz₂ hz₁

private theorem IsWeaklyMixing.exists_return_notMem_finset [DiscreteTopology α]
    {X : Subshift α (Zd d)} (hwm : IsWeaklyMixing X) (hnt : Nontrivial X)
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (S : Finset (Zd d)) : ∃ p : Zd d, p ∉ S ∧ (A ∩ X.restrictShift p ⁻¹' B).Nonempty := by
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀B, hb₀_not⟩ := ((hwm.infinite_of_isOpen_nonempty hnt hB hBne).sdiff
    (S.finite_toSet.image fun q : Zd d ↦ X.restrictShift q a₀)).nonempty
  choose Uq Vq hUq hVq haq hbq hdisjq using fun q : S ↦
    t2_separation (fun heq ↦ hb₀_not ⟨q.1, q.2, heq⟩ : X.restrictShift q.1 a₀ ≠ b₀)
  obtain ⟨p, z, hzA', hzB'⟩ := isTransitive_iff_open.mp hwm.isTransitive
    (A ∩ ⋂ q : S, X.restrictShift q.1 ⁻¹' Uq q) (B ∩ ⋂ q : S, Vq q)
    (hA.inter (isOpen_iInter_of_finite fun q ↦ (hUq q).preimage (X.continuous_restrictShift q.1)))
    (hB.inter (isOpen_iInter_of_finite hVq))
    ⟨a₀, ha₀, mem_iInter.mpr haq⟩ ⟨b₀, hb₀B, mem_iInter.mpr hbq⟩
  exact ⟨p, fun hpS ↦ (hdisjq ⟨p, hpS⟩).le_bot
    ⟨mem_iInter.mp hzA'.2 ⟨p, hpS⟩, mem_iInter.mp hzB'.2 ⟨p, hpS⟩⟩, z, hzA'.1, hzB'.1⟩

/-- For `d ≥ 1` and a finite discrete alphabet `α`, a subshift `X ⊆ α^{ℤ^d}` is weakly mixing if
and only if for every `n ∈ ℕ` there exists `p ∈ ℤ^d` such that `Q_n` and `p + Q_n` are independent.
-/
theorem isWeaklyMixing_iff_forall_cubeQ_independent [DiscreteTopology α] [Finite α]
    (hd : 1 ≤ d) {X : Subshift α (Zd d)} :
    IsWeaklyMixing X ↔
      ∀ n : ℕ, ∃ p : Zd d,
        AreIndependent X (cubeQ d n : Set (Zd d)) (shiftSet p (cubeQ d n : Set (Zd d))) := by
  refine ⟨fun hwm n ↦ ?_, ?_⟩
  · by_cases hnt : Nontrivial X
    · classical
      let Q : Finset (Zd d) := cubeQ d n
      let ValQ := {π : (↑Q : Set (Zd d)) → α // IsValidPattern X π}
      obtain ⟨x₀, _⟩ := exists_pair_ne X
      have hValQ_ne : Nonempty (ValQ × ValQ) :=
        ⟨(⟨fun q ↦ x₀.1 q.1, x₀.1, x₀.2, fun _ ↦ rfl⟩,
          ⟨fun q ↦ x₀.1 q.1, x₀.1, x₀.2, fun _ ↦ rfl⟩)⟩
      obtain ⟨k, ⟨ek⟩⟩ := Finite.exists_equiv_fin (ValQ × ValQ)
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
        rcases k with _ | k'
        · exact (ek hValQ_ne.some).elim0
        · exact ⟨k', rfl⟩
      let pairOf : Fin (k' + 1) → ValQ × ValQ := ek.symm
      obtain ⟨A, B, hA, hB, hAne, hBne, hret⟩ := hwm.exists_open_forall_return k'
        (fun i ↦ Subtype.val ⁻¹' patternCylinder (pairOf i).1.1)
        (fun i ↦ Subtype.val ⁻¹' patternCylinder (pairOf i).2.1)
        (fun _ ↦ (isOpen_patternCylinder Q.finite_toSet _).preimage continuous_subtype_val)
        (fun _ ↦ (isOpen_patternCylinder Q.finite_toSet _).preimage continuous_subtype_val)
        (fun i ↦ by obtain ⟨x, hx, hπ⟩ := (pairOf i).1.2; exact ⟨⟨x, hx⟩, hπ⟩)
        (fun i ↦ by obtain ⟨x, hx, hπ⟩ := (pairOf i).2.2; exact ⟨⟨x, hx⟩, hπ⟩)
      obtain ⟨p, hp_notMem, hp_ret⟩ :=
        hwm.exists_return_notMem_finset hnt hA hB hAne hBne (cubeQ d (2 * n))
      have hdisj : Disjoint (Q : Set (Zd d)) (shiftSet p (Q : Set (Zd d))) :=
        Set.disjoint_left.mpr fun r hrQ hrpQ ↦ hp_notMem <| mem_cubeQ_iff.mpr fun i ↦ by
          have h₁ := mem_cubeQ_iff.mp (Finset.mem_coe.mp hrQ) i
          have h₂ := mem_cubeQ_iff.mp (Finset.mem_coe.mp (mem_shiftSet_iff.mp hrpQ)) i
          have hrpi : (r - p) i = r i - p i := rfl
          rw [hrpi] at h₂; change -(2 * n : ℕ) ≤ p i ∧ p i ≤ (2 * n : ℕ); omega
      refine ⟨p, hdisj, fun π₁ π₂ hπ₁ hπ₂ ↦ ?_⟩
      let π₂' : (↑Q : Set (Zd d)) → α := fun q ↦ π₂ ⟨p + q.1, by simp⟩
      have hπ₂' : IsValidPattern X π₂' := by
        obtain ⟨x₂, hx₂, hx₂π⟩ := hπ₂
        exact ⟨shift p x₂, X.mapsTo p hx₂, fun q ↦ hx₂π ⟨p + q.1, by simp⟩⟩
      let idx : Fin (k' + 1) := ek (⟨π₁, hπ₁⟩, ⟨π₂', hπ₂'⟩)
      have hpair : pairOf idx = (⟨π₁, hπ₁⟩, ⟨π₂', hπ₂'⟩) := ek.symm_apply_apply _
      obtain ⟨w, hwU, hwV⟩ := hret p hp_ret idx
      refine ⟨w.1, w.2, fun q ↦ ?_, fun r ↦ ?_⟩
      · have hwU' : w.1 ∈ patternCylinder (pairOf idx).1.1 := hwU
        rw [hpair] at hwU'; exact hwU' q
      · have hwV' : (X.restrictShift p w).1 ∈ patternCylinder (pairOf idx).2.1 := hwV
        rw [hpair] at hwV'
        have hv := hwV' ⟨r.1 - p, mem_shiftSet_iff.mp r.2⟩
        simp only [Subshift.coe_restrictShift, shift_apply, π₂'] at hv
        have hpr : p + (r.1 - p) = r.1 := by abel
        exact (congrArg w.1 hpr).symm.trans (hv.trans (congrArg π₂ (Subtype.ext hpr)))
    · rw [not_nontrivial_iff_subsingleton] at hnt
      let p : Zd d := fun _ ↦ (2 * n + 1 : ℤ)
      have hdisj : Disjoint (cubeQ d n : Set (Zd d)) (shiftSet p (cubeQ d n : Set (Zd d))) :=
        Set.disjoint_left.mpr fun r hrQ hrpQ ↦ by
          let i₀ : Fin d := ⟨0, hd⟩
          have h₁ := mem_cubeQ_iff.mp (Finset.mem_coe.mp hrQ) i₀
          have h₂ := mem_cubeQ_iff.mp (Finset.mem_coe.mp (mem_shiftSet_iff.mp hrpQ)) i₀
          have hp₀ : p i₀ = (2 * n + 1 : ℤ) := rfl
          have hrpi : (r - p) i₀ = r i₀ - p i₀ := rfl
          rw [hrpi, hp₀] at h₂; omega
      refine ⟨p, hdisj, fun π₁ π₂ ⟨x₁, hx₁, hπ₁⟩ ⟨x₂, hx₂, hπ₂⟩ ↦ ?_⟩
      have hx_eq : x₁ = x₂ := congrArg Subtype.val (Subsingleton.elim (⟨x₁, hx₁⟩ : X) ⟨x₂, hx₂⟩)
      exact ⟨x₁, hx₁, hπ₁, hx_eq ▸ hπ₂⟩
  · intro hcube F G π π' ⟨z₁, hz₁, hπ₁'⟩ ⟨z₂, hz₂, hπ₂'⟩
    let n : ℕ := max (F.sup fun q ↦ zdDist q 0) (G.sup fun q ↦ zdDist q 0)
    have hFQ : (F : Set (Zd d)) ⊆ (cubeQ d n : Set (Zd d)) := fun q hq ↦
      Finset.mem_coe.mpr <| mem_cubeQ_iff_zdDist_zero_le.mpr <|
        (Finset.le_sup (f := fun r ↦ zdDist r 0) (Finset.mem_coe.mp hq)).trans (le_max_left _ _)
    have hGQ : (G : Set (Zd d)) ⊆ (cubeQ d n : Set (Zd d)) := fun q hq ↦
      Finset.mem_coe.mpr <| mem_cubeQ_iff_zdDist_zero_le.mpr <|
        (Finset.le_sup (f := fun r ↦ zdDist r 0) (Finset.mem_coe.mp hq)).trans (le_max_right _ _)
    obtain ⟨p, hind⟩ := hcube n
    obtain ⟨x, hxX, hx₁, hx₂⟩ := hind.2
      (fun q ↦ (z₁ q.1).1) (fun r ↦ (shift (-p) (fun s ↦ (z₂ s).1)) r.1)
      ⟨fun s ↦ (z₁ s).1, hz₁.1, fun _ ↦ rfl⟩
      ⟨shift (-p) (fun s ↦ (z₂ s).1), X.mapsTo (-p) hz₂.1, fun _ ↦ rfl⟩
    obtain ⟨y, hyX, hy₁, hy₂⟩ := hind.2
      (fun q ↦ (z₁ q.1).2) (fun r ↦ (shift (-p) (fun s ↦ (z₂ s).2)) r.1)
      ⟨fun s ↦ (z₁ s).2, hz₁.2, fun _ ↦ rfl⟩
      ⟨shift (-p) (fun s ↦ (z₂ s).2), X.mapsTo (-p) hz₂.2, fun _ ↦ rfl⟩
    refine ⟨p, fun s ↦ (x s, y s), ⟨hxX, hyX⟩, fun q ↦ ?_, fun q ↦ ?_⟩
    · rw [zero_add]; exact (Prod.ext (hx₁ ⟨q.1, hFQ q.2⟩) (hy₁ ⟨q.1, hFQ q.2⟩)).trans (hπ₁' q)
    · have hpq : p + q.1 ∈ shiftSet p (cubeQ d n : Set (Zd d)) := by
        rw [mem_shiftSet_iff, add_sub_cancel_left]; exact hGQ q.2
      have hx' := hx₂ ⟨p + q.1, hpq⟩; have hy' := hy₂ ⟨p + q.1, hpq⟩
      simp only [shift_apply, neg_add_cancel_left] at hx' hy'
      exact (Prod.ext hx' hy').trans (hπ₂' q)

/-- Criterion for `IsWeaklyMixing` via shifted non-negative cubes `S_m = cubeS d m`. -/
theorem isWeaklyMixing_of_forall_cubeS_independent [DiscreteTopology α] [Finite α]
    (hd : 1 ≤ d) {X : Subshift α (Zd d)}
    (h : ∀ m : ℕ, 1 ≤ m → ∃ p : Zd d,
      AreIndependent X (cubeS d m : Set (Zd d)) (shiftSet p (cubeS d m : Set (Zd d)))) :
    IsWeaklyMixing X := by
  rw [isWeaklyMixing_iff_forall_cubeQ_independent hd]; intro n
  obtain ⟨p, hp⟩ := h (2 * n + 1) (by omega)
  let off : Zd d := fun _ ↦ -(n : ℤ)
  have hQ_eq : (cubeQ d n : Set (Zd d)) = shiftSet off (cubeS d (2 * n + 1) : Set (Zd d)) := by
    ext q; rw [mem_shiftSet_iff, Finset.mem_coe, Finset.mem_coe, mem_cubeQ_iff, mem_cubeS_iff]
    exact forall_congr' fun i ↦ by
      change -(n : ℤ) ≤ q i ∧ q i ≤ (n : ℤ) ↔
        0 ≤ q i - -(n : ℤ) ∧ q i - -(n : ℤ) < (2 * n + 1 : ℕ); omega
  exact ⟨p, by rw [hQ_eq, ← shiftSet_add, add_comm p off, shiftSet_add]; exact hp.shift off⟩

/-- Transitivity is preserved under subshift factor maps over discrete alphabets. -/
theorem IsTransitive.of_isFactorMap [DiscreteTopology α₁] [DiscreteTopology α₂]
    {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd d)} {f : X → Y}
    (hX : IsTransitive X) (hf : X.IsFactorMap Y f) : IsTransitive Y := by
  rw [isTransitive_iff_open] at hX ⊢
  intro U V hU hV ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
  obtain ⟨x₁, rfl⟩ := hf.2 y₁; obtain ⟨x₂, rfl⟩ := hf.2 y₂
  obtain ⟨p, x, hxU, hxV⟩ := hX (f ⁻¹' U) (f ⁻¹' V) (hU.preimage hf.1.1) (hV.preimage hf.1.1)
    ⟨x₁, hy₁⟩ ⟨x₂, hy₂⟩
  exact ⟨p, f x, hxU, by change Y.restrictShift p (f x) ∈ V; rw [← hf.1.2 p x]; exact hxV⟩

/-- Transitivity is invariant under weak conjugacy of subshifts over discrete alphabets. -/
theorem IsTransitive.of_isSubshiftWeaklyConjugate [DiscreteTopology α₁] [DiscreteTopology α₂]
    {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd e)}
    (hX : IsTransitive X) (hXY : IsSubshiftWeaklyConjugate X Y) : IsTransitive Y := by
  rcases hXY with ⟨f, φ, hf⟩; rw [isTransitive_iff_open] at hX ⊢
  intro U V hU hV ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
  obtain ⟨q, x, hxU, hxV⟩ := hX (f ⁻¹' U) (f ⁻¹' V) (hU.preimage f.continuous)
    (hV.preimage f.continuous) ⟨f.symm y₁, by simpa using hy₁⟩ ⟨f.symm y₂, by simpa using hy₂⟩
  refine ⟨φ.symm q, f x, hxU, ?_⟩
  change Y.restrictShift (φ.symm q) (f x) ∈ V
  rw [hf (φ.symm q) x, φ.apply_symm_apply]; exact hxV

/-- Weak mixing is preserved under subshift factor maps over discrete alphabets. -/
theorem IsWeaklyMixing.of_isFactorMap [DiscreteTopology α₁] [DiscreteTopology α₂]
    {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd d)} {f : X → Y}
    (hX : IsWeaklyMixing X) (hf : X.IsFactorMap Y f) : IsWeaklyMixing Y := by
  let eX := prodSubshiftHomeomorph X X; let eY := prodSubshiftHomeomorph Y Y
  let F : prodSubshift X X → prodSubshift Y Y := fun z ↦ eY.symm (f (eX z).1, f (eX z).2)
  have hF_cont : Continuous F := by
    have _ : Continuous f := hf.1.1
    exact eY.symm.continuous.comp
      ((hf.1.1.comp (continuous_fst.comp eX.continuous)).prodMk
        (hf.1.1.comp (continuous_snd.comp eX.continuous)))
  refine IsTransitive.of_isFactorMap hX ⟨⟨hF_cont, fun p z ↦ eY.injective ?_⟩, fun w ↦ ?_⟩
  · have h₁ : eY (F ((prodSubshift X X).restrictShift p z)) =
        (f (X.restrictShift p (eX z).1), f (X.restrictShift p (eX z).2)) := by
      simp [F, eX]
    have h₂ : eY ((prodSubshift Y Y).restrictShift p (F z)) =
        (Y.restrictShift p (f (eX z).1), Y.restrictShift p (f (eX z).2)) := by
      rw [prodSubshiftHomeomorph_restrictShift]
      dsimp only [F]
      rw [eY.apply_symm_apply]
    rw [h₁, h₂, hf.1.2, hf.1.2]
  · obtain ⟨x₁, hx₁⟩ := hf.2 (eY w).1; obtain ⟨x₂, hx₂⟩ := hf.2 (eY w).2
    exact ⟨eX.symm (x₁, x₂), by simp [F, hx₁, hx₂]⟩

/-- Weak mixing is invariant under weak conjugacy of subshifts over discrete alphabets. -/
theorem IsWeaklyMixing.of_isSubshiftWeaklyConjugate [DiscreteTopology α₁] [DiscreteTopology α₂]
    {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd e)}
    (hX : IsWeaklyMixing X) (hXY : IsSubshiftWeaklyConjugate X Y) : IsWeaklyMixing Y := by
  rcases hXY with ⟨f, φ, hf⟩
  let eX := prodSubshiftHomeomorph X X; let eY := prodSubshiftHomeomorph Y Y
  let F : prodSubshift X X ≃ₜ prodSubshift Y Y := eX.trans ((f.prodCongr f).trans eY.symm)
  refine IsTransitive.of_isSubshiftWeaklyConjugate hX ⟨F, φ, fun p z ↦ eY.injective ?_⟩
  have h₁ : eY ((prodSubshift Y Y).restrictShift p (F z)) =
      (Y.restrictShift p (f (eX z).1), Y.restrictShift p (f (eX z).2)) := by
    rw [prodSubshiftHomeomorph_restrictShift]
    dsimp only [F, Homeomorph.trans_apply]
    change (Y.restrictShift p (eY (eY.symm (f (eX z).1, f (eX z).2))).1,
      Y.restrictShift p (eY (eY.symm (f (eX z).1, f (eX z).2))).2) = _
    rw [eY.apply_symm_apply]
  have h₂ : eY (F ((prodSubshift X X).restrictShift (φ p) z)) =
      (f (X.restrictShift (φ p) (eX z).1), f (X.restrictShift (φ p) (eX z).2)) := by
    simp [F, eX]
  rw [h₁, h₂, hf p _, hf p _]

/-- Mixing is preserved under subshift factor maps over finite discrete domain alphabets. -/
theorem IsMixing.of_isFactorMap [DiscreteTopology α₁] [Finite α₁] [DiscreteTopology α₂]
    {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd d)} {f : X → Y}
    (hX : IsMixing X) (hf : X.IsFactorMap Y f) : IsMixing Y := by
  rcases (Y : Set (Zd d → α₂)).eq_empty_or_nonempty with hY_emp | ⟨y₀, _⟩
  · exact fun _ ↦ ⟨0, fun F G hFG _ _ _ ↦ ⟨hFG, fun _ _ ⟨y, hy, _⟩ _ ↦ by
      have : y ∈ (Y : Set (Zd d → α₂)) := hy; rw [hY_emp] at this; exact this.elim⟩⟩
  · have : Nonempty α₂ := ⟨y₀ 0⟩
    have _ : Fintype α₁ := Fintype.ofFinite α₁
    obtain ⟨U, loc, hloc⟩ := (Subshift.isMorphism_iff_exists_slidingBlockCode X Y f).mp hf.1
    let R : ℕ := U.sup fun u ↦ zdDist u 0
    have hU_le : ∀ u ∈ U, zdDist u 0 ≤ R := fun u hu ↦ Finset.le_sup (f := fun v ↦ zdDist v 0) hu
    have hdiam : ∀ (H : Set (Zd d)) (m : ℕ), HasBoundedDiam H m →
        HasBoundedDiam {r | ∃ p ∈ H, ∃ u ∈ U, r = p + u} (m + 2 * R) := by
      rintro H m hHd _ ⟨p₁, hp₁, u₁, hu₁, rfl⟩ _ ⟨p₂, hp₂, u₂, hu₂, rfl⟩
      have hp := hHd p₁ hp₁ p₂ hp₂
      have hd₁ : zdDist (p₁ + u₁) p₁ ≤ R := by
        have heq : zdDist (p₁ + u₁) p₁ = zdDist u₁ 0 := by simpa using zdDist_add_left p₁ u₁ 0
        exact heq ▸ hU_le u₁ hu₁
      have hd₂ : zdDist p₂ (p₂ + u₂) ≤ R := by
        have heq : zdDist p₂ (p₂ + u₂) = zdDist 0 u₂ := by simpa using zdDist_add_left p₂ 0 u₂
        rw [heq, zdDist_comm]; exact hU_le u₂ hu₂
      have htr₁ := zdDist_triangle (p₁ + u₁) p₁ (p₂ + u₂)
      have htr₂ := zdDist_triangle p₁ p₂ (p₂ + u₂); omega
    intro m
    obtain ⟨n₀, hn₀⟩ := hX (m + 2 * R)
    refine ⟨n₀ + 2 * R + 1, fun F G _ hFd hGd hdist ↦ ?_⟩
    let F' : Set (Zd d) := {r | ∃ p ∈ F, ∃ u ∈ U, r = p + u}
    let G' : Set (Zd d) := {r | ∃ q ∈ G, ∃ u ∈ U, r = q + u}
    have hFG'dist : HasMinSetDist F' G' (n₀ + 1) := by
      rintro _ ⟨p, hp, u₁, hu₁, rfl⟩ _ ⟨q, hq, u₂, hu₂, rfl⟩
      have hpq := hdist p hp q hq
      have hd₁ : zdDist p (p + u₁) ≤ R := by
        have heq : zdDist p (p + u₁) = zdDist 0 u₁ := by simpa using zdDist_add_left p 0 u₁
        rw [heq, zdDist_comm]; exact hU_le u₁ hu₁
      have hd₂ : zdDist (q + u₂) q ≤ R := by
        have heq : zdDist (q + u₂) q = zdDist u₂ 0 := by simpa using zdDist_add_left q u₂ 0
        exact heq ▸ hU_le u₂ hu₂
      have htr₁ := zdDist_triangle p (p + u₁) q
      have htr₂ := zdDist_triangle (p + u₁) (q + u₂) q; omega
    have hind : AreIndependent X F' G' :=
      hn₀ F' G' (hFG'dist.disjoint_of_pos (by omega)) (hdiam F m hFd) (hdiam G m hGd)
        fun a ha b hb ↦ by have := hFG'dist a ha b hb; omega
    refine ⟨hdist.disjoint_of_pos (by omega), fun π π' ⟨y₁, hy₁, hπ₁⟩ ⟨y₂, hy₂, hπ₂⟩ ↦ ?_⟩
    obtain ⟨x₁, hx₁_eq⟩ := hf.2 ⟨y₁, hy₁⟩; obtain ⟨x₂, hx₂_eq⟩ := hf.2 ⟨y₂, hy₂⟩
    obtain ⟨x, hxX, hxF', hxG'⟩ := hind.2
      (fun r ↦ x₁.1 r.1) (fun r ↦ x₂.1 r.1)
      ⟨x₁.1, x₁.2, fun _ ↦ rfl⟩ ⟨x₂.1, x₂.2, fun _ ↦ rfl⟩
    refine ⟨(f ⟨x, hxX⟩).1, (f ⟨x, hxX⟩).2, fun p ↦ ?_, fun q ↦ ?_⟩
    · have hy₁_loc : slidingBlockCode U loc x₁.1 p.1 = y₁ p.1 := by
        simpa [hloc x₁] using congrArg (fun w : Y ↦ w.1 p.1) hx₁_eq
      rw [hloc ⟨x, hxX⟩, ← hπ₁ p, ← hy₁_loc]
      exact slidingBlockCode_apply_congr loc fun u hu ↦ hxF' ⟨p.1 + u, p.1, p.2, u, hu, rfl⟩
    · have hy₂_loc : slidingBlockCode U loc x₂.1 q.1 = y₂ q.1 := by
        simpa [hloc x₂] using congrArg (fun w : Y ↦ w.1 q.1) hx₂_eq
      rw [hloc ⟨x, hxX⟩, ← hπ₂ q, ← hy₂_loc]
      exact slidingBlockCode_apply_congr loc fun u hu ↦ hxG' ⟨q.1 + u, q.1, q.2, u, hu, rfl⟩

private theorem addMonoidHom_zdDist_bound (ψ : Zd e →+ Zd d) :
    ∃ C : ℕ, ∀ p q : Zd e, zdDist (ψ p) (ψ q) ≤ zdDist p q * C := by
  classical
  let basis : Fin e → Zd e := fun i ↦ Pi.single i 1
  let C : ℕ := ∑ i : Fin e, zdDist (ψ (basis i)) 0
  refine ⟨C, fun p q ↦ ?_⟩
  have hdiff : p - q = ∑ i : Fin e, (p i - q i) • basis i := by
    ext j
    have hev : (∑ i : Fin e, (p i - q i) • basis i) j = ∑ i : Fin e, ((p i - q i) • basis i) j :=
      Finset.sum_apply j Finset.univ _
    rw [hev]
    simp [basis, Pi.single_apply]
  have hψ : ψ p - ψ q = ∑ i : Fin e, (p i - q i) • ψ (basis i) := by
    rw [← map_sub, hdiff, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_zsmul ψ (p i - q i) (basis i)
  rw [zdDist_le_iff]; intro j
  have hj : ((ψ p - ψ q) j).natAbs ≤
      ∑ i : Fin e, (p i - q i).natAbs * ((ψ (basis i)) j).natAbs := by
    rw [hψ, Finset.sum_apply]
    have hsum_j : (∑ i : Fin e, ((p i - q i) • ψ (basis i)) j) =
        ∑ i : Fin e, (p i - q i) * (ψ (basis i)) j := Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hsum_j]
    induction (Finset.univ : Finset (Fin e)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have htri := Int.natAbs_add_le ((p a - q a) * (ψ (basis a)) j)
        (∑ i ∈ s, (p i - q i) * (ψ (basis i)) j)
      rw [Int.natAbs_mul] at htri; omega
  have hterm : ∑ i : Fin e, (p i - q i).natAbs * ((ψ (basis i)) j).natAbs ≤
      ∑ i : Fin e, zdDist p q * zdDist (ψ (basis i)) 0 :=
    Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul (natAbs_sub_le_zdDist p q i)
      (by simpa using natAbs_sub_le_zdDist (ψ (basis i)) 0 j)
  have hfactor : ∑ i : Fin e, zdDist p q * zdDist (ψ (basis i)) 0 = zdDist p q * C :=
    (Finset.mul_sum Finset.univ (fun i ↦ zdDist (ψ (basis i)) 0) (zdDist p q)).symm
  change (ψ p j - ψ q j).natAbs ≤ zdDist p q * C
  exact hj.trans (hterm.trans hfactor.le)

private theorem IsMixing.reindex {X : Subshift α (Zd d)} (hX : IsMixing X) (φ : Zd e ≃+ Zd d) :
    IsMixing (reindexSubshift φ X) := by
  obtain ⟨C₁, hC₁⟩ := addMonoidHom_zdDist_bound φ.toAddMonoidHom
  obtain ⟨C₂, hC₂⟩ := addMonoidHom_zdDist_bound φ.symm.toAddMonoidHom
  intro m
  obtain ⟨n₀, hn₀⟩ := hX (m * C₁)
  refine ⟨n₀ * C₂ + 1, fun F G hFG hFd hGd hdist ↦ ?_⟩
  have hFd' : HasBoundedDiam (φ '' F) (m * C₁) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
    exact (hC₁ p₁ p₂).trans (Nat.mul_le_mul_right C₁ (hFd p₁ hp₁ p₂ hp₂))
  have hGd' : HasBoundedDiam (φ '' G) (m * C₁) := by
    rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
    exact (hC₁ q₁ q₂).trans (Nat.mul_le_mul_right C₁ (hGd q₁ hq₁ q₂ hq₂))
  have hdist' : HasMinSetDist (φ '' F) (φ '' G) n₀ := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩; by_contra hlt
    have hpq_le : zdDist p q ≤ (n₀ - 1) * C₂ := by
      have hsymm := hC₂ (φ p) (φ q)
      simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply] at hsymm
      exact hsymm.trans (Nat.mul_le_mul_right C₂ (by omega))
    have hpq_ge := hdist p hp q hq
    have := Nat.mul_le_mul_right C₂ (Nat.sub_le n₀ 1); omega
  have hind := hn₀ (φ '' F) (φ '' G) (Set.disjoint_image_of_injective φ.injective hFG)
    hFd' hGd' hdist'
  refine ⟨hFG, fun π π' ⟨z₁, hz₁, hπ₁⟩ ⟨z₂, hz₂, hπ₂⟩ ↦ ?_⟩
  obtain ⟨x, hxX, hxF, hxG⟩ := hind.2
    (fun r ↦ z₁ (φ.symm r.1)) (fun r ↦ z₂ (φ.symm r.1))
    ⟨z₁ ∘ φ.symm, hz₁, fun _ ↦ rfl⟩ ⟨z₂ ∘ φ.symm, hz₂, fun _ ↦ rfl⟩
  refine ⟨x ∘ φ, ?_, fun p ↦ ?_, fun q ↦ ?_⟩
  · change (x ∘ φ) ∘ φ.symm ∈ X
    have heq : (x ∘ φ) ∘ φ.symm = x := funext fun r ↦ congrArg x (φ.apply_symm_apply r)
    rw [heq]; exact hxX
  · have hv := hxF ⟨φ p.1, mem_image_of_mem φ p.2⟩
    simp only [φ.symm_apply_apply] at hv; exact hv.trans (hπ₁ p)
  · have hv := hxG ⟨φ q.1, mem_image_of_mem φ q.2⟩
    simp only [φ.symm_apply_apply] at hv; exact hv.trans (hπ₂ q)

/-- Mixing is invariant under weak conjugacy over finite discrete alphabets. -/
theorem IsMixing.of_isSubshiftWeaklyConjugate [DiscreteTopology α₁] [Finite α₁]
    [DiscreteTopology α₂] {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd e)}
    (hX : IsMixing X) (hXY : IsSubshiftWeaklyConjugate X Y) : IsMixing Y := by
  rcases hXY with ⟨f, φ, hf⟩
  exact (hX.reindex φ).of_isFactorMap (subshiftEquivOfWeakConjugacy f φ hf).isFactorMap

end DynamicalProperties

end Papers.arxiv_2411_08939
