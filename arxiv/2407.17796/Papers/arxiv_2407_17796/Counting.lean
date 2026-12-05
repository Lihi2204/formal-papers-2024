module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murali K. Srinivasan, "Eigenbasis for a
   weighted adjacency matrix associated with the projective geometry $B_q(n)$",
   arXiv:2407.17796, https://arxiv.org/abs/2407.17796. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QFallingFactorial
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
public import Papers.arxiv_2407_17796.Defs

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Combinatorial Counting Identities for $B_q(n)$, $\mathcal{E}_q(n)$, and Kemp's Distribution

Formalizes the Section 1 counting and recurrence results of Srinivasan (`arXiv:2407.17796v1`):
- Exact cardinality $|B_q(n, k)| = \binom{n}{k}_q$ of the $k$-dimensional subspaces of
  $\mathbb{F}_q^n$ (`card_projGeomLevel_eq_qBinom`) and $|B_q(n)| = G_q(n)$
  (`card_submodule_eq_galoisNumber`).
- The three-term $q$-binomial recurrence (`qBinom_recurrence_nsw`) and the Goldman–Rota recurrence
  for Galois numbers (`galoisNumber_recurrence`).
- Cardinality of nontrivial additive characters $|\mathcal{N}_q(n)| = q^n - 1$
  (`card_nontrivialChar_eq`) and inductive counting of the eigenbasis index set
  $|\mathcal{E}_q(n, k)| = \binom{n}{k}_q$ (`card_eigenIndexLevel_eq_qBinom`) and
  $|\mathcal{E}_q(n)| = G_q(n)$ (`card_eigenIndex_eq_galoisNumber`).
- Normalization $\sum_{X \in B_q(n)} \pi(X) = 1$ of Kemp's probability distribution via the
  $q$-binomial theorem (`sum_kempWeight_eq_one`).

## Source correspondence

Source: `main.tex` (`arXiv:2407.17796v1`), Section 1:
- Opening paragraph: `card_projGeomLevel_eq_qBinom`, `card_submodule_eq_galoisNumber`.
- Eq.: `galoisNumber_recurrence`.
- Eq.: `qBinom_recurrence_nsw`.
- Definition of $\mathcal{N}_q(n)$ and $\mathcal{E}_q(n, k)$: `card_nontrivialChar_eq`,
  `card_eigenIndexLevel_eq_qBinom`, `card_eigenIndex_eq_galoisNumber`.
- Normalization equation after Eq.: `sum_kempWeight_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_17796

open scoped BigOperators Papers.arxiv_2407_17796

section ProjGeomCounting

private def snocZeroLin (F : Type*) [Field F] (n : ℕ) :
    (Fin n → F) →ₗ[F] (Fin (n + 1) → F) where
  toFun v := Fin.snoc v 0
  map_add' u v := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c v := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

private lemma snocZeroLin_injective (F : Type*) [Field F] (n : ℕ) :
    Function.Injective (snocZeroLin F n) := by
  intro u v h
  ext j
  simpa [snocZeroLin] using congr_fun h (Fin.castSucc j)

private lemma mem_range_snocZeroLin_iff {F : Type*} [Field F] {n : ℕ} (w : Fin (n + 1) → F) :
    w ∈ LinearMap.range (snocZeroLin F n) ↔ w (Fin.last n) = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    simp [snocZeroLin]
  · intro h
    refine ⟨Fin.init w, ?_⟩
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [snocZeroLin, h]
    · simp [snocZeroLin, Fin.init_def]

private lemma map_snocZeroLin_le_range {F : Type*} [Field F] {n : ℕ}
    (Z : Submodule F (Fin n → F)) :
    Z.map (snocZeroLin F n) ≤ LinearMap.range (snocZeroLin F n) := by
  rintro _ ⟨v, _, rfl⟩
  exact ⟨v, rfl⟩

private def projGeomLevelLeEquiv (F : Type*) [Field F] (n k : ℕ) :
    {X : ProjGeomLevel F (n + 1) (k + 1) // X.1 ≤ LinearMap.range (snocZeroLin F n)} ≃
      ProjGeomLevel F n (k + 1) where
  toFun X :=
    ⟨X.1.1.comap (snocZeroLin F n), by
      have hmap : (X.1.1.comap (snocZeroLin F n)).map (snocZeroLin F n) = X.1.1 := by
        rw [Submodule.map_comap_eq, inf_of_le_right X.2]
      have heq := ((X.1.1.comap (snocZeroLin F n)).equivMapOfInjective
        (snocZeroLin F n) (snocZeroLin_injective F n)).finrank_eq
      rw [heq, hmap, X.1.2]⟩
  invFun Y :=
    ⟨⟨Y.1.map (snocZeroLin F n), by
      rw [← (Y.1.equivMapOfInjective (snocZeroLin F n) (snocZeroLin_injective F n)).finrank_eq,
        Y.2]⟩,
      map_snocZeroLin_le_range Y.1⟩
  left_inv X := by
    ext1
    ext1
    dsimp
    rw [Submodule.map_comap_eq, inf_of_le_right X.2]
  right_inv Y := by
    ext1
    dsimp
    exact Submodule.comap_map_eq_of_injective (snocZeroLin_injective F n) Y.1

private lemma exists_last_eq_one_of_not_le {F : Type*} [Field F] {n : ℕ}
    {X : Submodule F (Fin (n + 1) → F)} (hX : ¬ X ≤ LinearMap.range (snocZeroLin F n)) :
    ∃ w ∈ X, w (Fin.last n) = 1 := by
  obtain ⟨v, hvX, hvH⟩ := IsConcreteLE.not_le_iff_exists.mp hX
  have hv0 : v (Fin.last n) ≠ 0 := mt (mem_range_snocZeroLin_iff v).mpr hvH
  refine ⟨(v (Fin.last n))⁻¹ • v, X.smul_mem _ hvX, ?_⟩
  simp [inv_mul_cancel₀ hv0]

private lemma finrank_inf_range_snocZeroLin {F : Type*} [Field F] {n k : ℕ}
    {X : Submodule F (Fin (n + 1) → F)} (hdim : Module.finrank F X = k + 1)
    (hX : ¬ X ≤ LinearMap.range (snocZeroLin F n)) :
    Module.finrank F ↥(X ⊓ LinearMap.range (snocZeroLin F n)) = k := by
  let φ : X →ₗ[F] F :=
    { toFun := fun x ↦ x.1 (Fin.last n)
      map_add' := fun x y ↦ Pi.add_apply _ _ _
      map_smul' := fun c x ↦ Pi.smul_apply _ _ _ }
  have hrange : LinearMap.range φ = ⊤ := by
    obtain ⟨w, hwX, hw1⟩ := exists_last_eq_one_of_not_le hX
    rw [eq_top_iff]
    intro a _
    refine ⟨a • ⟨w, hwX⟩, ?_⟩
    simp [φ, hw1]
  have hker :
      LinearMap.ker φ = (X ⊓ LinearMap.range (snocZeroLin F n)).comap X.subtype := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.mem_inf, hx, true_and, mem_range_snocZeroLin_iff]
  have hkermap :
      (LinearMap.ker φ).map X.subtype = X ⊓ LinearMap.range (snocZeroLin F n) := by
    rw [hker, Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right inf_le_left]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hkerdim :=
    ((LinearMap.ker φ).equivMapOfInjective X.subtype (Submodule.subtype_injective X)).finrank_eq
  rw [hrange, finrank_top, Module.finrank_self, hkerdim, hkermap, hdim] at hrk
  omega

private def snocOneVec {F : Type*} [Field F] {n : ℕ} (u : Fin n → F) : Fin (n + 1) → F :=
  Fin.snoc u 1

@[simp] private lemma snocOneVec_last {F : Type*} [Field F] {n : ℕ} (u : Fin n → F) :
    snocOneVec u (Fin.last n) = 1 :=
  Fin.snoc_last _ _

private def liftSpanSubmodule {F : Type*} [Field F] {n : ℕ}
    (Z : Submodule F (Fin n → F)) (u : Fin n → F) :
    Submodule F (Fin (n + 1) → F) :=
  Submodule.span F {snocOneVec u} ⊔ Z.map (snocZeroLin F n)

private lemma liftSpanSubmodule_eq_of_sub_mem {F : Type*} [Field F] {n : ℕ}
    {Z : Submodule F (Fin n → F)} {u₁ u₂ : Fin n → F} (h : u₁ - u₂ ∈ Z) :
    liftSpanSubmodule Z u₁ = liftSpanSubmodule Z u₂ := by
  have hdiff : ∀ a b : Fin n → F, a - b ∈ Z → liftSpanSubmodule Z a ≤ liftSpanSubmodule Z b := by
    intro a b hab
    have hsnoc : snocOneVec a = snocOneVec b + snocZeroLin F n (a - b) := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [snocOneVec, snocZeroLin]
    refine sup_le ?_ le_sup_right
    rw [Submodule.span_singleton_le_iff_mem, hsnoc]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
      (Submodule.mem_map_of_mem hab)
  exact le_antisymm (hdiff u₁ u₂ h) (hdiff u₂ u₁ (by simpa using Z.neg_mem h))

private lemma not_liftSpanSubmodule_le {F : Type*} [Field F] {n : ℕ}
    (Z : Submodule F (Fin n → F)) (u : Fin n → F) :
    ¬ liftSpanSubmodule Z u ≤ LinearMap.range (snocZeroLin F n) := by
  intro hle
  have hmem : snocOneVec u ∈ liftSpanSubmodule Z u :=
    Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have h0 : snocOneVec u (Fin.last n) = 0 :=
    (mem_range_snocZeroLin_iff (snocOneVec u)).mp (hle hmem)
  simp at h0

private lemma liftSpanSubmodule_inf_range {F : Type*} [Field F] {n : ℕ}
    (Z : Submodule F (Fin n → F)) (u : Fin n → F) :
    liftSpanSubmodule Z u ⊓ LinearMap.range (snocZeroLin F n) = Z.map (snocZeroLin F n) := by
  refine le_antisymm ?_ (le_inf le_sup_right (map_snocZeroLin_le_range Z))
  intro w ⟨hw1, hw2⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hw1
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hz0 : z (Fin.last n) = 0 :=
    (mem_range_snocZeroLin_iff z).mp (map_snocZeroLin_le_range Z hz)
  have hw0 : (a • snocOneVec u + z) (Fin.last n) = 0 :=
    (mem_range_snocZeroLin_iff (a • snocOneVec u + z)).mp hw2
  have ha0 : a = 0 := by
    simpa only [Pi.add_apply, Pi.smul_apply, snocOneVec_last, smul_eq_mul, mul_one, hz0,
      add_zero] using hw0
  subst ha0
  simpa using hz

private lemma finrank_liftSpanSubmodule {F : Type*} [Field F] {n k : ℕ}
    {Z : Submodule F (Fin n → F)} (hZ : Module.finrank F Z = k) (u : Fin n → F) :
    Module.finrank F (liftSpanSubmodule Z u) = k + 1 := by
  have hdisj : Submodule.span F {snocOneVec u} ⊓ Z.map (snocZeroLin F n) = ⊥ := by
    rw [eq_bot_iff]
    intro w ⟨hw1, hw2⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw1
    have hw0 : (a • snocOneVec u) (Fin.last n) = 0 :=
      (mem_range_snocZeroLin_iff (a • snocOneVec u)).mp (map_snocZeroLin_le_range Z hw2)
    have ha0 : a = 0 := by
      simpa only [Pi.smul_apply, snocOneVec_last, smul_eq_mul, mul_one] using hw0
    subst ha0
    simp
  have hne : snocOneVec u ≠ 0 := by
    intro h0
    have := congr_fun h0 (Fin.last n)
    simp at this
  have hdim :=
    Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span F {snocOneVec u}) (Z.map (snocZeroLin F n))
  rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hne,
    ← (Z.equivMapOfInjective (snocZeroLin F n) (snocZeroLin_injective F n)).finrank_eq, hZ] at hdim
  exact hdim.trans (Nat.add_comm 1 k)

private noncomputable def projGeomLevelNotLeInv {F : Type*} [Field F] {n k : ℕ}
    (Z : ProjGeomLevel F n k) (c : (Fin n → F) ⧸ Z.1) :
    {X : ProjGeomLevel F (n + 1) (k + 1) // ¬ X.1 ≤ LinearMap.range (snocZeroLin F n)} :=
  Quotient.liftOn' c
    (fun u ↦
      ⟨⟨liftSpanSubmodule Z.1 u, finrank_liftSpanSubmodule Z.2 u⟩,
        not_liftSpanSubmodule_le Z.1 u⟩)
    fun u₁ u₂ h ↦ by
      ext1
      ext1
      exact liftSpanSubmodule_eq_of_sub_mem ((Submodule.quotientRel_def Z.1).mp h)

private lemma projGeomLevelNotLeInv_mk {F : Type*} [Field F] {n k : ℕ}
    (Z : ProjGeomLevel F n k) (u : Fin n → F) :
    (projGeomLevelNotLeInv Z (Submodule.Quotient.mk u)).1.1 = liftSpanSubmodule Z.1 u := rfl

private lemma sigma_projGeom_eq {F : Type*} [Field F] {n k : ℕ}
    {Z₁ Z₂ : ProjGeomLevel F n k} {c₁ : (Fin n → F) ⧸ Z₁.1} {c₂ : (Fin n → F) ⧸ Z₂.1}
    (hZ : Z₁.1 = Z₂.1) (hc : hZ ▸ c₁ = c₂) :
    (⟨Z₁, c₁⟩ : Σ Z : ProjGeomLevel F n k, (Fin n → F) ⧸ Z.1) = ⟨Z₂, c₂⟩ := by
  rcases Z₁ with ⟨Z₁, h1⟩
  rcases Z₂ with ⟨Z₂, h2⟩
  dsimp at hZ
  subst hZ
  simpa using hc

private lemma eq_rec_quotient_mk {F : Type*} [Field F] {n : ℕ}
    {Z₁ Z₂ : Submodule F (Fin n → F)} (h : Z₁ = Z₂) (v : Fin n → F) :
    h ▸ (Submodule.Quotient.mk v : (Fin n → F) ⧸ Z₁) = Submodule.Quotient.mk v := by
  subst h
  rfl

private noncomputable def projGeomLevelNotLeEquiv (F : Type*) [Field F] (n k : ℕ) :
    {X : ProjGeomLevel F (n + 1) (k + 1) // ¬ X.1 ≤ LinearMap.range (snocZeroLin F n)} ≃
      Σ Z : ProjGeomLevel F n k, (Fin n → F) ⧸ Z.1 where
  toFun X :=
    let Z : ProjGeomLevel F n k :=
      ⟨(X.1.1 ⊓ LinearMap.range (snocZeroLin F n)).comap (snocZeroLin F n), by
        have hmap :
            ((X.1.1 ⊓ LinearMap.range (snocZeroLin F n)).comap (snocZeroLin F n)).map
              (snocZeroLin F n) = X.1.1 ⊓ LinearMap.range (snocZeroLin F n) := by
          rw [Submodule.map_comap_eq, inf_of_le_right inf_le_right]
        have heq :=
          (((X.1.1 ⊓ LinearMap.range (snocZeroLin F n)).comap (snocZeroLin F n)).equivMapOfInjective
            (snocZeroLin F n) (snocZeroLin_injective F n)).finrank_eq
        rw [heq, hmap]
        exact finrank_inf_range_snocZeroLin X.1.2 X.2⟩
    let w := Classical.choose (exists_last_eq_one_of_not_le X.2)
    ⟨Z, Submodule.Quotient.mk (Fin.init w)⟩
  invFun p := projGeomLevelNotLeInv p.1 p.2
  left_inv X := by
    ext1
    ext1
    dsimp only
    rw [projGeomLevelNotLeInv_mk]
    set w := Classical.choose (exists_last_eq_one_of_not_le X.2)
    have hw : w ∈ X.1.1 ∧ w (Fin.last n) = 1 :=
      Classical.choose_spec (exists_last_eq_one_of_not_le X.2)
    have hsnoc : snocOneVec (Fin.init w) = w := by
      dsimp only [snocOneVec]
      rw [← hw.2, Fin.snoc_init_self]
    have hmap :
        ((X.1.1 ⊓ LinearMap.range (snocZeroLin F n)).comap (snocZeroLin F n)).map
          (snocZeroLin F n) = X.1.1 ⊓ LinearMap.range (snocZeroLin F n) := by
      rw [Submodule.map_comap_eq, inf_of_le_right inf_le_right]
    have heq :=
      (((X.1.1 ⊓ LinearMap.range (snocZeroLin F n)).comap (snocZeroLin F n)).equivMapOfInjective
        (snocZeroLin F n) (snocZeroLin_injective F n)).finrank_eq
    have hdimZ :
        Module.finrank F
          ↥((X.1.1 ⊓ LinearMap.range (snocZeroLin F n)).comap (snocZeroLin F n)) = k := by
      rw [heq, hmap]
      exact finrank_inf_range_snocZeroLin X.1.2 X.2
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · dsimp only [liftSpanSubmodule]
      rw [hsnoc, hmap]
      exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hw.1) inf_le_left
    · rw [finrank_liftSpanSubmodule hdimZ, X.1.2]
  right_inv := by
    rintro ⟨⟨Z, hZ⟩, c⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective Z c
    dsimp only
    have hZeq :
        ((projGeomLevelNotLeInv ⟨Z, hZ⟩ (Submodule.Quotient.mk u)).1.1 ⊓
          LinearMap.range (snocZeroLin F n)).comap (snocZeroLin F n) = Z := by
      rw [projGeomLevelNotLeInv_mk, liftSpanSubmodule_inf_range,
        Submodule.comap_map_eq_of_injective (snocZeroLin_injective F n)]
    set w := Classical.choose
      (exists_last_eq_one_of_not_le (projGeomLevelNotLeInv ⟨Z, hZ⟩ (Submodule.Quotient.mk u)).2)
    have hw :
        w ∈ (projGeomLevelNotLeInv ⟨Z, hZ⟩ (Submodule.Quotient.mk u)).1.1 ∧ w (Fin.last n) = 1 :=
      Classical.choose_spec
        (exists_last_eq_one_of_not_le (projGeomLevelNotLeInv ⟨Z, hZ⟩ (Submodule.Quotient.mk u)).2)
    rw [projGeomLevelNotLeInv_mk] at hw
    have hsubH :
        w - snocOneVec u ∈ liftSpanSubmodule Z u ⊓ LinearMap.range (snocZeroLin F n) := by
      refine ⟨Submodule.sub_mem _ hw.1
          (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)),
        (mem_range_snocZeroLin_iff _).mpr ?_⟩
      simp [hw.2]
    rw [liftSpanSubmodule_inf_range] at hsubH
    have hsubEq : w - snocOneVec u = snocZeroLin F n (Fin.init w - u) := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
        simp [snocOneVec, snocZeroLin, hw.2, Fin.init_def]
    rw [hsubEq] at hsubH
    obtain ⟨z, hzZ, hzeq⟩ := Submodule.mem_map.mp hsubH
    have hmemZ : Fin.init w - u ∈ Z := by
      rw [← snocZeroLin_injective F n hzeq]
      exact hzZ
    have hqeq :
        (Submodule.Quotient.mk (Fin.init w) : (Fin n → F) ⧸ Z) = Submodule.Quotient.mk u :=
      (Submodule.Quotient.eq Z).mpr hmemZ
    exact sigma_projGeom_eq hZeq ((eq_rec_quotient_mk hZeq (Fin.init w)).trans hqeq)

/-- Cardinality of $B_q(n, k)$ equals the Gaussian $q$-binomial coefficient $\binom{n}{k}_q$. -/
theorem card_projGeomLevel_eq_qBinom (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    Fintype.card (ProjGeomLevel F n k) = QAnalogue.qBinom (Fintype.card F) n k := by
  classical
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have : Unique (ProjGeomLevel F 0 0) :=
        { default := ⟨⊥, finrank_bot F _⟩
          uniq := fun X ↦ Subtype.ext Submodule.eq_bot_of_subsingleton }
      simp
    | succ k =>
      have : IsEmpty (ProjGeomLevel F 0 (k + 1)) :=
        ⟨fun X ↦ by
          have hle := X.1.finrank_le
          simp [X.2] at hle⟩
      simp
  | succ n ih =>
    cases k with
    | zero =>
      have : Unique (ProjGeomLevel F (n + 1) 0) :=
        { default := ⟨⊥, finrank_bot F _⟩
          uniq := fun X ↦ Subtype.ext (Submodule.finrank_eq_zero.mp X.2) }
      simp
    | succ k =>
      let P : ProjGeomLevel F (n + 1) (k + 1) → Prop :=
        fun X ↦ X.1 ≤ LinearMap.range (snocZeroLin F n)
      have hsplit :
          Fintype.card (ProjGeomLevel F (n + 1) (k + 1)) =
            Fintype.card {X : ProjGeomLevel F (n + 1) (k + 1) // P X} +
              Fintype.card {X : ProjGeomLevel F (n + 1) (k + 1) // ¬ P X} := by
        rw [← Fintype.card_sum]
        exact Fintype.card_congr (Equiv.sumCompl P).symm
      have hleCard :
          Fintype.card {X : ProjGeomLevel F (n + 1) (k + 1) // P X} =
            QAnalogue.qBinom (Fintype.card F) n (k + 1) := by
        rw [Fintype.card_congr (projGeomLevelLeEquiv F n k), ih (k + 1)]
      have hnotLeCard :
          Fintype.card {X : ProjGeomLevel F (n + 1) (k + 1) // ¬ P X} =
            Fintype.card F ^ (n - k) * QAnalogue.qBinom (Fintype.card F) n k := by
        rw [Fintype.card_congr (projGeomLevelNotLeEquiv F n k), Fintype.card_sigma]
        have hfib :
            ∀ Z : ProjGeomLevel F n k,
              Fintype.card ((Fin n → F) ⧸ Z.1) = Fintype.card F ^ (n - k) := by
          intro Z
          have hdim : Module.finrank F ((Fin n → F) ⧸ Z.1) = n - k := by
            have hq := Submodule.finrank_quotient_add_finrank Z.1
            rw [Module.finrank_fin_fun, Z.2] at hq
            omega
          rw [Module.card_eq_pow_finrank (K := F) (V := (Fin n → F) ⧸ Z.1), hdim]
        simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ih k, mul_comm]
      rw [hsplit, hleCard, hnotLeCard, QAnalogue.qBinom_succ_succ']

private noncomputable def submoduleSigmaLevelEquiv (F : Type*) [Field F] (n : ℕ) :
    Submodule F (Fin n → F) ≃ Σ k : Fin (n + 1), ProjGeomLevel F n k where
  toFun X :=
    ⟨⟨Module.finrank F X, Nat.lt_succ_of_le (by simpa using Submodule.finrank_le X)⟩, ⟨X, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨X, hX⟩⟩
    have hX' : k = Module.finrank F X := hX.symm
    subst hX'
    rfl

/-- Total number of subspaces $|B_q(n)|$ equals the Galois number $G_q(n)$. -/
theorem card_submodule_eq_galoisNumber (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype.card (Submodule F (Fin n → F)) = galoisNumber F n := by
  classical
  rw [Fintype.card_congr (submoduleSigmaLevelEquiv F n), Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun k ↦ Fintype.card (ProjGeomLevel F n k)), galoisNumber_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact card_projGeomLevel_eq_qBinom F n k

end ProjGeomCounting

section Recurrences

/-- Eq.: three-term recurrence for Gaussian $q$-binomial coefficients
$\binom{n + 1}{k}_q = \binom{n}{k}_q + \binom{n}{k - 1}_q + (q^n - 1) \binom{n - 1}{k - 1}_q$
for $n, k \ge 1$. -/
theorem qBinom_recurrence_nsw {A : Type*} [CommRing A] (q : A) {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    QAnalogue.qBinom q (n + 1) k =
      QAnalogue.qBinom q n k + QAnalogue.qBinom q n (k - 1) +
        (q ^ n - 1) * QAnalogue.qBinom q (n - 1) (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hsub : ∀ d : ℕ, d + 1 - 1 = d := fun _ ↦ rfl
  rw [hsub m, hsub r]
  conv_lhs =>
    rw [QAnalogue.qBinom_succ_succ q (m + 1) r, QAnalogue.qBinom_succ_succ' q m r]
  conv_rhs =>
    rw [QAnalogue.qBinom_succ_succ q m r]
  rcases le_or_gt r m with hrm | hmr
  · have hexp : r + 1 + (m - r) = m + 1 := by omega
    calc
      q ^ (r + 1) * (QAnalogue.qBinom q m (r + 1) + q ^ (m - r) * QAnalogue.qBinom q m r) +
          QAnalogue.qBinom q (m + 1) r
        = q ^ (r + 1) * QAnalogue.qBinom q m (r + 1) +
            q ^ (r + 1 + (m - r)) * QAnalogue.qBinom q m r +
            QAnalogue.qBinom q (m + 1) r := by
          rw [mul_add, ← mul_assoc, ← pow_add]
      _ = q ^ (r + 1) * QAnalogue.qBinom q m (r + 1) +
            q ^ (m + 1) * QAnalogue.qBinom q m r +
            QAnalogue.qBinom q (m + 1) r := by
          rw [hexp]
      _ = q ^ (r + 1) * QAnalogue.qBinom q m (r + 1) + QAnalogue.qBinom q m r +
            QAnalogue.qBinom q (m + 1) r +
            (q ^ (m + 1) - 1) * QAnalogue.qBinom q m r := by ring
  · rw [QAnalogue.qBinom_eq_zero_of_lt q hmr]
    ring

private lemma qBinom_recurrence_nsw_nat {q n k : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    QAnalogue.qBinom q (n + 1) k =
      QAnalogue.qBinom q n k + QAnalogue.qBinom q n (k - 1) +
        (q ^ n - 1) * QAnalogue.qBinom q (n - 1) (k - 1) := by
  refine Nat.cast_injective (R := ℤ) ?_
  have hcast := qBinom_recurrence_nsw (q : ℤ) hn hk
  have hpow : (((q ^ n - 1 : ℕ) : ℤ)) = (q : ℤ) ^ n - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow n q hq), Nat.cast_pow, Nat.cast_one]
  simpa only [Nat.cast_add, Nat.cast_mul, hpow, ← Nat.coe_castRingHom,
    QAnalogue.map_qBinom] using hcast

/-- Eq.: the Goldman–Rota recurrence
$G_q(n + 1) = 2 G_q(n) + (q^n - 1) G_q(n - 1)$ for $n \ge 1$. -/
theorem galoisNumber_recurrence (F : Type*) [Field F] [Fintype F] {n : ℕ} (hn : 1 ≤ n) :
    galoisNumber F (n + 1) =
      2 * galoisNumber F n + (Fintype.card F ^ n - 1) * galoisNumber F (n - 1) := by
  let q := Fintype.card F
  have hq : 1 ≤ q := Fintype.card_pos
  rw [galoisNumber_def, Finset.sum_range_succ' _ (n + 1), QAnalogue.qBinom_zero_right]
  have hterm :
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q (n + 1) (k + 1) =
        (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n (k + 1)) +
          (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k) +
          (q ^ n - 1) * ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q (n - 1) k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact qBinom_recurrence_nsw_nat hq hn (by omega : 1 ≤ k + 1)
  have hsum1 :
      (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n (k + 1)) + 1 = galoisNumber F n := by
    rw [Finset.sum_range_succ, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n), add_zero,
      galoisNumber_def, Finset.sum_range_succ', QAnalogue.qBinom_zero_right]
  have hsum2 : ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k = galoisNumber F n :=
    (galoisNumber_def F n).symm
  have hsum3 :
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q (n - 1) k = galoisNumber F (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hsub : m + 1 - 1 = m := rfl
    rw [hsub, galoisNumber_def, Finset.sum_range_succ _ (m + 1),
      QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self m), add_zero]
  rw [hterm, hsum2, hsum3]
  dsimp only [q] at hsum1 ⊢
  omega

end Recurrences

section EigenIndexCounting

/-- Scoped `Fintype` instance on nontrivial characters $\mathcal{N}_q(n)$. -/
noncomputable scoped instance instFintypeNontrivialChar (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (NontrivialChar F n) := by
  classical
  let _ : Fintype (AddChar (Fin n → F) ℂ) := AddChar.instFintype (Fin n → F) ℂ
  exact Subtype.fintype (fun χ : AddChar (Fin n → F) ℂ ↦ χ ≠ 1)

/-- Cardinality of nontrivial additive characters $|\mathcal{N}_q(n)| = q^n - 1$. -/
theorem card_nontrivialChar_eq (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype.card (NontrivialChar F n) = Fintype.card F ^ n - 1 := by
  classical
  let _ : Fintype (AddChar (Fin n → F) ℂ) := AddChar.instFintype (Fin n → F) ℂ
  have hcompl := Fintype.card_subtype_compl (fun χ : AddChar (Fin n → F) ℂ ↦ χ = 1)
  rw [Fintype.card_subtype_eq (1 : AddChar (Fin n → F) ℂ), AddChar.card_eq, Fintype.card_fun,
    Fintype.card_fin] at hcompl
  exact hcompl

/-- Decomposition equivalence $\mathcal{E}_q(0) \simeq \mathrm{Unit}$. -/
@[expose] def eigenIndexZeroEquiv (F : Type*) [Field F] : EigenIndex F 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .nil
  left_inv α := by cases α; rfl
  right_inv _ := rfl

/-- Decomposition equivalence $\mathcal{E}_q(1) \simeq \mathcal{E}_q(0) \oplus \mathcal{E}_q(0)$. -/
@[expose] def eigenIndexOneEquiv (F : Type*) [Field F] :
    EigenIndex F 1 ≃ EigenIndex F 0 ⊕ EigenIndex F 0 where
  toFun
    | .zero β => Sum.inl β
    | .one β => Sum.inr β
  invFun
    | Sum.inl β => .zero β
    | Sum.inr β => .one β
  left_inv α := by cases α <;> rfl
  right_inv x := by cases x <;> rfl

/-- Recursive decomposition of $\mathcal{E}_q(n + 2)$ into zero/one extensions of
$\mathcal{E}_q(n + 1)$ and nontrivial character extensions of $\mathcal{E}_q(n)$. -/
@[expose] def eigenIndexSuccSuccEquiv (F : Type*) [Field F] (n : ℕ) :
    EigenIndex F (n + 2) ≃
      (EigenIndex F (n + 1) ⊕ EigenIndex F (n + 1)) ⊕
        (EigenIndex F n × NontrivialChar F (n + 1)) where
  toFun
    | .zero β => Sum.inl (Sum.inl β)
    | .one β => Sum.inl (Sum.inr β)
    | .char β χ => Sum.inr (β, χ)
  invFun
    | Sum.inl (Sum.inl β) => .zero β
    | Sum.inl (Sum.inr β) => .one β
    | Sum.inr (β, χ) => .char β χ
  left_inv α := by cases α <;> rfl
  right_inv x := by
    rcases x with (β | β) | ⟨β, χ⟩ <;> rfl

/-- Scoped `Fintype` instance on the eigenbasis indexing set $\mathcal{E}_q(n)$. -/
noncomputable scoped instance instFintypeEigenIndex (F : Type*) [Field F] [Fintype F] :
    ∀ n : ℕ, Fintype (EigenIndex F n)
  | 0 => Fintype.ofEquiv Unit (eigenIndexZeroEquiv F).symm
  | 1 =>
    let _ := instFintypeEigenIndex F 0
    Fintype.ofEquiv (EigenIndex F 0 ⊕ EigenIndex F 0) (eigenIndexOneEquiv F).symm
  | n + 2 =>
    let _ := instFintypeEigenIndex F (n + 1)
    let _ := instFintypeEigenIndex F n
    Fintype.ofEquiv
      ((EigenIndex F (n + 1) ⊕ EigenIndex F (n + 1)) ⊕
        (EigenIndex F n × NontrivialChar F (n + 1)))
      (eigenIndexSuccSuccEquiv F n).symm

private def eigenIndexLevelZeroSuccEquiv (F : Type*) [Field F] (n : ℕ) :
    EigenIndexLevel F (n + 1) 0 ≃ EigenIndexLevel F n 0 where
  toFun := fun ⟨α, h⟩ ↦ by
    cases α with
    | zero β => exact ⟨β, h⟩
    | one _ => exact absurd h (Nat.succ_ne_zero _)
    | char _ _ => exact absurd h (Nat.succ_ne_zero _)
  invFun β := ⟨.zero β.1, β.2⟩
  left_inv := fun ⟨α, h⟩ ↦ by
    cases α with
    | zero _ => rfl
    | one _ => exact absurd h (Nat.succ_ne_zero _)
    | char _ _ => exact absurd h (Nat.succ_ne_zero _)
  right_inv := fun ⟨_, _⟩ ↦ rfl

private def eigenIndexLevelSuccSuccEquiv (F : Type*) [Field F] (n k : ℕ) :
    EigenIndexLevel F (n + 2) (k + 1) ≃
      (EigenIndexLevel F (n + 1) (k + 1) ⊕ EigenIndexLevel F (n + 1) k) ⊕
        (EigenIndexLevel F n k × NontrivialChar F (n + 1)) where
  toFun
    | ⟨.zero β, h⟩ => Sum.inl (Sum.inl ⟨β, h⟩)
    | ⟨.one β, h⟩ => Sum.inl (Sum.inr ⟨β, Nat.succ.inj h⟩)
    | ⟨.char β χ, h⟩ => Sum.inr (⟨β, Nat.succ.inj h⟩, χ)
  invFun
    | Sum.inl (Sum.inl β) => ⟨.zero β.1, β.2⟩
    | Sum.inl (Sum.inr β) => ⟨.one β.1, congrArg Nat.succ β.2⟩
    | Sum.inr (β, χ) => ⟨.char β.1 χ, congrArg Nat.succ β.2⟩
  left_inv := fun ⟨α, _⟩ ↦ by cases α <;> rfl
  right_inv x := by
    rcases x with (⟨_, _⟩ | ⟨_, _⟩) | ⟨⟨_, _⟩, _⟩ <;> rfl

/-- Cardinality of the $k$-th slice $|\mathcal{E}_q(n, k)|$ equals $\binom{n}{k}_q$. -/
theorem card_eigenIndexLevel_eq_qBinom (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    Fintype.card (EigenIndexLevel F n k) = QAnalogue.qBinom (Fintype.card F) n k := by
  classical
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases n with _ | _ | n
    · cases k with
      | zero =>
        have : Unique (EigenIndexLevel F 0 0) :=
          { default := ⟨.nil, rfl⟩
            uniq := fun ⟨α, _⟩ ↦ by cases α; rfl }
        simp
      | succ k =>
        have : IsEmpty (EigenIndexLevel F 0 (k + 1)) :=
          ⟨fun ⟨α, h⟩ ↦ by cases α; simp at h⟩
        simp
    · cases k with
      | zero =>
        rw [Fintype.card_congr (eigenIndexLevelZeroSuccEquiv F 0), ih 0 (by omega) 0,
          QAnalogue.qBinom_zero_right, QAnalogue.qBinom_zero_right]
      | succ k =>
        cases k with
        | zero =>
          have h1 : EigenIndexLevel F 1 1 ≃ EigenIndexLevel F 0 0 :=
            { toFun := fun ⟨α, h⟩ ↦
                match α with
                | .zero β => absurd (by cases β; simp at h) Nat.zero_ne_one
                | .one β => ⟨β, Nat.succ.inj h⟩
              invFun := fun ⟨β, h⟩ ↦ ⟨.one β, congrArg Nat.succ h⟩
              left_inv := fun ⟨α, h⟩ ↦ by
                cases α with
                | zero β => cases β; simp at h
                | one _ => rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl }
          rw [Fintype.card_congr h1, ih 0 (by omega) 0]
          simp
        | succ k =>
          have : IsEmpty (EigenIndexLevel F 1 (k + 2)) :=
            ⟨fun ⟨α, h⟩ ↦ by
              have hle := nonzeroCount_le α
              omega⟩
          rw [Fintype.card_of_isEmpty, QAnalogue.qBinom_eq_zero_of_lt _ (by omega)]
    · cases k with
      | zero =>
        rw [Fintype.card_congr (eigenIndexLevelZeroSuccEquiv F (n + 1)), ih (n + 1) (by omega) 0,
          QAnalogue.qBinom_zero_right, QAnalogue.qBinom_zero_right]
      | succ k =>
        rw [Fintype.card_congr (eigenIndexLevelSuccSuccEquiv F n k), Fintype.card_sum,
          Fintype.card_sum, Fintype.card_prod, ih (n + 1) (by omega) (k + 1),
          ih (n + 1) (by omega) k, ih n (by omega) k, card_nontrivialChar_eq, mul_comm,
          qBinom_recurrence_nsw_nat Fintype.card_pos (by omega : 1 ≤ n + 1) (by omega : 1 ≤ k + 1)]
        simp only [Nat.add_sub_cancel]

private def eigenIndexSigmaLevelEquiv (F : Type*) [Field F] (n : ℕ) :
    EigenIndex F n ≃ Σ k : Fin (n + 1), EigenIndexLevel F n k where
  toFun α := ⟨⟨nonzeroCount α, Nat.lt_succ_of_le (nonzeroCount_le α)⟩, ⟨α, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨α, hα⟩⟩
    have hα' : k = nonzeroCount α := hα.symm
    subst hα'
    rfl

/-- Total cardinality of the eigenbasis index set $|\mathcal{E}_q(n)|$ equals $G_q(n)$. -/
theorem card_eigenIndex_eq_galoisNumber (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype.card (EigenIndex F n) = galoisNumber F n := by
  classical
  rw [Fintype.card_congr (eigenIndexSigmaLevelEquiv F n), Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun k ↦ Fintype.card (EigenIndexLevel F n k)), galoisNumber_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact card_eigenIndexLevel_eq_qBinom F n k

end EigenIndexCounting

section KempNormalization

private lemma kempWeight_eq_div (F : Type*) [Field F] [Fintype F] (n : ℕ) (φ : ℝ)
    (X : Submodule F (Fin n → F)) :
    kempWeight F n φ X =
      φ ^ Module.finrank F X * (Fintype.card F : ℝ) ^ (Module.finrank F X).choose 2 /
        kempNorm F n φ := rfl

private lemma qFallingFactorial_one_neg_eq_kempNorm (F : Type*) [Fintype F] (n : ℕ) (φ : ℝ) :
    QAnalogue.qFallingFactorial (Fintype.card F : ℝ) 1 (-φ) n = kempNorm F n φ := by
  induction n with
  | zero => rw [QAnalogue.qFallingFactorial_zero, kempNorm_zero]
  | succ m ih =>
    rw [QAnalogue.qFallingFactorial_succ_right, ih, kempNorm_succ]
    ring

/-- Eq. after: Kemp's weights $\pi(X)$ sum to $1$ over $B_q(n)$ by the
$q$-binomial theorem. -/
theorem sum_kempWeight_eq_one (F : Type*) [Field F] [Fintype F] (n : ℕ) {φ : ℝ} (hφ : 0 < φ) :
    ∑ X : Submodule F (Fin n → F), kempWeight F n φ X = 1 := by
  classical
  let q : ℝ := (Fintype.card F : ℝ)
  have hgroup :
      (∑ X : Submodule F (Fin n → F), kempWeight F n φ X) =
        (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * (φ ^ k * q ^ (k.choose 2))) * (kempNorm F n φ)⁻¹ := by
    rw [Fintype.sum_equiv (submoduleSigmaLevelEquiv F n)
      (fun X ↦ kempWeight F n φ X)
      (fun p ↦ kempWeight F n φ p.2.1) (fun _ ↦ rfl),
      Fintype.sum_sigma,
      Fin.sum_univ_eq_sum_range (fun k ↦ ∑ X : ProjGeomLevel F n k, kempWeight F n φ X.1),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst :
        ∀ X : ProjGeomLevel F n k,
          kempWeight F n φ X.1 = φ ^ k * q ^ (k.choose 2) * (kempNorm F n φ)⁻¹ := by
      intro X
      rw [kempWeight_eq_div, X.2, div_eq_mul_inv]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_projGeomLevel_eq_qBinom]
    have hcast :
        ((QAnalogue.qBinom (Fintype.card F) n k : ℕ) : ℝ) = QAnalogue.qBinom q n k := by
      simpa [q] using QAnalogue.map_qBinom (Nat.castRingHom ℝ) (Fintype.card F) n k
    rw [hcast]
    ring
  have hqbinom :
      (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * (φ ^ k * q ^ (k.choose 2))) =
        kempNorm F n φ := by
    have hff := QAnalogue.qFallingFactorial_eq_sum_qBinom q 1 (-φ) n
    have hprod : QAnalogue.qFallingFactorial q 1 (-φ) n = kempNorm F n φ :=
      qFallingFactorial_one_neg_eq_kempNorm F n φ
    calc
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * (φ ^ k * q ^ (k.choose 2))
        = ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * q ^ (k.choose 2) * QAnalogue.qBinom q n k *
              1 ^ (n - k) * (-φ) ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hneg : (-1 : ℝ) ^ k * (-φ) ^ k = φ ^ k := by
            rw [← mul_pow]
            ring
          rw [one_pow, ← hneg]
          ring
      _ = kempNorm F n φ := by rw [← hff, hprod]
  rw [hgroup, hqbinom, mul_inv_cancel₀ (kempNorm_pos F hφ).ne']

end KempNormalization

end Papers.arxiv_2407_17796
