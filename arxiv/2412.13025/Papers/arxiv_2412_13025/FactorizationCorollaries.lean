module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Eimear Byrne, Andrew
   Fulcher, "The Free Product of $q$-Matroids", arXiv:2412.13025,
   https://arxiv.org/abs/2412.13025, DOI: https://doi.org/10.37236/13647. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13025.PrimaryFactorization
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Factorization Corollaries and the Vámos $q$-Matroid

This module completes Section 4.2 of Alfarano, Byrne, and Fulcher (*The Free Product of
$q$-Matroids*, `arXiv:2412.13025`), building on `PrimaryFactorization`:

- Corollary 4.34 (existence): existence of a factorization into free-irreducible $q$-matroids.
- Corollary 4.35 (`cor:two-prod_isom`): cancellation for two-factor free products.
- Corollary 4.36: supermultiplicativity of the number of isomorphism classes of $q$-matroids on
  $\mathbb{F}_q^n$.
- Definition 4.37 (`def:Vamos`) and Example 4.38 (`ex:vamos_irred`): the Vámos $q$-matroid on
  $F^8$ and the proof that it is free-irreducible.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2412_13025

public section

noncomputable section

universe u

/-! ### 1. Existence of Irreducible Factorization and Cancellation -/

section IrreducibleExistenceAndCancellation

variable {F : Type*} [Field F]

private lemma equiv_subsingleton {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁] [Subsingleton E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂] [Subsingleton E₂]
    (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) : M₁.IsEquiv M₂ := by
  refine ⟨{
    toLinearEquiv :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp
        left_inv := fun x ↦ Subsingleton.elim _ _
        right_inv := fun y ↦ Subsingleton.elim _ _ }
    map_rk' := fun V ↦ by
      rw [Subsingleton.elim V ⊥, Submodule.map_bot, QMatroid.rk_bot, QMatroid.rk_bot] }⟩

private def appendDim {k₁ k₂ : ℕ} (d₁ : Fin k₁ → ℕ) (d₂ : Fin k₂ → ℕ) : Fin (k₁ + k₂) → ℕ :=
  fun i ↦ if h : i.1 < k₁ then d₁ ⟨i.1, h⟩ else d₂ ⟨i.1 - k₁, by omega⟩

private def appendQMatroid {k₁ k₂ : ℕ} {d₁ : Fin k₁ → ℕ} {d₂ : Fin k₂ → ℕ}
    (P : ∀ i : Fin k₁, QMatroid F (Fin (d₁ i) → F))
    (Q : ∀ j : Fin k₂, QMatroid F (Fin (d₂ j) → F)) :
    ∀ i : Fin (k₁ + k₂), QMatroid F (Fin (appendDim d₁ d₂ i) → F) :=
  fun i ↦
    if h : i.1 < k₁ then
      (P ⟨i.1, h⟩).mapEquiv (LinearEquiv.funCongrLeft F F (finCongr (by simp [appendDim, h])))
    else
      (Q ⟨i.1 - k₁, by omega⟩).mapEquiv
        (LinearEquiv.funCongrLeft F F (finCongr (by simp [appendDim, h])))

private lemma appendQMatroid_isEquiv_left {k₁ k₂ : ℕ} {d₁ : Fin k₁ → ℕ} {d₂ : Fin k₂ → ℕ}
    (P : ∀ i : Fin k₁, QMatroid F (Fin (d₁ i) → F))
    (Q : ∀ j : Fin k₂, QMatroid F (Fin (d₂ j) → F)) (i : Fin k₁) :
    (appendQMatroid P Q (Fin.castAdd k₂ i)).IsEquiv (P i) := by
  have h : (Fin.castAdd k₂ i).1 < k₁ := i.isLt
  simp only [appendQMatroid, h, ↓reduceDIte]
  exact ⟨(QMatroid.mapEquivEquiv (P i) _).symm⟩

private lemma appendQMatroid_isEquiv_right {k₁ k₂ : ℕ} {d₁ : Fin k₁ → ℕ} {d₂ : Fin k₂ → ℕ}
    (P : ∀ i : Fin k₁, QMatroid F (Fin (d₁ i) → F))
    (Q : ∀ j : Fin k₂, QMatroid F (Fin (d₂ j) → F)) (j : Fin k₂) :
    (appendQMatroid P Q (Fin.natAdd k₁ j)).IsEquiv (Q j) := by
  have h : ¬ (Fin.natAdd k₁ j).1 < k₁ := by simp
  simp only [appendQMatroid, h, ↓reduceDIte]
  refine QMatroid.IsEquiv.trans
    ⟨(QMatroid.mapEquivEquiv (Q ⟨(Fin.natAdd k₁ j).1 - k₁, by omega⟩) _).symm⟩ ?_
  have hj : (⟨(Fin.natAdd k₁ j).1 - k₁, by omega⟩ : Fin k₂) = j := Fin.ext (by simp)
  generalize (⟨(Fin.natAdd k₁ j).1 - k₁, by omega⟩ : Fin k₂) = j' at hj ⊢
  subst hj
  exact ⟨QMatroid.Equiv.refl _⟩

private lemma isEquiv_freeProduct_subsingleton_right {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂] [Subsingleton E₂]
    (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    M₁.IsEquiv (freeProduct M₁ M₂) := by
  let e : E₁ ≃ₗ[F] (E₁ × E₂) :=
    { toFun := fun x ↦ (x, 0)
      invFun := Prod.fst
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, y⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 y) }
  refine ⟨{ toLinearEquiv := e, map_rk' := fun V ↦ ?_ }⟩
  have hmap : V.map e.toLinearMap = V.prod (⊥ : Submodule F E₂) := by
    ext ⟨x, y⟩
    simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_bot, LinearEquiv.coe_coe]
    exact ⟨fun ⟨a, ha, h⟩ ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨ha, rfl⟩,
      fun ⟨hx, hy⟩ ↦ ⟨x, hx, Prod.ext rfl hy.symm⟩⟩
  rw [hmap, freeProduct_rk_prod_bot]

private lemma finFreeProduct_append_isEquiv {k₁ : ℕ} :
    ∀ {k₂ : ℕ} {d₁ : Fin k₁ → ℕ} {d₂ : Fin k₂ → ℕ}
      (P : ∀ i : Fin k₁, QMatroid F (Fin (d₁ i) → F))
      (Q : ∀ j : Fin k₂, QMatroid F (Fin (d₂ j) → F)),
      (freeProduct (finFreeProduct P) (finFreeProduct Q)).IsEquiv
        (finFreeProduct (appendQMatroid P Q))
  | 0, d₁, d₂, P, Q => by
      have h1 : (freeProduct (finFreeProduct P) (finFreeProduct Q)).IsEquiv (finFreeProduct P) :=
        (isEquiv_freeProduct_subsingleton_right (finFreeProduct P) (finFreeProduct Q)).symm
      refine h1.trans ⟨finFreeProductCongrEquiv fun i ↦ ?_⟩
      exact Classical.choice (appendQMatroid_isEquiv_left P Q i).symm
  | m + 1, d₁, d₂, P, Q => by
      have hQsplit : (finFreeProduct Q).IsEquiv
          (freeProduct (finFreeProduct fun j : Fin m ↦ Q j.castSucc) (Q (Fin.last m))) := by
        rw [finFreeProduct_succ]
        exact ⟨QMatroid.comapEquiv
          (freeProduct (finFreeProduct fun j : Fin m ↦ Q j.castSucc) (Q (Fin.last m)))
          (finSplitLastEquiv (fun i : Fin (m + 1) ↦ Fin (d₂ i) → F))⟩
      have hstep1 :=
        (freeProduct_congr_isEquiv ⟨QMatroid.Equiv.refl (finFreeProduct P)⟩ hQsplit).trans
          (freeProduct_assoc_isEquiv _ _ _).symm
      have hIH := finFreeProduct_append_isEquiv P (fun j : Fin m ↦ Q j.castSucc)
      have hstep2 := freeProduct_congr_isEquiv hIH ⟨QMatroid.Equiv.refl (Q (Fin.last m))⟩
      have hcongr_left : (finFreeProduct (appendQMatroid P (fun j : Fin m ↦ Q j.castSucc))).IsEquiv
          (finFreeProduct fun i : Fin (k₁ + m) ↦ appendQMatroid P Q i.castSucc) := by
        refine ⟨finFreeProductCongrEquiv fun i ↦ Classical.choice ?_⟩
        by_cases h : i.1 < k₁
        · have h1 := appendQMatroid_isEquiv_left P (fun j : Fin m ↦ Q j.castSucc) ⟨i.1, h⟩
          have h2 := appendQMatroid_isEquiv_left P Q ⟨i.1, h⟩
          have heq1 : Fin.castAdd m (⟨i.1, h⟩ : Fin k₁) = i := Fin.ext rfl
          have heq2 : Fin.castAdd (m + 1) (⟨i.1, h⟩ : Fin k₁) = i.castSucc := Fin.ext rfl
          rw [heq1] at h1; rw [heq2] at h2
          exact h1.trans h2.symm
        · have h1 := appendQMatroid_isEquiv_right P (fun j : Fin m ↦ Q j.castSucc)
            ⟨i.1 - k₁, by omega⟩
          have h2 := appendQMatroid_isEquiv_right P Q (⟨i.1 - k₁, by omega⟩ : Fin m).castSucc
          have heq1 : Fin.natAdd k₁ (⟨i.1 - k₁, by omega⟩ : Fin m) = i := Fin.ext (by simp; omega)
          have heq2 : Fin.natAdd k₁ (⟨i.1 - k₁, by omega⟩ : Fin m).castSucc = i.castSucc :=
            Fin.ext (by simp; omega)
          rw [heq1] at h1; rw [heq2] at h2
          exact h1.trans h2.symm
      have hcongr_last : (Q (Fin.last m)).IsEquiv (appendQMatroid P Q (Fin.last (k₁ + m))) := by
        have h2 := (appendQMatroid_isEquiv_right P Q (Fin.last m)).symm
        have heq : Fin.natAdd k₁ (Fin.last m) = Fin.last (k₁ + m) := Fin.ext (by simp)
        rwa [heq] at h2
      have hlast_split :
          (freeProduct (finFreeProduct fun i : Fin (k₁ + m) ↦ appendQMatroid P Q i.castSucc)
            (appendQMatroid P Q (Fin.last (k₁ + m)))).IsEquiv
            (finFreeProduct (appendQMatroid P Q)) := by
        rw [finFreeProduct_succ]
        exact ⟨(QMatroid.comapEquiv
          (freeProduct (finFreeProduct fun i : Fin (k₁ + m) ↦ appendQMatroid P Q i.castSucc)
            (appendQMatroid P Q (Fin.last (k₁ + m))))
          (finSplitLastEquiv (fun i : Fin (k₁ + m + 1) ↦ Fin (appendDim d₁ d₂ i) → F))).symm⟩
      exact (hstep1.trans hstep2).trans
        ((freeProduct_congr_isEquiv hcongr_left hcongr_last).trans hlast_split)

private lemma isEquiv_finFreeProduct_singleton {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (M : QMatroid F E) :
    M.IsEquiv (finFreeProduct (fun _ : Fin 1 ↦ M)) := by
  let e : (Fin 1 → E) ≃ₗ[F] ((Fin 0 → E) × E) := finSplitLastEquiv (fun _ : Fin 1 ↦ E)
  have h1 : M.IsEquiv (freeProduct (QMatroid.trivial F (Fin 0 → E)) M) := by
    let e0 : E ≃ₗ[F] ((Fin 0 → E) × E) :=
      { toFun := fun x ↦ (0, x)
        invFun := Prod.snd
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨f, _⟩ ↦ Prod.ext (Subsingleton.elim 0 f) rfl }
    refine ⟨{ toLinearEquiv := e0, map_rk' := fun V ↦ ?_ }⟩
    have hmap : V.map e0.toLinearMap = (⊤ : Submodule F (Fin 0 → E)).prod V := by
      ext ⟨f, x⟩
      simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_top, true_and,
        LinearEquiv.coe_coe]
      exact ⟨fun ⟨a, ha, h⟩ ↦ by rcases Prod.mk.inj h with ⟨_, rfl⟩; exact ha,
        fun hx ↦ ⟨x, hx, Prod.ext (Subsingleton.elim 0 f) rfl⟩⟩
    rw [hmap, freeProduct_rk_top_prod, QMatroid.rank_def, QMatroid.trivial_rk_apply, zero_add]
  rw [finFreeProduct_succ, finFreeProduct_zero]
  exact h1.trans ⟨(QMatroid.comapEquiv _ e).symm⟩

/-- Every $q$-matroid on a finite-dimensional space admits a factorization into free-irreducible
$q$-matroids on standard coordinate spaces `Fin (d i) → F`. -/
theorem exists_irreducible_factorisation {E : Type u} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (M : QMatroid F E) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (P : ∀ i : Fin k, QMatroid F (Fin (d i) → F)),
      (∀ i, IsFreeIrreducible (P i)) ∧ M.IsEquiv (finFreeProduct P) := by
  suffices h : ∀ (n : ℕ) {E' : Type u} [AddCommGroup E'] [Module F E'] [FiniteDimensional F E']
      (M' : QMatroid F E'), Module.finrank F E' = n →
      ∃ (k : ℕ) (d : Fin k → ℕ) (P : ∀ i : Fin k, QMatroid F (Fin (d i) → F)),
        (∀ i, IsFreeIrreducible (P i)) ∧ M'.IsEquiv (finFreeProduct P) from
    h (Module.finrank F E) M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro E' _ _ _ M' hdim
      by_cases hn0 : n = 0
      · subst hn0
        have : Subsingleton E' := Module.finrank_zero_iff.mp hdim
        exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, equiv_subsingleton M' _⟩
      · have hnt : Nontrivial E' := Module.nontrivial_of_finrank_pos (R := F) (by omega)
        by_cases hIrred : IsFreeIrreducible M'
        · let e : E' ≃ₗ[F] (Fin n → F) :=
            (Module.finBasis F E').equivFun.trans
              (LinearEquiv.funCongrLeft F F (finCongr hdim.symm))
          let P₀ : QMatroid F (Fin n → F) := M'.mapEquiv e
          have hP₀_eq : M'.IsEquiv P₀ := ⟨M'.mapEquivEquiv e⟩
          refine ⟨1, fun _ ↦ n, fun _ ↦ P₀,
            fun _ ↦ (isEquiv_isFreeIrreducible_iff hP₀_eq).mp hIrred,
            hP₀_eq.trans (isEquiv_finFreeProduct_singleton P₀)⟩
        · have hRed : IsFreeReducible M' := by
            rw [isFreeIrreducible_def] at hIrred; push Not at hIrred; exact hIrred hnt
          rw [isFreeReducible_def] at hRed
          rcases hRed with ⟨A, hA0, hAt, hM'eq⟩
          have hdimA_pos : 0 < Module.finrank F A := by
            by_contra h0; exact hA0 (Submodule.finrank_eq_zero.mp (by omega))
          have hdimA_lt : Module.finrank F A < n := by
            have hle := Submodule.finrank_le A
            by_contra hge
            exact hAt (Submodule.eq_top_of_finrank_eq (by omega))
          have hdimQ := Submodule.finrank_quotient_add_finrank A
          obtain ⟨k₁, d₁, P₁, hP₁, hEq₁⟩ := ih (Module.finrank F A) hdimA_lt (M'.restrict A) rfl
          obtain ⟨k₂, d₂, P₂, hP₂, hEq₂⟩ :=
            ih (Module.finrank F (E' ⧸ A)) (by omega) (M'.contract A) rfl
          refine ⟨k₁ + k₂, appendDim d₁ d₂, appendQMatroid P₁ P₂, fun i ↦ ?_,
            hM'eq.trans ((freeProduct_congr_isEquiv hEq₁ hEq₂).trans
              (finFreeProduct_append_isEquiv P₁ P₂))⟩
          by_cases hi : i.1 < k₁
          · have h1 := appendQMatroid_isEquiv_left P₁ P₂ ⟨i.1, hi⟩
            have heq : Fin.castAdd k₂ (⟨i.1, hi⟩ : Fin k₁) = i := Fin.ext rfl
            rw [heq] at h1
            exact (isEquiv_isFreeIrreducible_iff h1).mpr (hP₁ ⟨i.1, hi⟩)
          · have h2 := appendQMatroid_isEquiv_right P₁ P₂ ⟨i.1 - k₁, by omega⟩
            have heq : Fin.natAdd k₁ (⟨i.1 - k₁, by omega⟩ : Fin k₂) = i :=
              Fin.ext (by simp; omega)
            rw [heq] at h2
            exact (isEquiv_isFreeIrreducible_iff h2).mpr (hP₂ ⟨i.1 - k₁, by omega⟩)

private lemma finrank_finFreeProductSpace_fin {k : ℕ} (d : Fin k → ℕ) :
    Module.finrank F (finFreeProductSpace k (fun i ↦ Fin (d i) → F)) = ∑ i : Fin k, d i := by
  simp [Module.finrank_pi_fintype]

private lemma prefix_sum_eq_implies_eq {k₁ k₂ r₁ r₂ : ℕ} {d₁ : Fin k₁ → ℕ} {d₂ : Fin k₂ → ℕ}
    {e₁ : Fin r₁ → ℕ} {e₂ : Fin r₂ → ℕ} (h : k₁ + k₂ = r₁ + r₂)
    (hpos₁ : ∀ i, 0 < d₁ i) (hpos₂ : ∀ i, 0 < d₂ i)
    (hdim : ∀ i : Fin (k₁ + k₂), appendDim d₁ d₂ i = appendDim e₁ e₂ (Fin.cast h i))
    (hsum : ∑ i : Fin k₁, d₁ i = ∑ j : Fin r₁, e₁ j) : k₁ = r₁ := by
  have hsum_eq : ∀ (m : ℕ) (hm : m ≤ k₁ + k₂),
      ∑ i : Fin m, appendDim d₁ d₂ ⟨i.1, by omega⟩ =
        ∑ i : Fin m, appendDim e₁ e₂ ⟨i.1, by omega⟩ := fun m hm ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [Fin.cast] using hdim ⟨i.1, by omega⟩
  have hpref_d : ∑ i : Fin k₁, appendDim d₁ d₂ ⟨i.1, by omega⟩ = ∑ i : Fin k₁, d₁ i :=
    Finset.sum_congr rfl fun i _ ↦ by simp [appendDim, i.isLt]
  have hpref_e : ∑ j : Fin r₁, appendDim e₁ e₂ ⟨j.1, by omega⟩ = ∑ j : Fin r₁, e₁ j :=
    Finset.sum_congr rfl fun j _ ↦ by simp [appendDim, j.isLt]
  have hpos_app : ∀ i : Fin (k₁ + k₂), 0 < appendDim d₁ d₂ i := fun i ↦ by
    by_cases hi : i.1 < k₁
    · simpa [appendDim, hi] using hpos₁ ⟨i.1, hi⟩
    · simpa [appendDim, hi] using hpos₂ ⟨i.1 - k₁, by omega⟩
  have hstrict : ∀ {a b : ℕ} (hab : a < b) (hb : b ≤ k₁ + k₂),
      ∑ i : Fin a, appendDim d₁ d₂ ⟨i.1, by omega⟩ <
        ∑ i : Fin b, appendDim d₁ d₂ ⟨i.1, by omega⟩ := by
    intro a b hab hb
    have hsplit : ∑ i : Fin b, appendDim d₁ d₂ ⟨i.1, by omega⟩ =
        (∑ i : Fin a, appendDim d₁ d₂ ⟨i.1, by omega⟩) +
          ∑ j : Fin (b - a), appendDim d₁ d₂ ⟨a + j.1, by omega⟩ := by
      have hba : a + (b - a) = b := Nat.add_sub_cancel' hab.le
      have hcast : ∑ i : Fin b, appendDim d₁ d₂ ⟨i.1, by omega⟩ =
          ∑ x : Fin (a + (b - a)), appendDim d₁ d₂ ⟨x.1, by omega⟩ :=
        Fintype.sum_equiv (finCongr hba.symm) _ _ (fun _ ↦ rfl)
      rw [hcast, Fin.sum_univ_add]
      rfl
    have hpos_tail : 0 < ∑ j : Fin (b - a), appendDim d₁ d₂ ⟨a + j.1, by omega⟩ := by
      have h0 : 0 < b - a := by omega
      exact Finset.sum_pos (fun j _ ↦ hpos_app _) ⟨⟨0, h0⟩, Finset.mem_univ _⟩
    omega
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hstrict hlt (by omega)
    have h2 := hsum_eq r₁ (by omega)
    omega
  · have h1 := hstrict hgt (by omega)
    have h2 := hsum_eq r₁ (by omega)
    omega

/-- Cancellation for the free product: if `M₁ □ M₂ ≅ N₁ □ N₂` and `dim E₁ = dim E₁'`, then
`M₁ ≅ N₁` and `M₂ ≅ N₂`. -/
theorem freeProduct_isEquiv_cancel {E₁ E₂ E₁' E₂' : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    [AddCommGroup E₁'] [Module F E₁'] [FiniteDimensional F E₁']
    [AddCommGroup E₂'] [Module F E₂'] [FiniteDimensional F E₂']
    {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} {N₁ : QMatroid F E₁'} {N₂ : QMatroid F E₂'}
    (hEq : (freeProduct M₁ M₂).IsEquiv (freeProduct N₁ N₂))
    (hdim : Module.finrank F E₁ = Module.finrank F E₁') :
    M₁.IsEquiv N₁ ∧ M₂.IsEquiv N₂ := by
  obtain ⟨k₁, d₁, P₁, hP₁, hEqP₁⟩ := exists_irreducible_factorisation M₁
  obtain ⟨k₂, d₂, P₂, hP₂, hEqP₂⟩ := exists_irreducible_factorisation M₂
  obtain ⟨r₁, e₁, Q₁, hQ₁, hEqQ₁⟩ := exists_irreducible_factorisation N₁
  obtain ⟨r₂, e₂, Q₂, hQ₂, hEqQ₂⟩ := exists_irreducible_factorisation N₂
  have hMP : (freeProduct M₁ M₂).IsEquiv (finFreeProduct (appendQMatroid P₁ P₂)) :=
    (freeProduct_congr_isEquiv hEqP₁ hEqP₂).trans (finFreeProduct_append_isEquiv P₁ P₂)
  have hMQ : (freeProduct M₁ M₂).IsEquiv (finFreeProduct (appendQMatroid Q₁ Q₂)) :=
    hEq.trans ((freeProduct_congr_isEquiv hEqQ₁ hEqQ₂).trans (finFreeProduct_append_isEquiv Q₁ Q₂))
  have hPirred : ∀ i, IsFreeIrreducible (appendQMatroid P₁ P₂ i) := fun i ↦ by
    by_cases hi : i.1 < k₁
    · have h1 := appendQMatroid_isEquiv_left P₁ P₂ ⟨i.1, hi⟩
      have heq : Fin.castAdd k₂ (⟨i.1, hi⟩ : Fin k₁) = i := Fin.ext rfl
      rw [heq] at h1; exact (isEquiv_isFreeIrreducible_iff h1).mpr (hP₁ _)
    · have h2 := appendQMatroid_isEquiv_right P₁ P₂ ⟨i.1 - k₁, by omega⟩
      have heq : Fin.natAdd k₁ (⟨i.1 - k₁, by omega⟩ : Fin k₂) = i := Fin.ext (by simp; omega)
      rw [heq] at h2; exact (isEquiv_isFreeIrreducible_iff h2).mpr (hP₂ _)
  have hQirred : ∀ j, IsFreeIrreducible (appendQMatroid Q₁ Q₂ j) := fun j ↦ by
    by_cases hj : j.1 < r₁
    · have h1 := appendQMatroid_isEquiv_left Q₁ Q₂ ⟨j.1, hj⟩
      have heq : Fin.castAdd r₂ (⟨j.1, hj⟩ : Fin r₁) = j := Fin.ext rfl
      rw [heq] at h1; exact (isEquiv_isFreeIrreducible_iff h1).mpr (hQ₁ _)
    · have h2 := appendQMatroid_isEquiv_right Q₁ Q₂ ⟨j.1 - r₁, by omega⟩
      have heq : Fin.natAdd r₁ (⟨j.1 - r₁, by omega⟩ : Fin r₂) = j := Fin.ext (by simp; omega)
      rw [heq] at h2; exact (isEquiv_isFreeIrreducible_iff h2).mpr (hQ₂ _)
  obtain ⟨hsum_len, hfac_eq⟩ := unique_irreducible_factorisation (freeProduct M₁ M₂)
    (appendQMatroid P₁ P₂) (appendQMatroid Q₁ Q₂) hPirred hQirred hMP hMQ
  have hdim_eq : ∀ i : Fin (k₁ + k₂), appendDim d₁ d₂ i = appendDim e₁ e₂ (Fin.cast hsum_len i) :=
    fun i ↦ by
      rcases hfac_eq i with ⟨ef⟩
      have hf := ef.toLinearEquiv.finrank_eq
      simpa [Module.finrank_pi_fintype] using hf
  have hsum_d₁ : ∑ i : Fin k₁, d₁ i = Module.finrank F E₁ := by
    rcases hEqP₁ with ⟨e⟩
    rw [e.toLinearEquiv.finrank_eq, finrank_finFreeProductSpace_fin]
  have hsum_e₁ : ∑ j : Fin r₁, e₁ j = Module.finrank F E₁' := by
    rcases hEqQ₁ with ⟨e⟩
    rw [e.toLinearEquiv.finrank_eq, finrank_finFreeProductSpace_fin]
  have hpos_d₁ : ∀ i : Fin k₁, 0 < d₁ i := fun i ↦ by
    have : Nontrivial (Fin (d₁ i) → F) := ((isFreeIrreducible_def _).mp (hP₁ i)).1
    have hpos : 0 < Module.finrank F (Fin (d₁ i) → F) := Module.finrank_pos
    simpa [Module.finrank_pi_fintype] using hpos
  have hpos_d₂ : ∀ i : Fin k₂, 0 < d₂ i := fun i ↦ by
    have : Nontrivial (Fin (d₂ i) → F) := ((isFreeIrreducible_def _).mp (hP₂ i)).1
    have hpos : 0 < Module.finrank F (Fin (d₂ i) → F) := Module.finrank_pos
    simpa [Module.finrank_pi_fintype] using hpos
  have hk₁r₁ : k₁ = r₁ := prefix_sum_eq_implies_eq hsum_len hpos_d₁ hpos_d₂ hdim_eq
    (by omega)
  have hk₂r₂ : k₂ = r₂ := by omega
  subst hk₁r₁; subst hk₂r₂
  have hP₁Q₁ : (finFreeProduct P₁).IsEquiv (finFreeProduct Q₁) := by
    refine ⟨finFreeProductCongrEquiv fun i ↦ Classical.choice ?_⟩
    have h1 := (appendQMatroid_isEquiv_left P₁ P₂ i).symm
    have h2 := hfac_eq (Fin.castAdd k₂ i)
    have h3 := appendQMatroid_isEquiv_left Q₁ Q₂ i
    exact h1.trans (h2.trans h3)
  have hP₂Q₂ : (finFreeProduct P₂).IsEquiv (finFreeProduct Q₂) := by
    refine ⟨finFreeProductCongrEquiv fun j ↦ Classical.choice ?_⟩
    have h1 := (appendQMatroid_isEquiv_right P₁ P₂ j).symm
    have h2 := hfac_eq (Fin.natAdd k₁ j)
    have h3 := appendQMatroid_isEquiv_right Q₁ Q₂ j
    exact h1.trans (h2.trans h3)
  exact ⟨hEqP₁.trans (hP₁Q₁.trans hEqQ₁.symm), hEqP₂.trans (hP₂Q₂.trans hEqQ₂.symm)⟩

end IrreducibleExistenceAndCancellation

/-! ### 2. Supermultiplicativity of Isomorphism Classes -/

section IsomorphismClasses

/-- Setoid on `QMatroid F E` induced by $q$-matroid equivalence `QMatroid.IsEquiv`. -/
def qMatroidEquivSetoid (F E : Type*) [DivisionRing F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] : Setoid (QMatroid F E) where
  r := QMatroid.IsEquiv
  iseqv := ⟨fun _ ↦ ⟨QMatroid.Equiv.refl _⟩, QMatroid.IsEquiv.symm, QMatroid.IsEquiv.trans⟩

/-- The type $\mathcal{M}_{F, n}$ of isomorphism classes of $q$-matroids on `Fin n → F`. -/
def QMatroidIsoClass (F : Type*) [DivisionRing F] (n : ℕ) : Type _ :=
  Quotient (qMatroidEquivSetoid F (Fin n → F))

private def finAddProdEquiv (F : Type*) [DivisionRing F] (n₁ n₂ : ℕ) :
    ((Fin n₁ → F) × (Fin n₂ → F)) ≃ₗ[F] (Fin (n₁ + n₂) → F) where
  toFun p := Fin.append p.1 p.2
  invFun v := (fun i ↦ v (Fin.castAdd n₂ i), fun j ↦ v (Fin.natAdd n₁ j))
  map_add' p q := by
    ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [Fin.append_left,
      Fin.append_right]
  map_smul' c p := by
    ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [Fin.append_left,
      Fin.append_right]
  left_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv v := by
    ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [Fin.append_left,
      Fin.append_right]

/-- The free-product map on isomorphism classes
$\mathcal{M}_{F, n_1} \times \mathcal{M}_{F, n_2} \to \mathcal{M}_{F, n_1 + n_2}$. -/
def qMatroidIsoClassFreeProduct (F : Type*) [Field F] (n₁ n₂ : ℕ) :
    QMatroidIsoClass F n₁ × QMatroidIsoClass F n₂ → QMatroidIsoClass F (n₁ + n₂) :=
  fun p ↦ Quotient.liftOn₂ p.1 p.2
    (fun M₁ M₂ ↦ Quotient.mk (qMatroidEquivSetoid F (Fin (n₁ + n₂) → F))
      ((freeProduct M₁ M₂).mapEquiv (finAddProdEquiv F n₁ n₂)))
    (fun _ _ _ _ h₁ h₂ ↦ Quotient.sound <|
      (QMatroid.IsEquiv.trans ⟨(QMatroid.mapEquivEquiv _ _).symm⟩
        (freeProduct_congr_isEquiv h₁ h₂)).trans ⟨QMatroid.mapEquivEquiv _ _⟩)

/-- Injectivity of the free product on isomorphism classes. -/
theorem qMatroidIsoClassFreeProduct_injective (F : Type*) [Field F] (n₁ n₂ : ℕ) :
    Function.Injective (qMatroidIsoClassFreeProduct F n₁ n₂) := by
  rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hEq
  induction x₁ using Quotient.inductionOn with
  | h M₁ =>
  induction x₂ using Quotient.inductionOn with
  | h M₂ =>
  induction y₁ using Quotient.inductionOn with
  | h N₁ =>
  induction y₂ using Quotient.inductionOn with
  | h N₂ =>
    have hprod : ((freeProduct M₁ M₂).mapEquiv (finAddProdEquiv F n₁ n₂)).IsEquiv
        ((freeProduct N₁ N₂).mapEquiv (finAddProdEquiv F n₁ n₂)) := Quotient.exact hEq
    have hfp : (freeProduct M₁ M₂).IsEquiv (freeProduct N₁ N₂) :=
      (QMatroid.IsEquiv.trans ⟨QMatroid.mapEquivEquiv _ _⟩ hprod).trans
        ⟨(QMatroid.mapEquivEquiv _ _).symm⟩
    obtain ⟨h1, h2⟩ := freeProduct_isEquiv_cancel hfp rfl
    exact Prod.ext (Quotient.sound h1) (Quotient.sound h2)

/-- Supermultiplicativity of isomorphism classes (cardinal form):
`#QMatroidIsoClass F n₁ * #QMatroidIsoClass F n₂ ≤ #QMatroidIsoClass F (n₁ + n₂)`. -/
theorem cardinal_qMatroidIsoClass_mul_le (F : Type*) [Field F] (n₁ n₂ : ℕ) :
    Cardinal.mk (QMatroidIsoClass F n₁) * Cardinal.mk (QMatroidIsoClass F n₂) ≤
      Cardinal.mk (QMatroidIsoClass F (n₁ + n₂)) := by
  have hle := Cardinal.mk_le_of_injective (qMatroidIsoClassFreeProduct_injective F n₁ n₂)
  simpa only [Cardinal.mk_prod, Cardinal.lift_id] using hle

private lemma finite_qMatroid_fin (F : Type*) [DivisionRing F] [Finite F] (n : ℕ) :
    Finite (QMatroid F (Fin n → F)) := by
  have : Finite (Submodule F (Fin n → F)) := Finite.of_injective SetLike.coe SetLike.coe_injective
  refine Finite.of_injective
    (fun M : QMatroid F (Fin n → F) ↦
      fun V : Submodule F (Fin n → F) ↦
        (⟨M.rk V, Nat.lt_succ_of_le (by
          have h := (M.rk_le_rank V).trans M.rank_le_finrank
          simpa [Module.finrank_pi_fintype] using h)⟩ : Fin (n + 1))) ?_
  intro M₁ M₂ hEq
  exact QMatroid.ext_rk fun V ↦ congrArg Fin.val (congrFun hEq V)

/-- Supermultiplicativity of isomorphism classes (finite-field form): over a finite field `F`,
`|\mathcal{M}_{F, n_1}| \cdot |\mathcal{M}_{F, n_2}| \le |\mathcal{M}_{F, n_1 + n_2}|`. -/
theorem natCard_qMatroidIsoClass_mul_le (F : Type*) [Field F] [Finite F] (n₁ n₂ : ℕ) :
    Nat.card (QMatroidIsoClass F n₁) * Nat.card (QMatroidIsoClass F n₂) ≤
      Nat.card (QMatroidIsoClass F (n₁ + n₂)) := by
  have : Finite (QMatroid F (Fin (n₁ + n₂) → F)) := finite_qMatroid_fin F (n₁ + n₂)
  have : Finite (QMatroidIsoClass F (n₁ + n₂)) := Quotient.finite _
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective (qMatroidIsoClassFreeProduct F n₁ n₂)
    (qMatroidIsoClassFreeProduct_injective F n₁ n₂)

end IsomorphismClasses

/-! ### 3. The Vámos $q$-Matroid -/

section VamosQMatroid

variable (F : Type*) [Field F]

private def vamosSupport : Fin 5 → Finset (Fin 8)
  | ⟨0, _⟩ => {0, 1, 2, 3}
  | ⟨1, _⟩ => {0, 1, 4, 5}
  | ⟨2, _⟩ => {2, 3, 4, 5}
  | ⟨3, _⟩ => {2, 3, 6, 7}
  | ⟨4, _⟩ => {4, 5, 6, 7}

private def coordSubspace (S : Finset (Fin 8)) : Submodule F (Fin 8 → F) where
  carrier := {v | ∀ j : Fin 8, j ∉ S → v j = 0}
  zero_mem' _ _ := rfl
  add_mem' hu hv j hj := by simp [hu j hj, hv j hj]
  smul_mem' c _ hv j hj := by simp [hv j hj]

private lemma finrank_coordSubspace (S : Finset (Fin 8)) :
    Module.finrank F (coordSubspace F S) = S.card := by
  classical
  let e : coordSubspace F S ≃ₗ[F] (S → F) :=
    { toFun := fun v i ↦ v.1 i.1
      invFun := fun w ↦ ⟨fun j ↦ if h : j ∈ S then w ⟨j, h⟩ else 0,
        fun j hj ↦ by simp [hj]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| funext fun j ↦ by
        by_cases hj : j ∈ S
        · simp [hj]
        · simp [hj, hv j hj]
      right_inv := fun w ↦ funext fun ⟨j, hj⟩ ↦ by simp [hj] }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    smul_eq_mul, mul_one]

private lemma coordSubspace_inf (S₁ S₂ : Finset (Fin 8)) :
    coordSubspace F S₁ ⊓ coordSubspace F S₂ = coordSubspace F (S₁ ∩ S₂) := by
  ext v
  simp only [Submodule.mem_inf, coordSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Finset.mem_inter, not_and_or]
  exact ⟨fun ⟨h1, h2⟩ j hj ↦ hj.elim (h1 j) (h2 j),
    fun h ↦ ⟨fun j hj ↦ h j (Or.inl hj), fun j hj ↦ h j (Or.inr hj)⟩⟩

private lemma coordSubspace_le_iff (S₁ S₂ : Finset (Fin 8)) :
    coordSubspace F S₁ ≤ coordSubspace F S₂ ↔ S₁ ⊆ S₂ := by
  classical
  refine ⟨fun h j hj₁ ↦ ?_, fun h v hv j hj₂ ↦ hv j (fun hj₁ ↦ hj₂ (h hj₁))⟩
  by_contra hj₂
  have hmem : Pi.single j (1 : F) ∈ coordSubspace F S₁ := fun k hk ↦ by
    have hkj : k ≠ j := fun heq ↦ hk (heq ▸ hj₁)
    simp [Pi.single_eq_of_ne hkj]
  have h0 : (Pi.single j (1 : F) : Fin 8 → F) j = 0 := h hmem j hj₂
  simp at h0

/-- The five distinguished 4-dimensional coordinate subspaces $\mathcal{C}$ of $F^8$ defining the
Vámos $q$-matroid (with supports $\{0,1,2,3\}$, $\{0,1,4,5\}$, $\{2,3,4,5\}$, $\{2,3,6,7\}$,
$\{4,5,6,7\}$). -/
def vamosSubspaces : Fin 5 → Submodule F (Fin 8 → F) :=
  fun i ↦ coordSubspace F (vamosSupport i)

theorem vamosSubspaces_finrank (i : Fin 5) :
    Module.finrank F (vamosSubspaces F i) = 4 := by
  rw [vamosSubspaces, finrank_coordSubspace]
  fin_cases i <;> decide

theorem vamosSubspaces_inter_finrank_le_two {i j : Fin 5} (hij : i ≠ j) :
    Module.finrank F ↥(vamosSubspaces F i ⊓ vamosSubspaces F j) ≤ 2 := by
  rw [vamosSubspaces, vamosSubspaces, coordSubspace_inf, finrank_coordSubspace]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- The five subspaces of `vamosSubspaces F` form an antichain. -/
theorem vamosSubspaces_antichain {i j : Fin 5}
    (hle : vamosSubspaces F i ≤ vamosSubspaces F j) : i = j := by
  rw [vamosSubspaces, vamosSubspaces, coordSubspace_le_iff] at hle
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hle (by decide)

/-- The meet of all five subspaces in `vamosSubspaces F` is `⊥`. -/
theorem vamosSubspaces_iInf_eq_bot : ⨅ i : Fin 5, vamosSubspaces F i = ⊥ := by
  ext v
  simp only [Submodule.mem_iInf, Submodule.mem_bot]
  refine ⟨fun hv ↦ funext fun j ↦ ?_, fun hv _ ↦ hv ▸ Submodule.zero_mem _⟩
  fin_cases j
  · exact hv 4 0 (by decide)
  · exact hv 4 1 (by decide)
  · exact hv 4 2 (by decide)
  · exact hv 4 3 (by decide)
  · exact hv 0 4 (by decide)
  · exact hv 0 5 (by decide)
  · exact hv 0 6 (by decide)
  · exact hv 0 7 (by decide)

/-- The join of all five subspaces in `vamosSubspaces F` is `⊤`. -/
theorem vamosSubspaces_iSup_eq_top : ⨆ i : Fin 5, vamosSubspaces F i = ⊤ := by
  classical
  rw [eq_top_iff]
  intro v _
  have hle : vamosSubspaces F 0 ⊔ vamosSubspaces F 4 ≤ ⨆ i : Fin 5, vamosSubspaces F i :=
    sup_le (le_iSup (vamosSubspaces F) 0) (le_iSup (vamosSubspaces F) 4)
  apply hle
  let v₁ : Fin 8 → F := fun j ↦ if j ∈ vamosSupport 0 then v j else 0
  let v₂ : Fin 8 → F := fun j ↦ if j ∈ vamosSupport 0 then 0 else v j
  have hv₁ : v₁ ∈ vamosSubspaces F 0 := fun j hj ↦ by simp [v₁, hj]
  have hv₂ : v₂ ∈ vamosSubspaces F 4 := fun j hj ↦ by
    have hj0 : j ∈ vamosSupport 0 := by fin_cases j <;> first | decide | exact absurd hj (by decide)
    simp [v₂, hj0]
  have hsum : v₁ + v₂ = v := funext fun j ↦ by
    by_cases hj : j ∈ vamosSupport 0 <;> simp [v₁, v₂, hj]
  rw [← hsum]
  exact Submodule.add_mem_sup hv₁ hv₂

private def vamosRk (A : Submodule F (Fin 8 → F)) : ℕ :=
  if Module.finrank F A ≤ 3 then Module.finrank F A
  else if A ∈ Set.range (vamosSubspaces F) then 3 else 4

private lemma vamosRk_le_min_four (A : Submodule F (Fin 8 → F)) :
    vamosRk F A ≤ min (Module.finrank F A) 4 := by
  simp only [vamosRk]; split_ifs <;> omega

private lemma vamosRk_of_mem {A : Submodule F (Fin 8 → F)} (hA : A ∈ Set.range (vamosSubspaces F)) :
    vamosRk F A = 3 ∧ Module.finrank F A = 4 := by
  rcases hA with ⟨i, rfl⟩
  have hdim := vamosSubspaces_finrank F i
  refine ⟨?_, hdim⟩
  simp only [vamosRk, hdim]
  split_ifs with h1 h2
  · omega
  · rfl
  · exact absurd ⟨i, rfl⟩ h2

private lemma vamosRk_of_not_mem {A : Submodule F (Fin 8 → F)}
    (hA : A ∉ Set.range (vamosSubspaces F)) :
    vamosRk F A = min (Module.finrank F A) 4 := by
  simp only [vamosRk, hA, ↓reduceIte]; split_ifs <;> omega

/-- The Vámos $q$-matroid on $F^8$. -/
def vamosQMatroid : QMatroid F (Fin 8 → F) where
  rk := vamosRk F
  rk_le_finrank A := (vamosRk_le_min_four F A).trans (min_le_left _ _)
  rk_mono A B hAB := by
    have hdim := Submodule.finrank_mono hAB
    by_cases hB : B ∈ Set.range (vamosSubspaces F)
    · obtain ⟨hrB, hdB⟩ := vamosRk_of_mem F hB
      by_cases hA : A ∈ Set.range (vamosSubspaces F)
      · obtain ⟨hrA, _⟩ := vamosRk_of_mem F hA; omega
      · rw [vamosRk_of_not_mem F hA]
        have hlt : Module.finrank F A < Module.finrank F B :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hAB fun h ↦ hA (h ▸ hB))
        omega
    · rw [vamosRk_of_not_mem F hB]
      have hA := vamosRk_le_min_four F A
      omega
  rk_submodular A B := by
    by_cases hAB : A ≤ B
    · rw [sup_eq_right.mpr hAB, inf_eq_left.mpr hAB, add_comm]
    · by_cases hBA : B ≤ A
      · rw [sup_eq_left.mpr hBA, inf_eq_right.mpr hBA]
      · have hsupA : Module.finrank F A < Module.finrank F ↥(A ⊔ B) :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun h ↦
            hBA (h ▸ le_sup_right))
        have hsupB : Module.finrank F B < Module.finrank F ↥(A ⊔ B) :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_right fun h ↦
            hAB (h ▸ le_sup_left))
        have hinfA : Module.finrank F ↥(A ⊓ B) < Module.finrank F A :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun h ↦
            hAB (h ▸ inf_le_right))
        have hinfB : Module.finrank F ↥(A ⊓ B) < Module.finrank F B :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_right fun h ↦
            hBA (h ▸ inf_le_left))
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq A B
        have hsup_le := vamosRk_le_min_four F (A ⊔ B)
        have hinf_le := vamosRk_le_min_four F (A ⊓ B)
        by_cases hA : A ∈ Set.range (vamosSubspaces F) <;>
        by_cases hB : B ∈ Set.range (vamosSubspaces F)
        · rcases hA with ⟨i, rfl⟩; rcases hB with ⟨j, rfl⟩
          have hij : i ≠ j := fun h ↦ hAB (h ▸ le_rfl)
          have hinter := vamosSubspaces_inter_finrank_le_two F hij
          have hrA := (vamosRk_of_mem F ⟨i, rfl⟩).1
          have hrB := (vamosRk_of_mem F ⟨j, rfl⟩).1
          omega
        · obtain ⟨hrA, hdA⟩ := vamosRk_of_mem F hA
          rw [vamosRk_of_not_mem F hB]
          omega
        · obtain ⟨hrB, hdB⟩ := vamosRk_of_mem F hB
          rw [vamosRk_of_not_mem F hA]
          omega
        · rw [vamosRk_of_not_mem F hA, vamosRk_of_not_mem F hB]
          omega

@[simp]
theorem vamosQMatroid_rk_apply (A : Submodule F (Fin 8 → F)) :
    (vamosQMatroid F).rk A =
      if Module.finrank F A ≤ 3 then Module.finrank F A
      else if A ∈ Set.range (vamosSubspaces F) then 3 else 4 := by rfl

/-- Each of the five subspaces in `vamosSubspaces F` is a cyclic flat of `vamosQMatroid F`. -/
theorem vamosQMatroid_isCyclicFlat_mem (i : Fin 5) :
    (vamosQMatroid F).IsCyclicFlat (vamosSubspaces F i) := by
  have hdim := vamosSubspaces_finrank F i
  have hrk : (vamosQMatroid F).rk (vamosSubspaces F i) = 3 := (vamosRk_of_mem F ⟨i, rfl⟩).1
  rw [QMatroid.isCyclicFlat_iff_isFlat_and_isCyclic]
  refine ⟨(QMatroid.isFlat_def _ _).mpr fun x hx ↦ ?_,
    (QMatroid.isCyclic_iff_forall_codim_one _ _).mpr fun W hW hWdim ↦ ?_⟩
  · have hlt : vamosSubspaces F i < vamosSubspaces F i ⊔ F ∙ x :=
      lt_of_le_of_ne le_sup_left fun hEq ↦ hx (hEq ▸ Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self x))
    have hdim_sup : 5 ≤ Module.finrank F ↥(vamosSubspaces F i ⊔ F ∙ x) := by
      have := Submodule.finrank_lt_finrank_of_lt hlt; omega
    have hnot : vamosSubspaces F i ⊔ F ∙ x ∉ Set.range (vamosSubspaces F) := fun ⟨j, hj⟩ ↦ by
      have := vamosSubspaces_finrank F j; rw [hj] at this; omega
    rw [hrk, vamosQMatroid_rk_apply]
    split_ifs <;> omega
  · rw [hrk, vamosQMatroid_rk_apply]
    split_ifs <;> omega

/-- The Vámos $q$-matroid is not uniform. -/
theorem vamosQMatroid_not_isUniform : ¬ IsUniform (vamosQMatroid F) := by
  intro hUnif
  have hD := (isUniform_iff_dLattice_eq_bot_top (vamosQMatroid F)).mp hUnif
  have hmem : vamosSubspaces F 0 ∈ dLattice (vamosQMatroid F) :=
    isCyclicFlat_mem_dLattice (vamosQMatroid_isCyclicFlat_mem F 0)
  rw [hD] at hmem
  have hdim := vamosSubspaces_finrank F 0
  rcases hmem with hbot | htop
  · rw [hbot, finrank_bot] at hdim; omega
  · rw [htop, finrank_top, Module.finrank_pi_fintype] at hdim
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hdim
    omega

/-- The Vámos $q$-matroid is free-irreducible. -/
theorem vamosQMatroid_isFreeIrreducible : IsFreeIrreducible (vamosQMatroid F) := by
  rw [isFreeIrreducible_iff_no_nontrivial_pinchpoint (vamosQMatroid_not_isUniform F)]
  intro P hP
  have hcomp : ∀ i : Fin 5, vamosSubspaces F i ≤ P ∨ P ≤ vamosSubspaces F i := fun i ↦
    ((isPinchpoint_def _ _).mp hP).2 (vamosSubspaces F i)
      (isCyclicFlat_mem_dLattice (vamosQMatroid_isCyclicFlat_mem F i))
  by_cases h1 : ∀ i : Fin 5, P ≤ vamosSubspaces F i
  · exact Or.inl (le_bot_iff.mp (vamosSubspaces_iInf_eq_bot F ▸ le_iInf h1))
  · by_cases h2 : ∀ i : Fin 5, vamosSubspaces F i ≤ P
    · exact Or.inr (top_le_iff.mp (vamosSubspaces_iSup_eq_top F ▸ iSup_le h2))
    · push Not at h1 h2
      rcases h1 with ⟨i, hi⟩
      rcases h2 with ⟨j, hj⟩
      have hiP : vamosSubspaces F i ≤ P := (hcomp i).resolve_right hi
      have hPj : P ≤ vamosSubspaces F j := (hcomp j).resolve_left hj
      have hij : i = j := vamosSubspaces_antichain F (hiP.trans hPj)
      exact absurd (hij ▸ hPj) hi

end VamosQMatroid

end

end

end Papers.arxiv_2412_13025
