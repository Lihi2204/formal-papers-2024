module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "Weak
   Freiman isomorphisms and sequencings of small sets", arXiv:2407.15785v2,
   https://arxiv.org/abs/2407.15785v2, DOI: https://doi.org/10.1016/j.disc.2026.115077. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15785.Defs
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Papers.arxiv_2407_15785.Cramer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Determinant Bounds and Weak Freiman Rectification for Modular Semidirect Products

Formalization of the `{0, 1}`-determinant bound and semidirect weak Freiman rectification:
- `abs_det_le_factorial_div_two`: determinant bound `|det M| ≤ n! / 2` for `n ≥ 2` `{0, 1}`
  matrices over `ℤ`.
- `exists_areFullWeakMulFreimanIso_semidirect_int_aux` and
  `exists_areFullWeakMulFreimanIso_semidirect_int`: full weak Freiman isomorphism from a
  `1`-free finite subset `S ⊆ (Multiplicative (ZMod m)) ⋊[φ] H` with `HasSignAction φ` into
  `(Multiplicative ℤ) ⋊[signLift φ hφ] H` whenever every prime factor of `m` exceeds `|S|!`.
-/

public section

namespace Papers.arxiv_2407_15785

open scoped Matrix

section DeterminantBounds

private lemma abs_det_le_factorial {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i j, |M i j| ≤ 1) : |M.det| ≤ (n.factorial : ℤ) := by
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      |Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i| ≤ 1 := by
    intro σ
    rw [Units.smul_def, smul_eq_mul, abs_mul]
    have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hM (σ i) i)
  refine (Finset.sum_le_sum fun σ _ ↦ hterm σ).trans ?_
  simp [Fintype.card_perm]

private lemma prod_perm_nonneg_le_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (σ : Equiv.Perm (Fin n)) :
    0 ≤ (∏ i : Fin n, M (σ i) i) ∧ (∏ i : Fin n, M (σ i) i) ≤ 1 := by
  have h0 : ∀ i j, 0 ≤ M i j := fun i j ↦ by rcases hM i j with h | h <;> simp [h]
  have h1 : ∀ i j, M i j ≤ 1 := fun i j ↦ by rcases hM i j with h | h <;> simp [h]
  exact ⟨Finset.prod_nonneg fun i _ ↦ h0 (σ i) i,
    Finset.prod_le_one₀ (fun i _ ↦ h0 (σ i) i) (fun i _ ↦ h1 (σ i) i)⟩

/-- Determinant bound for `{0, 1}`-matrices of size `n ≥ 2`: `|M.det| ≤ (n.factorial / 2 : ℤ)`. -/
theorem abs_det_le_factorial_div_two {n : ℕ} (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    |M.det| ≤ (n.factorial / 2 : ℤ) := by
  classical
  let E : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (Equiv.Perm.sign · = 1)
  let O : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (Equiv.Perm.sign · = -1)
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro σ hE hO
    have h1 : Equiv.Perm.sign σ = 1 := (Finset.mem_filter.mp hE).2
    have h2 : Equiv.Perm.sign σ = -1 := (Finset.mem_filter.mp hO).2
    rw [h1] at h2
    exact absurd h2 (by decide)
  have hunion : E ∪ O = Finset.univ := by
    ext σ
    simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Int.units_eq_one_or (Equiv.Perm.sign σ)
  let s : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hs : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
  have hcardEO : E.card = O.card := by
    refine Finset.card_bij (fun σ _ ↦ s * σ) ?_ ?_ ?_
    · intro σ hσ
      have h1 : Equiv.Perm.sign σ = 1 := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Equiv.Perm.sign_mul, hs, h1, mul_one]
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro τ hτ
      have h1 : Equiv.Perm.sign τ = -1 := (Finset.mem_filter.mp hτ).2
      refine ⟨s * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Equiv.Perm.sign_mul, hs, h1]
        decide
      · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hcard_tot : E.card + O.card = n.factorial := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
  have hEcard : E.card = n.factorial / 2 := by omega
  have hOcard : O.card = n.factorial / 2 := by omega
  let sumE : ℤ := ∑ σ ∈ E, ∏ i : Fin n, M (σ i) i
  let sumO : ℤ := ∑ σ ∈ O, ∏ i : Fin n, M (σ i) i
  have hdet : M.det = sumE - sumO := by
    rw [Matrix.det_apply, ← hunion, Finset.sum_union hdisj, sub_eq_add_neg]
    congr 1
    · refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      have h1 : Equiv.Perm.sign σ = 1 := (Finset.mem_filter.mp hσ).2
      rw [h1, one_smul]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      have h1 : Equiv.Perm.sign σ = -1 := (Finset.mem_filter.mp hσ).2
      rw [h1, Units.smul_def, Units.val_neg, Units.val_one, smul_eq_mul, neg_one_mul]
  have hE_nonneg : 0 ≤ sumE :=
    Finset.sum_nonneg fun σ _ ↦ (prod_perm_nonneg_le_one M hM σ).1
  have hE_le : sumE ≤ (n.factorial / 2 : ℕ) := by
    calc
      sumE ≤ ∑ _σ ∈ E, (1 : ℤ) :=
        Finset.sum_le_sum fun σ _ ↦ (prod_perm_nonneg_le_one M hM σ).2
      _ = (E.card : ℤ) := by simp
      _ = (n.factorial / 2 : ℕ) := by rw [hEcard]
  have hO_nonneg : 0 ≤ sumO :=
    Finset.sum_nonneg fun σ _ ↦ (prod_perm_nonneg_le_one M hM σ).1
  have hO_le : sumO ≤ (n.factorial / 2 : ℕ) := by
    calc
      sumO ≤ ∑ _σ ∈ O, (1 : ℤ) :=
        Finset.sum_le_sum fun σ _ ↦ (prod_perm_nonneg_le_one M hM σ).2
      _ = (O.card : ℤ) := by simp
      _ = (n.factorial / 2 : ℕ) := by rw [hOcard]
  have hdvd : 2 ∣ n.factorial := Nat.dvd_factorial (by omega) hn
  have hcast : ((n.factorial / 2 : ℕ) : ℤ) = (n.factorial / 2 : ℤ) := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, Nat.mul_div_right q (by omega)]
    push_cast
    omega
  rw [hdet, ← hcast]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma isUnit_zmod_of_natAbs_bound {m B : ℕ} (hm0 : m ≠ 0)
    (hmB : ∀ p ∈ m.primeFactors, B < p) {D : ℤ} (hD : D ≠ 0)
    (hDB : D.natAbs ≤ 1 ∨ D.natAbs ≤ B) : IsUnit (D : ZMod m) := by
  have hcop : Nat.Coprime D.natAbs m := by
    by_contra hnc
    let g := Nat.gcd D.natAbs m
    have hg_gt : 1 < g := by
      have hg0 : g ≠ 0 := fun h ↦ hm0 (Nat.gcd_eq_zero_iff.mp h).2
      have hg1 : g ≠ 1 := hnc
      omega
    let p := g.minFac
    have hp : p.Prime := Nat.minFac_prime hg_gt.ne'
    have hpg : p ∣ g := Nat.minFac_dvd g
    have hpD : p ∣ D.natAbs := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hpm : p ∣ m := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hp_mem : p ∈ m.primeFactors := hp.mem_primeFactors hpm hm0
    have hBp : B < p := hmB p hp_mem
    have hp_le_D : p ≤ D.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) hpD
    have hp2 : 2 ≤ p := hp.two_le
    rcases hDB with h1 | hB <;> omega
  have hu : IsUnit ((D.natAbs : ℕ) : ZMod m) := (ZMod.isUnit_iff_coprime D.natAbs m).mpr hcop
  rcases Int.natAbs_eq D with h | h
  · rw [h, Int.cast_natCast]
    exact hu
  · rw [h, Int.cast_neg, Int.cast_natCast]
    exact hu.neg

end DeterminantBounds

section SemidirectRectification

open Multiplicative (toAdd ofAdd)

private lemma cramerRhs_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {l k k' : ℕ} (M : Matrix (Fin l) (Fin k) R) (b : Fin l → R) (x : Fin k → R)
    (hk'l : k' ≤ l) :
    f ∘ cramerRhs M b x hk'l = cramerRhs (M.map f) (f ∘ b) (f ∘ x) hk'l := by
  ext i
  simp only [Function.comp_apply, cramerRhs_apply, map_sub, map_sum, Matrix.map_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

private lemma cramerMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {l k k' : ℕ} (M : Matrix (Fin l) (Fin k) R) (b : Fin l → R) (x : Fin k → R)
    (hk'l : k' ≤ l) (hk'k : k' ≤ k) (j : Fin k') :
    (cramerMat M b x hk'l hk'k j).map f =
      cramerMat (M.map f) (f ∘ b) (f ∘ x) hk'l hk'k j := by
  ext r c
  simp only [Matrix.map_apply, cramerMat_apply, Matrix.updateCol_apply, topLeftSubmatrix_apply]
  split_ifs
  · exact congrFun (cramerRhs_map f M b x hk'l) r
  · rfl

private lemma semidirect_mulVec_eval {m : ℕ} {H : Type*} [Group H]
    (φ : H →* MulAut (Multiplicative (ZMod m))) {k ℓ : ℕ}
    (x : Fin k → (Multiplicative (ZMod m)) ⋊[φ] H) (idx : Fin ℓ → Fin k)
    {R : Type*} [CommRing R] (f : ℤ →+* R) (v : Fin k → R) :
    (∑ j : Fin k, f (∑ i : Fin ℓ, if idx i = j then
      signCoeff φ ((List.ofFn fun t ↦ (x (idx t)).right).take i.1).prod else 0) * v j) =
      ∑ i : Fin ℓ,
        f (signCoeff φ ((List.ofFn fun t ↦ (x (idx t)).right).take i.1).prod) * v (idx i) := by
  have h1 : ∀ j : Fin k,
      f (∑ i : Fin ℓ, if idx i = j then
        signCoeff φ ((List.ofFn fun t ↦ (x (idx t)).right).take i.1).prod else 0) * v j =
      ∑ i : Fin ℓ, if idx i = j then
        f (signCoeff φ ((List.ofFn fun t ↦ (x (idx t)).right).take i.1).prod) * v j else 0 := by
    intro j
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private def scaleLeftHom {m : ℕ} {H : Type*} [Group H]
    (φ : H →* MulAut (Multiplicative (ZMod m))) (hφ : HasSignAction φ) (c : ZMod m) :
    (Multiplicative (ZMod m)) ⋊[φ] H →* (Multiplicative (ZMod m)) ⋊[φ] H :=
  SemidirectProduct.map
    { toFun := fun v ↦ ofAdd (c * toAdd v)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [mul_add] }
    (MonoidHom.id H)
    (fun h ↦ MonoidHom.ext fun v ↦ toAdd.injective (by
      simp [hφ.toAdd_apply, zsmul_eq_mul]
      ring))

@[simp]
private lemma scaleLeftHom_apply {m : ℕ} {H : Type*} [Group H]
    (φ : H →* MulAut (Multiplicative (ZMod m))) (hφ : HasSignAction φ) (c : ZMod m)
    (w : (Multiplicative (ZMod m)) ⋊[φ] H) :
    scaleLeftHom φ hφ c w = ⟨ofAdd (c * toAdd w.left), w.right⟩ := by
  ext <;> simp [scaleLeftHom]

/-- Auxiliary rectification theorem for `1`-free finite subsets of
`(Multiplicative (ZMod m)) ⋊[φ] H` into `(Multiplicative ℤ) ⋊[signLift φ hφ] H` under a general
determinant bound `B` on submatrices with entries in `{0} ∪ range (signCoeff φ)`. -/
theorem exists_areFullWeakMulFreimanIso_semidirect_int_aux {m : ℕ} {H : Type*} [Group H]
    (φ : H →* MulAut (Multiplicative (ZMod m))) (hφ : HasSignAction φ)
    (S : Finset ((Multiplicative (ZMod m)) ⋊[φ] H)) (h1 : (1 : _) ∉ S)
    (B : ℕ) (hmB : ∀ p ∈ m.primeFactors, B < p)
    (hbound : ∀ (n : ℕ), n ≤ S.card → ∀ (A : Matrix (Fin n) (Fin n) ℤ),
      (∀ i j, ∃ h : H, A i j = 0 ∨ A i j = signCoeff φ h) →
      A.det ≠ 0 → A.det.natAbs ≤ 1 ∨ A.det.natAbs ≤ B) :
    ∃ S' : Finset ((Multiplicative ℤ) ⋊[signLift φ hφ] H),
      (1 : _) ∉ S' ∧ S'.card = S.card ∧
        AreFullWeakMulFreimanIso (S : Set ((Multiplicative (ZMod m)) ⋊[φ] H))
          (S' : Set ((Multiplicative ℤ) ⋊[signLift φ hφ] H)) := by
  classical
  rcases eq_or_ne S ∅ with rfl | hSne
  · refine ⟨∅, Finset.notMem_empty _, rfl, ?_⟩
    rw [areFullWeakMulFreimanIso_iff, Set.ncard_coe_finset, areWeakMulFreimanIso_iff]
    refine ⟨fun _ ↦ 1, isWeakMulFreimanIso_iff _ _ _ _ |>.mpr ⟨?_, ?_⟩⟩
    · simp only [Finset.coe_empty]
      exact Set.bijOn_empty _
    · intro ℓ hℓ a _ _
      have hℓ0 : ℓ = 0 := by simpa using hℓ
      subst hℓ0
      simp
  by_cases hm0 : m = 0
  · subst hm0
    let e : (Multiplicative (ZMod 0)) ⋊[φ] H ≃* (Multiplicative ℤ) ⋊[signLift φ hφ] H :=
      { toFun := fun p ↦ ⟨p.left, p.right⟩
        invFun := fun p ↦ ⟨p.left, p.right⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_mul' := fun x y ↦ by
          ext
          · simp only [SemidirectProduct.mul_left]
            have hact := (hasSignAction_iff φ).mp hφ x.right
            by_cases hx : φ x.right = 1
            · simp [hx]
              rfl
            · have hinv : φ x.right = invAut ℤ := hact.resolve_left hx
              rw [signLift_apply_of_ne_one φ hφ hx, hinv]
              rfl
          · rfl }
    refine ⟨S.image e, ?_, Finset.card_image_of_injective S e.injective, ?_⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨w, hwS, hw1⟩
      exact h1 ((e.injective (hw1.trans (map_one e).symm)) ▸ hwS)
    · rw [areFullWeakMulFreimanIso_iff, Set.ncard_coe_finset, areWeakMulFreimanIso_iff]
      have himg : (e '' (S : Set ((Multiplicative (ZMod 0)) ⋊[φ] H))) =
          ((S.image e : Finset ((Multiplicative ℤ) ⋊[signLift φ hφ] H)) :
            Set ((Multiplicative ℤ) ⋊[signLift φ hφ] H)) := by
        ext; simp
      exact ⟨e, himg ▸ MulEquiv.isWeakMulFreimanIso S.card e _⟩
  by_cases hm1 : m = 1
  · subst hm1
    have hinj : ∀ a b : (Multiplicative (ZMod 1)) ⋊[φ] H, a.right = b.right → a = b := by
      intro a b hab
      ext
      · exact Subsingleton.elim _ _
      · exact hab
    let ι : (Multiplicative (ZMod 1)) ⋊[φ] H →* (Multiplicative ℤ) ⋊[signLift φ hφ] H :=
      { toFun := fun p ↦ ⟨1, p.right⟩
        map_one' := rfl
        map_mul' := fun x y ↦ by ext <;> simp }
    have hι_inj : Function.Injective ι := fun a b h ↦
      hinj a b (congrArg (fun z : (Multiplicative ℤ) ⋊[signLift φ hφ] H ↦ z.right) h)
    refine ⟨S.image ι, ?_, Finset.card_image_of_injective S hι_inj, ?_⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨w, hwS, hw1⟩
      exact h1 ((hι_inj (hw1.trans (map_one ι).symm)) ▸ hwS)
    · rw [areFullWeakMulFreimanIso_iff, Set.ncard_coe_finset, areWeakMulFreimanIso_iff]
      refine ⟨ι, isWeakMulFreimanIso_iff _ _ _ _ |>.mpr ⟨?_, ?_⟩⟩
      · have himg : (ι '' (S : Set _)) = ((S.image ι : Finset _) : Set _) := by ext; simp
        rw [← himg]
        exact hι_inj.injOn.bijOn_image
      · intro ℓ _ a _ _
        have hcomp : (List.ofFn (ι ∘ a)).prod = ι (List.ofFn a).prod := by
          rw [List.ofFn_eq_map, ← List.map_map, ← List.ofFn_eq_map, map_list_prod]
        rw [hcomp, map_eq_one_iff ι hι_inj]
  have hm2 : 2 ≤ m := by omega
  have _ : NeZero m := ⟨hm0⟩
  let k := S.card
  let e : Fin k ≃ S := S.equivFin.symm
  let x : Fin k → (Multiplicative (ZMod m)) ⋊[φ] H := fun j ↦ (e j).1
  let x₀ : Fin k → ZMod m := fun j ↦ toAdd (x j).left
  let EqIdx := {p : (ℓ : Fin (k + 1)) × (Fin ℓ.1 → Fin k) //
    Function.Injective p.2 ∧ (List.ofFn (fun i ↦ x (p.2 i))).prod = 1}
  let l := Fintype.card EqIdx
  let eqEquiv : Fin l ≃ EqIdx := (Fintype.equivFin EqIdx).symm
  let Mℤ : Matrix (Fin l) (Fin k) ℤ := Matrix.of fun r j ↦
    let p := (eqEquiv r).1
    ∑ i : Fin p.1.1, if p.2 i = j then
      signCoeff φ ((List.ofFn fun t : Fin p.1.1 ↦ (x (p.2 t)).right).take i.1).prod
    else 0
  have hMℤ_entry : ∀ r j, ∃ h : H, Mℤ r j = 0 ∨ Mℤ r j = signCoeff φ h := by
    intro r j
    let p := (eqEquiv r).1
    by_cases hex : ∃ i : Fin p.1.1, p.2 i = j
    · obtain ⟨i₀, hi₀⟩ := hex
      refine ⟨((List.ofFn fun t : Fin p.1.1 ↦ (x (p.2 t)).right).take i₀.1).prod, Or.inr ?_⟩
      change (∑ i : Fin p.1.1, if p.2 i = j then
        signCoeff φ ((List.ofFn fun t ↦ (x (p.2 t)).right).take i.1).prod else 0) = _
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro i _ hne
        have : p.2 i ≠ j := fun h ↦ hne ((eqEquiv r).2.1 (h.trans hi₀.symm))
        simp [this]
      · intro h
        exact absurd (Finset.mem_univ i₀) h
    · refine ⟨1, Or.inl ?_⟩
      change (∑ i : Fin p.1.1, if p.2 i = j then
        signCoeff φ ((List.ofFn fun t ↦ (x (p.2 t)).right).take i.1).prod else 0) = 0
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have : p.2 i ≠ j := fun h ↦ hex ⟨i, h⟩
      simp [this]
  have hsol_mod : (Mℤ.map (Int.castRingHom (ZMod m))) *ᵥ x₀ = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, Int.coe_castRingHom]
    change (∑ j : Fin k, Int.castRingHom (ZMod m) (Mℤ r j) * x₀ j) = 0
    dsimp only [Mℤ, Matrix.of_apply]
    rw [semidirect_mulVec_eval φ x (eqEquiv r).1.2 (Int.castRingHom (ZMod m)) x₀]
    have hprod : (List.ofFn (fun i ↦ x ((eqEquiv r).1.2 i))).prod = 1 := (eqEquiv r).2.2
    have hleft := congrArg (fun z ↦ toAdd z.left) hprod
    rw [SemidirectProduct.one_left, toAdd_one, hφ.toAdd_list_ofFn_prod_left] at hleft
    simpa [zsmul_eq_mul, x₀] using hleft
  let Mℚ : Matrix (Fin l) (Fin k) ℚ := Mℤ.map (Int.castRingHom ℚ)
  obtain ⟨k', hk'l, hk'k, σ, τ, hmax⟩ := exists_perm_isMaximalNonsingularSubmatrix Mℚ
  let Mℤ_reidx := Mℤ.reindex σ τ
  let M'ℤ := topLeftSubmatrix Mℤ_reidx hk'l hk'k
  let D : ℤ := M'ℤ.det
  have hMℚ_reidx : Mℚ.reindex σ τ = Mℤ_reidx.map (Int.castRingHom ℚ) := by
    ext i j
    simp [Mℚ, Mℤ_reidx]
  have hM'ℚ : topLeftSubmatrix (Mℚ.reindex σ τ) hk'l hk'k = M'ℤ.map (Int.castRingHom ℚ) := by
    ext i j
    simp [topLeftSubmatrix_apply, hMℚ_reidx, M'ℤ]
  have hD_cast_Q : (D : ℚ) = (topLeftSubmatrix (Mℚ.reindex σ τ) hk'l hk'k).det := by
    rw [hM'ℚ]
    exact RingHom.map_det (Int.castRingHom ℚ) M'ℤ
  have hD_ne : D ≠ 0 := by
    intro h0
    have hq0 : (topLeftSubmatrix (Mℚ.reindex σ τ) hk'l hk'k).det = 0 := by
      rw [← hD_cast_Q, h0, Int.cast_zero]
    exact ((isMaximalNonsingularSubmatrix_iff _ _ _).mp hmax).1 hq0
  have hM'ℤ_entry : ∀ i j, ∃ h : H, M'ℤ i j = 0 ∨ M'ℤ i j = signCoeff φ h := by
    intro i j
    simpa [M'ℤ, topLeftSubmatrix_apply, Mℤ_reidx] using
      hMℤ_entry (σ.symm (Fin.castLE hk'l i)) (τ.symm (Fin.castLE hk'k j))
  have hD_unit : IsUnit (D : ZMod m) :=
    isUnit_zmod_of_natAbs_bound hm0 hmB hD_ne (hbound k' hk'k M'ℤ hM'ℤ_entry hD_ne)
  let uD : (ZMod m)ˣ := hD_unit.unit
  have huD : (uD : ZMod m) = (D : ZMod m) := hD_unit.unit_spec
  let tailLift : Fin k → ℤ := fun j ↦ ((x₀ (τ.symm j)).val : ℤ)
  have htail_cast : ∀ j : Fin k, (tailLift j : ZMod m) = x₀ (τ.symm j) := by
    intro j
    simp [tailLift]
  let z_reidx : Fin k → ℤ := fun j ↦
    if hj : j.1 < k' then (cramerMat Mℤ_reidx 0 tailLift hk'l hk'k ⟨j.1, hj⟩).det
    else D * tailLift j
  have hz_reidx_mod : ∀ j : Fin k, (z_reidx j : ZMod m) = (D : ZMod m) * x₀ (τ.symm j) := by
    intro j
    by_cases hj : j.1 < k'
    · simp only [z_reidx, hj, dite_true]
      have hsol_reidx : (Mℤ_reidx.map (Int.castRingHom (ZMod m))) *ᵥ (x₀ ∘ τ.symm) = 0 := by
        have hmap : Mℤ_reidx.map (Int.castRingHom (ZMod m)) =
            (Mℤ.map (Int.castRingHom (ZMod m))).reindex σ τ := by
          ext a b
          simp [Mℤ_reidx]
        rw [hmap]
        exact (reindex_mulVec_eq_iff _ σ τ 0 x₀).mpr hsol_mod
      have hcram := mul_cramer_eq_of_mulVec_eq hsol_reidx hk'l hk'k ⟨j.1, hj⟩
      have hj_eq : Fin.castLE hk'k ⟨j.1, hj⟩ = j := Fin.ext rfl
      rw [hj_eq] at hcram
      have hdetD : (topLeftSubmatrix (Mℤ_reidx.map (Int.castRingHom (ZMod m))) hk'l hk'k).det =
          (D : ZMod m) := by
        have hsub : topLeftSubmatrix (Mℤ_reidx.map (Int.castRingHom (ZMod m))) hk'l hk'k =
            M'ℤ.map (Int.castRingHom (ZMod m)) := by
          ext a b
          simp [topLeftSubmatrix_apply, M'ℤ]
        rw [hsub]
        exact (RingHom.map_det (Int.castRingHom (ZMod m)) M'ℤ).symm
      have htail_fun : Int.castRingHom (ZMod m) ∘ tailLift = x₀ ∘ τ.symm :=
        funext fun t ↦ htail_cast t
      have hzero_fun : Int.castRingHom (ZMod m) ∘ (0 : Fin l → ℤ) = 0 :=
        funext fun _ ↦ map_zero _
      have hcdet : ((cramerMat Mℤ_reidx 0 tailLift hk'l hk'k ⟨j.1, hj⟩).det : ZMod m) =
          (cramerMat (Mℤ_reidx.map (Int.castRingHom (ZMod m))) 0 (x₀ ∘ τ.symm) hk'l hk'k
            ⟨j.1, hj⟩).det := by
        change Int.castRingHom (ZMod m) _ = _
        rw [RingHom.map_det, RingHom.mapMatrix_apply, cramerMat_map, htail_fun, hzero_fun]
      rw [hcdet, ← hcram, hdetD, Function.comp_apply]
    · simp only [z_reidx, hj, dite_false, Int.cast_mul, htail_cast]
  have hz_reidx_sol : Mℤ_reidx *ᵥ z_reidx = 0 := by
    let yℚ : Fin k → ℚ := fun j ↦ (D : ℚ)⁻¹ * (z_reidx j : ℚ)
    have hDℚ : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
    have hy_tail : ∀ c : Fin k, k' ≤ c.1 → yℚ c = (tailLift c : ℚ) := by
      intro c hc
      have hnot : ¬ c.1 < k' := by omega
      simp only [yℚ, z_reidx, hnot, dite_false, Int.cast_mul]
      rw [inv_mul_cancel_left₀ hDℚ]
    have hy_cram : ∀ j : Fin k',
        yℚ (Fin.castLE hk'k j) =
          (topLeftSubmatrix (Mℚ.reindex σ τ) hk'l hk'k).det⁻¹ *
            (cramerMat (Mℚ.reindex σ τ) 0 yℚ hk'l hk'k j).det := by
      intro j
      have hcmat : cramerMat (Mℚ.reindex σ τ) 0 yℚ hk'l hk'k j =
          (cramerMat Mℤ_reidx 0 tailLift hk'l hk'k j).map (Int.castRingHom ℚ) := by
        ext r c
        simp only [cramerMat_apply, Matrix.updateCol_apply, topLeftSubmatrix_apply,
          Matrix.map_apply, hMℚ_reidx]
        split_ifs
        · simp only [cramerRhs_apply, Pi.zero_apply, Matrix.map_apply, zero_sub, map_neg,
            map_sum, Int.coe_castRingHom]
          congr 1
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          split_ifs with ht
          · simp [hy_tail t ht]
          · simp
        · rfl
      rw [hcmat, ← RingHom.mapMatrix_apply (Int.castRingHom ℚ),
        ← RingHom.map_det (Int.castRingHom ℚ), ← hD_cast_Q]
      have hj_lt : (Fin.castLE hk'k j).1 < k' := j.2
      simp only [yℚ, z_reidx, hj_lt, dite_true, Int.coe_castRingHom]
      rfl
    have hyℚ_sol : (Mℚ.reindex σ τ) *ᵥ yℚ = 0 :=
      (mulVec_eq_iff_cramer_of_maximal ⟨0, by simp⟩ hmax yℚ).mpr hy_cram
    have hzℚ_eq : (fun j ↦ (z_reidx j : ℚ)) = (D : ℚ) • yℚ := by
      ext j
      simp [yℚ, mul_inv_cancel_left₀ hDℚ]
    have hzℚ_sol : (Mℤ_reidx.map (Int.castRingHom ℚ)) *ᵥ (fun j ↦ (z_reidx j : ℚ)) = 0 := by
      rw [← hMℚ_reidx, hzℚ_eq, Matrix.mulVec_smul, hyℚ_sol, smul_zero]
    ext r
    have hr := congrFun hzℚ_sol r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply,
      Int.coe_castRingHom] at hr ⊢
    exact Int.cast_injective (α := ℚ) (by simpa using hr)
  let z : Fin k → ℤ := z_reidx ∘ τ
  have hz_sol : Mℤ *ᵥ z = 0 := by
    rw [← reindex_mulVec_eq_iff Mℤ σ τ 0 z]
    have hz_comp : z ∘ τ.symm = z_reidx := funext fun j ↦ by simp [z]
    have h0_comp : (0 : Fin l → ℤ) ∘ σ.symm = 0 := rfl
    rw [hz_comp, h0_comp]
    exact hz_reidx_sol
  have hz_mod : ∀ j : Fin k, (z j : ZMod m) = (D : ZMod m) * x₀ j := by
    intro j
    simpa [z] using hz_reidx_mod (τ j)
  let ψ : (Multiplicative (ZMod m)) ⋊[φ] H → (Multiplicative ℤ) ⋊[signLift φ hφ] H :=
    fun w ↦ if hw : w ∈ S then ⟨ofAdd (z (e.symm ⟨w, hw⟩)), w.right⟩ else 1
  let σ_D := scaleLeftHom φ hφ (↑uD⁻¹ : ZMod m)
  let g : (Multiplicative ℤ) ⋊[signLift φ hφ] H →* (Multiplicative (ZMod m)) ⋊[φ] H :=
    σ_D.comp (signLiftCastHom φ hφ)
  have hg_inv : ∀ w ∈ S, g (ψ w) = w := by
    intro w hw
    have hw_eq : x (e.symm ⟨w, hw⟩) = w := by simp [x]
    ext
    · simp only [g, MonoidHom.comp_apply, σ_D, scaleLeftHom_apply, signLiftCastHom_left, ψ,
        hw, dite_true, toAdd_ofAdd, hz_mod (e.symm ⟨w, hw⟩), ← huD, x₀, hw_eq]
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · simp [g, σ_D, ψ, hw]
  have hψ_inj : Set.InjOn ψ (S : Set _) := by
    intro w₁ hw₁ w₂ hw₂ h
    have := congrArg g h
    rwa [hg_inv w₁ hw₁, hg_inv w₂ hw₂] at this
  let S' := S.image ψ
  refine ⟨S', ?_, Finset.card_image_of_injOn hψ_inj, ?_⟩
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨w, hwS, hw1⟩
    have h1w : w = 1 := by
      have := congrArg g hw1
      rwa [hg_inv w hwS, map_one] at this
    exact h1 (h1w ▸ hwS)
  · rw [areFullWeakMulFreimanIso_iff, Set.ncard_coe_finset, areWeakMulFreimanIso_iff]
    have himg : (ψ '' (S : Set _)) = (S' : Set _) := by ext; simp [S']
    refine ⟨ψ, isWeakMulFreimanIso_iff _ _ _ _ |>.mpr ⟨himg ▸ hψ_inj.bijOn_image, ?_⟩⟩
    intro ℓ hℓ a hinj ha
    constructor
    · intro hp
      have hg_list : (List.ofFn (g ∘ (ψ ∘ a))).prod = 1 := by
        rw [List.ofFn_eq_map, ← List.map_map, ← List.ofFn_eq_map, ← map_list_prod, hp, map_one]
      have hga : g ∘ (ψ ∘ a) = a := funext fun i ↦ hg_inv (a i) (ha i)
      rwa [hga] at hg_list
    · intro hp
      rw [semidirectProduct_list_ofFn_prod_eq_one_iff]
      simp_rw [Function.comp_apply]
      have hright : ∀ i : Fin ℓ, (ψ (a i)).right = (a i).right := fun i ↦ by
        have hai : a i ∈ S := ha i
        dsimp only [ψ]
        split_ifs
        simp
      have hleft_val : ∀ i : Fin ℓ,
          (ψ (a i)).left = ofAdd (z (e.symm ⟨a i, ha i⟩)) := fun i ↦ by
        have hai : a i ∈ S := ha i
        dsimp only [ψ]
        split_ifs
        simp
      constructor
      · have hleft : ∀ i : Fin ℓ,
            toAdd (signLift φ hφ ((List.ofFn fun j ↦ (ψ (a j)).right).take i.1).prod
              (ψ (a i)).left) =
              signCoeff φ ((List.ofFn fun t ↦ (a t).right).take i.1).prod *
                z (e.symm ⟨a i, ha i⟩) := by
          intro i
          rw [(signLift_hasSignAction φ hφ).toAdd_apply, signCoeff_signLift, zsmul_eq_mul]
          simp only [hright, hleft_val, toAdd_ofAdd, Int.cast_id]
        simp_rw [hleft]
        let idx : Fin ℓ → Fin k := fun i ↦ e.symm ⟨a i, ha i⟩
        have hidx_inj : Function.Injective idx := fun i j hij ↦ by
          apply hinj
          have := congrArg (fun t ↦ (e t).1) hij
          simpa [idx] using this
        have hxidx : ∀ i : Fin ℓ, x (idx i) = a i := fun i ↦ by simp [x, idx]
        have hprod_idx : (List.ofFn fun i ↦ x (idx i)).prod = 1 := by
          simpa [hxidx] using hp
        let p : EqIdx := ⟨⟨⟨ℓ, Nat.lt_succ_of_le hℓ⟩, idx⟩, hidx_inj, hprod_idx⟩
        let r : Fin l := eqEquiv.symm p
        have hr_sol := congrFun hz_sol r
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr_sol
        have hmul := semidirect_mulVec_eval φ x p.1.2 (RingHom.id ℤ) z
        simp only [RingHom.id_apply] at hmul
        have hr_eq : (eqEquiv r).1 = p.1 := by simp [r]
        have heval : (∑ j : Fin k, Mℤ r j * z j) =
            ∑ i : Fin ℓ,
              signCoeff φ ((List.ofFn fun t ↦ (a t).right).take i.1).prod *
                z (e.symm ⟨a i, ha i⟩) := by
          dsimp only [Mℤ, Matrix.of_apply]
          rw [hr_eq]
          simpa [p, hxidx, idx] using hmul
        rw [← heval]
        exact hr_sol
      · simp_rw [hright]
        rw [← semidirectProduct_list_ofFn_prod_right, hp, SemidirectProduct.one_right]

/-- Rectification of a small `1`-free subset of `(Multiplicative (ZMod m)) ⋊[φ] H` into
`(Multiplicative ℤ) ⋊[signLift φ hφ] H` via a full weak Freiman isomorphism when all prime factors
of `m` exceed `S.card!`. -/
theorem exists_areFullWeakMulFreimanIso_semidirect_int {m : ℕ} {H : Type*} [Group H]
    (φ : H →* MulAut (Multiplicative (ZMod m))) (hφ : HasSignAction φ)
    (S : Finset ((Multiplicative (ZMod m)) ⋊[φ] H)) (h1 : (1 : _) ∉ S)
    (hm : ∀ p ∈ m.primeFactors, S.card.factorial < p) :
    ∃ S' : Finset ((Multiplicative ℤ) ⋊[signLift φ hφ] H),
      (1 : _) ∉ S' ∧ S'.card = S.card ∧
        AreFullWeakMulFreimanIso (S : Set ((Multiplicative (ZMod m)) ⋊[φ] H))
          (S' : Set ((Multiplicative ℤ) ⋊[signLift φ hφ] H)) := by
  refine exists_areFullWeakMulFreimanIso_semidirect_int_aux φ hφ S h1 S.card.factorial hm ?_
  intro n hn A hA _
  have hle : ∀ i j, |A i j| ≤ 1 := by
    intro i j
    rcases hA i j with ⟨h, h0 | h1⟩
    · simp [h0]
    · rcases signCoeff_eq_one_or_neg_one φ h with hs | hs <;> simp [h1, hs]
  have habs := abs_det_le_factorial A hle
  have hnat : A.det.natAbs ≤ n.factorial := by
    rw [← Int.ofNat_le, ← Int.abs_eq_natAbs]
    exact habs
  exact Or.inr (hnat.trans (Nat.factorial_le hn))

end SemidirectRectification

end Papers.arxiv_2407_15785
