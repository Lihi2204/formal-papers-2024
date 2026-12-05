module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basdouri Imed, Jean Lerbet, Bouzid Mosbahi,
   "Quasi-Centroids and Quasi-Derivations of low-dimensional Zinbiel algebras",
   arXiv:2411.09532, https://arxiv.org/abs/2411.09532. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09532.LowDimAlgebras

import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Classification of Three-Dimensional Complex Zinbiel Algebras

Formalization of Theorem 4.4 from Basdouri, Lerbet, and Mosbahi
(`arXiv:2411.09532`): complete classification up to isomorphism of all 3-dimensional complex
Zinbiel algebras into `Z₃¹`–`Z₃⁷`, together with the `Z₃⁶(0) ≃ Z₃⁵` isomorphism, the parameter
invariant `Z₃⁶(λ₁) ≃ Z₃⁶(λ₂) ↔ λ₁ = λ₂`, and pairwise non-isomorphism across all seven classes.

## Main results

- `zinbielEquiv_threeDim_classification`: every 3-dimensional complex Zinbiel algebra is isomorphic
  to one of `z3One ℂ`, `z3Two ℂ`, `z3Three ℂ`, `z3Four ℂ`, `z3Five ℂ`, `z3Six ℂ lam` (`lam ≠ 0`),
  or `z3Seven ℂ`.
- `z3Six_equiv_z3Five_of_zero`: `Z₃⁶(0) ≃ Z₃⁵`.
- `z3Six_equiv_iff`: `Z₃⁶(λ₁) ≃ Z₃⁶(λ₂) ↔ λ₁ = λ₂`.
- `thm_t2_classification`: full classification combining exhaustiveness and pairwise
  non-isomorphism across all seven classes (`main.tex` Theorem `\label{t2}`).

## Source correspondence

- `main.tex` (`arXiv:2411.09532`):
  - `L531–540`: classification of 3-dimensional complex Zinbiel algebras.
-/

public section

namespace Papers.arxiv_2411_09532

section SymmetrizedNilpotency

private noncomputable def symmEquiv (Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)) :
    algRing Z ≃ₗ[ℂ] symmetrizedAlgebra Z :=
  (LinearMap.ofBilinAlg Z.prec).trans (LinearMap.toBilinAlg Z.totalMul)

private theorem symmEquiv_apply_val (Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)) (x : algRing Z) :
    (symmEquiv Z x).val = x.val := rfl

private theorem symmEquiv_mul_eq (Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)) (x y : algRing Z) :
    symmEquiv Z x * symmEquiv Z y = symmEquiv Z (x * y + y * x) := by
  ext k
  rw [LinearMap.BilinAlg.mul_val, symmEquiv_apply_val, symmEquiv_apply_val,
    ZinbielAlgebra.totalMul_apply, symmEquiv_apply_val, LinearMap.BilinAlg.add_val,
    LinearMap.BilinAlg.mul_val, LinearMap.BilinAlg.mul_val]

private theorem no_nonzero_symm_idempotent (Z : ZinbielAlgebra ℂ (Fin 3 → ℂ))
    {e : algRing Z} (he : e * e + e * e = e) : e = 0 := by
  have hsq : e * e = (2 : ℂ)⁻¹ • e := by
    have h1 : (2 : ℂ) • (e * e) = e := by simpa [two_smul] using he
    calc e * e = (2 : ℂ)⁻¹ • ((2 : ℂ) • (e * e)) := by
          rw [← mul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
      _ = (2 : ℂ)⁻¹ • e := by rw [h1]
  have hL : (e * e) * e = (4 : ℂ)⁻¹ • e := by
    rw [hsq, smul_mul_assoc, hsq, ← mul_smul]
    congr 1; norm_num
  have hR : (e * e) * e = (2 : ℂ)⁻¹ • e := by
    rw [zinbiel_mul_assoc_symm Z e e e, he, hsq]
  exact (smul_eq_zero.mp (by rw [sub_smul, ← hL, ← hR, sub_self] :
    ((4 : ℂ)⁻¹ - (2 : ℂ)⁻¹) • e = 0)).resolve_left (by norm_num)

private def symmPow {Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)} (s : symmetrizedAlgebra Z) :
    ℕ → symmetrizedAlgebra Z
  | 0 => s
  | k + 1 => s * symmPow s k

private theorem inr_pow_succ_eq {Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)} (s : symmetrizedAlgebra Z)
    (k : ℕ) :
    (Unitization.inr s : Unitization ℂ (symmetrizedAlgebra Z)) ^ (k + 1) =
      Unitization.inr (symmPow s k) := by
  induction k with
  | zero => simp [symmPow]
  | succ k ih => rw [pow_succ', ih, ← Unitization.inr_mul, symmPow]

private theorem bilinAlg_sum_val {U : Type*} [AddCommGroup U] [Module ℂ U]
    (mul : U →ₗ[ℂ] U →ₗ[ℂ] U) {ι : Type*} (s : Finset ι) (f : ι → LinearMap.BilinAlg mul) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, LinearMap.BilinAlg.add_val, ih]

private theorem exists_nonzero_poly_ann_inr (Z : ZinbielAlgebra ℂ (Fin 3 → ℂ))
    (s : symmetrizedAlgebra Z) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ p.eval 0 = 0 ∧ p.natDegree ≤ 4 ∧
      Polynomial.aeval (Unitization.inr s : Unitization ℂ (symmetrizedAlgebra Z)) p = 0 := by
  let φ : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun c := ∑ i : Fin 4, c i • (symmPow s i.1).val
      map_add' a b := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' r a := by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hker : LinearMap.ker φ ≠ ⊥ := fun hbot ↦ absurd
    (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot))
    (by simp)
  obtain ⟨c, hc_ker, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hc_sum : ∑ i : Fin 4, c i • symmPow s i.1 = 0 := by
    ext k
    have hsum_val : (∑ i : Fin 4, c i • symmPow s i.1).val k =
        ∑ i : Fin 4, c i * (symmPow s i.1).val k := by
      rw [bilinAlg_sum_val, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [LinearMap.BilinAlg.smul_val, smul_eq_mul]
    rw [hsum_val, LinearMap.BilinAlg.zero_val, Pi.zero_apply]
    simpa [φ] using congrFun (LinearMap.mem_ker.mp hc_ker) k
  refine ⟨∑ i : Fin 4, Polynomial.C (c i) * Polynomial.X ^ (i.1 + 1), ?_, ?_, ?_, ?_⟩
  · intro hp; apply hc0; ext i
    have hcoeff := congrArg (fun q : Polynomial ℂ ↦ q.coeff (i.1 + 1)) hp
    rw [Fin.sum_univ_four] at hcoeff
    simp only [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow] at hcoeff
    fin_cases i <;> simpa using hcoeff
  · rw [Fin.sum_univ_four]; simp
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le (c i) (i.1 + 1)).trans (by omega)
  · simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, inr_pow_succ_eq]
    have h1 : ∀ i : Fin 4,
        c i • (Unitization.inr (symmPow s i.1) : Unitization ℂ (symmetrizedAlgebra Z)) =
          Unitization.inr (c i • symmPow s i.1) := fun i ↦
      (Unitization.inr_smul ℂ (c i) (symmPow s i.1)).symm
    have hsum : ∀ (t : Finset (Fin 4)) (f : Fin 4 → symmetrizedAlgebra Z),
        ∑ i ∈ t, (Unitization.inr (f i) : Unitization ℂ (symmetrizedAlgebra Z)) =
          Unitization.inr (∑ i ∈ t, f i) := fun t f ↦ by
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, ih, Unitization.inr_add]
    simp_rw [h1]; rw [hsum, hc_sum]; simp

private theorem unitization_inr_pow_four_eq_zero (Z : ZinbielAlgebra ℂ (Fin 3 → ℂ))
    (s : symmetrizedAlgebra Z) :
    (Unitization.inr s : Unitization ℂ (symmetrizedAlgebra Z)) ^ 4 = 0 := by
  classical
  by_contra hs4
  let x : Unitization ℂ (symmetrizedAlgebra Z) := Unitization.inr s
  have hP : ∃ n : ℕ, ∃ p : Polynomial ℂ,
      p.natDegree = n ∧ p ≠ 0 ∧ p.eval 0 = 0 ∧ p.natDegree ≤ 4 ∧
        Polynomial.aeval x p = 0 :=
    let ⟨p, hp⟩ := exists_nonzero_poly_ann_inr Z s; ⟨p.natDegree, p, rfl, hp⟩
  let n := Nat.find hP
  obtain ⟨p, _, hp0, hev0, hdeg4, haev⟩ := Nat.find_spec hP
  have hmin : ∀ q : Polynomial ℂ, q ≠ 0 → q.eval 0 = 0 → q.natDegree < p.natDegree →
      Polynomial.aeval x q ≠ 0 := fun q hq0 hqev hqlt hqaev ↦
    absurd (Nat.find_min' hP ⟨q, rfl, hq0, hqev, hqlt.le.trans hdeg4, hqaev⟩) (by omega)
  let k := p.rootMultiplicity 0
  have hkpos : 0 < k := (Polynomial.rootMultiplicity_pos hp0).mpr hev0
  rcases (by simpa only [Polynomial.C_0, sub_zero] using
      Polynomial.pow_rootMultiplicity_dvd p 0 : Polynomial.X ^ k ∣ p) with ⟨g, hg_eq⟩
  have hg0 : g ≠ 0 := right_ne_zero_of_mul (hg_eq ▸ hp0)
  have hx0 : (Polynomial.X : Polynomial ℂ) ^ k ≠ 0 := pow_ne_zero k Polynomial.X_ne_zero
  have hg_ev0 : g.eval 0 ≠ 0 := fun hgr ↦ by
    rcases (by simpa only [Polynomial.C_0, sub_zero] using
        Polynomial.dvd_iff_isRoot.mpr hgr : Polynomial.X ∣ g) with ⟨g', rfl⟩
    exact (Polynomial.rootMultiplicity_le_iff hp0 0 k).mp le_rfl
      (by rw [hg_eq, Polynomial.C_0, sub_zero, pow_succ]; exact ⟨g', by ring⟩)
  by_cases hgdeg : g.natDegree = 0
  · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hgdeg
    have hc0 : c ≠ 0 := fun h0 ↦ hg0 (by rw [← hc, h0, Polynomial.C_0])
    have hp_eq : p = Polynomial.X ^ k * Polynomial.C c := by rw [hg_eq, ← hc]
    have haev' : c • x ^ k = 0 := by
      have haev_c := haev; rw [hp_eq] at haev_c
      simpa [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm] using haev_c
    have hxk : x ^ k = 0 := by
      simpa [← mul_smul, inv_mul_cancel₀ hc0] using congrArg (fun y ↦ c⁻¹ • y) haev'
    have hk4 : k ≤ 4 := by
      have hn : (Polynomial.X ^ k * Polynomial.C c).natDegree = k := by
        rw [Polynomial.natDegree_mul hx0 (Polynomial.C_ne_zero.mpr hc0),
          Polynomial.natDegree_X_pow, Polynomial.natDegree_C, add_zero]
      rwa [hp_eq, hn] at hdeg4
    exact hs4 (by rw [show (4 : ℕ) = k + (4 - k) by omega, pow_add, hxk, zero_mul])
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root g fun h ↦
      hgdeg (Polynomial.natDegree_eq_of_degree_eq_some (by simp [h]))
    have hr0 : r ≠ 0 := fun h ↦ hg_ev0 (by simpa [h] using hr.eq_zero)
    let m := p.rootMultiplicity r
    have hmpos : 0 < m :=
      (Polynomial.rootMultiplicity_pos hp0).mpr (by rw [hg_eq]; simp [hr.eq_zero])
    rcases Polynomial.pow_rootMultiplicity_dvd p r with ⟨B, hB⟩
    set A : Polynomial ℂ := (Polynomial.X - Polynomial.C r) ^ m
    have hA0 : A ≠ 0 := pow_ne_zero m (Polynomial.X_sub_C_ne_zero r)
    have hB0 : B ≠ 0 := right_ne_zero_of_mul (hB ▸ hp0)
    have hBev0 : B.eval 0 = 0 := by
      have hev_prod := congrArg (Polynomial.eval 0) hB
      rw [Polynomial.eval_mul, hev0] at hev_prod
      exact (mul_eq_zero.mp hev_prod.symm).resolve_left (by simp [A, Polynomial.eval_pow, hr0])
    have hBdeg : B.natDegree < p.natDegree := by
      have hm_eq := Polynomial.natDegree_mul hA0 hB0
      have hAdeg : A.natDegree = m := by simp [A, Polynomial.natDegree_pow]
      rw [← hB, hAdeg] at hm_eq; omega
    have hB_nroot : B.eval r ≠ 0 := fun hBr ↦ by
      rcases Polynomial.dvd_iff_isRoot.mpr hBr with ⟨B', rfl⟩
      exact (Polynomial.rootMultiplicity_le_iff hp0 r m).mp le_rfl
        (by rw [hB, pow_succ]; exact ⟨B', by ring⟩)
    have hcop : IsCoprime A B := by
      rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ A B]
      intro a; by_cases ha : a = r
      · right; simpa [ha] using hB_nroot
      · left; simp only [A, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          Algebra.algebraMap_self, RingHom.id_apply]
        exact pow_ne_zero m (sub_ne_zero.mpr ha)
    rcases hcop with ⟨P, Q, hPQ⟩
    let e' : Unitization ℂ (symmetrizedAlgebra Z) :=
      Polynomial.aeval x Q * Polynomial.aeval x B
    have hfst : e'.toProd.1 = 0 := by
      have h1 : Unitization.fstHom ℂ (symmetrizedAlgebra Z) e' =
          Polynomial.aeval (Unitization.fstHom ℂ (symmetrizedAlgebra Z) x) (Q * B) := by
        simpa [e', map_mul] using (Polynomial.aeval_algHom_apply
          (Unitization.fstHom ℂ (symmetrizedAlgebra Z)) x (Q * B)).symm
      rw [Unitization.fstHom_apply] at h1
      have hfstx : Unitization.fstHom ℂ (symmetrizedAlgebra Z) x = 0 := rfl
      rw [hfstx] at h1; simpa [hBev0] using h1
    have hidem : e' * e' = e' := by
      have hzero : Polynomial.aeval x ((Q * B) * (Q * B) - (Q * B)) = 0 := by
        rw [show (Q * B) * (Q * B) - (Q * B) = (-Q * P) * (A * B) by
          linear_combination (Q * B) * hPQ, map_mul, ← hB, haev, mul_zero]
      simp only [map_sub, map_mul] at hzero; exact sub_eq_zero.mp hzero
    have heB : e' * Polynomial.aeval x B = Polynomial.aeval x B := by
      have hzero : Polynomial.aeval x ((Q * B) * B - B) = 0 := by
        rw [show (Q * B) * B - B = (-P) * (A * B) by linear_combination B * hPQ,
          map_mul, ← hB, haev, mul_zero]
      simp only [map_sub, map_mul] at hzero; exact sub_eq_zero.mp hzero
    have he'_ne : e' ≠ 0 := fun h0 ↦
      hmin B hB0 hBev0 hBdeg (by rw [h0, zero_mul] at heB; exact heB.symm)
    let e : symmetrizedAlgebra Z := e'.toProd.2
    have he_eq : Unitization.inr e = e' := Unitization.ext hfst.symm rfl
    have he_mul : e * e = e := Unitization.inr_injective (R := ℂ) (by
      rw [Unitization.inr_mul, he_eq, hidem])
    have he_ne : e ≠ 0 := fun h0 ↦ he'_ne (by rw [← he_eq, h0]; rfl)
    let e₀ : algRing Z := (symmEquiv Z).symm e
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ he_ne (by simpa [e₀] using congrArg (symmEquiv Z) h0)
    have he₀_idem : e₀ * e₀ + e₀ * e₀ = e₀ := (symmEquiv Z).injective (by
      rw [← symmEquiv_mul_eq]; simp only [e₀, LinearEquiv.apply_symm_apply, he_mul])
    exact he₀_ne (no_nonzero_symm_idempotent Z he₀_idem)

private theorem symmPow_four_eq_zero (Z : ZinbielAlgebra ℂ (Fin 3 → ℂ))
    (x : algRing Z) :
    let s := symmEquiv Z x
    s * (s * (s * s)) = 0 := by
  intro s
  have h := unitization_inr_pow_four_eq_zero Z s
  rw [show (4 : ℕ) = 3 + 1 by rfl, inr_pow_succ_eq] at h
  simpa [symmPow] using Unitization.inr_injective (R := ℂ) h

end SymmetrizedNilpotency

section BasisAndLinearAlgebra

private theorem finrank_algRing_eq_three (Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)) :
    Module.finrank ℂ (algRing Z) = 3 := by
  rw [← (LinearMap.toBilinAlg Z.prec).finrank_eq, Module.finrank_fin_fun]

private theorem center_mul_left {Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)} {e : algRing Z}
    (he : e ∈ zinbielCenter Z) (x : algRing Z) : e * x = 0 :=
  ((NonAssocAlgebra.mem_annihilator_iff).mp he x).1

private theorem center_mul_right {Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)} {e : algRing Z}
    (he : e ∈ zinbielCenter Z) (x : algRing Z) : x * e = 0 :=
  ((NonAssocAlgebra.mem_annihilator_iff).mp he x).2

private theorem exists_not_mem_span_of_lt {Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)}
    (s : Finset (algRing Z)) (hs : s.card < 3) :
    ∃ u : algRing Z, u ∉ Submodule.span ℂ (s : Set (algRing Z)) := by
  classical
  have hne : Submodule.span ℂ (s : Set (algRing Z)) ≠ ⊤ := fun htop ↦ by
    have hfin := congrArg (fun W : Submodule ℂ (algRing Z) ↦ Module.finrank ℂ W) htop
    rw [finrank_top, finrank_algRing_eq_three] at hfin
    have hle : Module.finrank ℂ (Submodule.span ℂ (s : Set (algRing Z))) ≤ s.card := by
      simpa [Finset.toFinset_coe] using finrank_span_le_card (s : Set (algRing Z))
    omega
  by_contra h; push Not at h; exact hne (eq_top_iff.mpr fun x _ ↦ h x)

private theorem linearIndependent_pair_of_not_mem {Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)}
    {u v : algRing Z} (hu : u ≠ 0) (hv : v ∉ Submodule.span ℂ {u}) :
    LinearIndependent ℂ ![u, v] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hc1 : c 1 = 0 := by
    by_contra h1; apply hv
    have h2 : c 1 • v = (-c 0) • u := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hc
    have hvu : v = (-(c 1)⁻¹ * c 0) • u := by
      calc v = (c 1)⁻¹ • (c 1 • v) := by rw [← mul_smul, inv_mul_cancel₀ h1, one_smul]
        _ = (-(c 1)⁻¹ * c 0) • u := by rw [h2, ← mul_smul]; ring_nf
    exact hvu ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_smul, add_zero, smul_eq_zero] at hc; exact hc.resolve_right hu
  intro i; fin_cases i <;> assumption

private theorem linearIndependent_triple_of_not_mem {Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)}
    {u v w : algRing Z} (huv : LinearIndependent ℂ ![u, v])
    (hw : w ∉ Submodule.span ℂ ({u, v} : Set (algRing Z))) :
    LinearIndependent ℂ ![u, v, w] := by
  rw [Fintype.linearIndependent_iff] at huv ⊢; intro c hc
  rw [Fin.sum_univ_three] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have hc2 : c 2 = 0 := by
    by_contra h2; apply hw
    have h3 : c 2 • w = (-c 0) • u + (-c 1) • v := by
      have hneg : c 2 • w = -(c 0 • u + c 1 • v) := eq_neg_of_add_eq_zero_right hc
      rwa [neg_add, ← neg_smul, ← neg_smul] at hneg
    have hwuv : w = (-(c 2)⁻¹ * c 0) • u + (-(c 2)⁻¹ * c 1) • v := by
      calc w = (c 2)⁻¹ • (c 2 • w) := by rw [← mul_smul, inv_mul_cancel₀ h2, one_smul]
        _ = (-(c 2)⁻¹ * c 0) • u + (-(c 2)⁻¹ * c 1) • v := by
          rw [h3, smul_add, ← mul_smul, ← mul_smul]; ring_nf
    exact hwuv ▸ Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert u _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))))
  rw [hc2, zero_smul, add_zero] at hc
  have hc01 := huv ![c 0, c 1] (by simpa [Fin.sum_univ_two] using hc)
  intro i; fin_cases i <;> [exact hc01 0; exact hc01 1; exact hc2]

private noncomputable def zinbielEquivOfBasis (Z₁ Z₂ : ZinbielAlgebra ℂ (Fin 3 → ℂ))
    (γ : Fin 3 → Fin 3 → Fin 3 → ℂ)
    (hprec : ∀ x y : Fin 3 → ℂ, Z₂.prec x y = structBil γ x y)
    (v : Fin 3 → algRing Z₁) (hli : LinearIndependent ℂ v)
    (hmul : ∀ i j : Fin 3, v i * v j = ∑ k : Fin 3, γ i j k • v k) :
    ZinbielEquiv Z₁ Z₂ :=
  let b : Module.Basis (Fin 3) ℂ (algRing Z₁) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [finrank_algRing_eq_three])
  let e : algRing Z₂ ≃ₗ[ℂ] algRing Z₁ :=
    (LinearMap.ofBilinAlg Z₂.prec).trans b.equivFun.symm
  let eAlg : algRing Z₂ ≃ₙₐ[ℂ] algRing Z₁ :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := e.map_smul
      map_mul' x y := by
        have he_apply : ∀ z : algRing Z₂, e z = ∑ k : Fin 3, z.val k • v k := fun z ↦ by
          change b.equivFun.symm z.val = ∑ k : Fin 3, z.val k • v k
          simp [Module.Basis.equivFun_symm_apply, b]
        rw [he_apply (x * y), he_apply x, he_apply y, Finset.sum_mul]
        simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
          hmul, Finset.smul_sum, smul_smul]
        have hval : ∀ k, (x * y).val k =
            ∑ i : Fin 3, ∑ j : Fin 3, x.val i * y.val j * γ i j k := fun k ↦ by
          rw [LinearMap.BilinAlg.mul_val, hprec, structBil_apply]
        simp_rw [hval, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm }
  eAlg.symm

private theorem linearIndependent_swap12 {Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)}
    {u v w : algRing Z} (h : LinearIndependent ℂ ![u, v, w]) :
    LinearIndependent ℂ ![u, w, v] := by
  rw [Fintype.linearIndependent_iff] at h ⊢; intro c hc
  have h' := h ![c 0, c 2, c 1] (by
    rw [Fin.sum_univ_three] at hc ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc ⊢
    rw [← hc]; abel)
  intro i; fin_cases i <;> [exact h' 0; exact h' 2; exact h' 1]

private theorem linearIndependent_rot {Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)}
    {a b c : algRing Z} (h : LinearIndependent ℂ ![a, b, c]) :
    LinearIndependent ℂ ![b, c, a] := by
  rw [Fintype.linearIndependent_iff] at h ⊢; intro d hd
  have h' := h ![d 2, d 0, d 1] (by
    rw [Fin.sum_univ_three] at hd ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hd ⊢
    rw [← hd]; abel)
  intro i; fin_cases i <;> [exact h' 1; exact h' 2; exact h' 0]

private theorem linearIndependent_tri_transform {Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)}
    {u v e : algRing Z} (h : LinearIndependent ℂ ![u, v, e]) (a : ℂ) {r s : ℂ}
    (hr : r ≠ 0) (hs : s ≠ 0) :
    LinearIndependent ℂ ![u, r • (v - a • u), s • e] := by
  rw [Fintype.linearIndependent_iff] at h ⊢; intro c hc
  rw [Fin.sum_univ_three] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have h' := h ![c 0 - c 1 * r * a, c 1 * r, c 2 * s] (by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hc]
    simp only [sub_smul, smul_sub, smul_smul, mul_assoc]; module)
  have hc1 : c 1 = 0 := (mul_eq_zero.mp (h' 1)).resolve_right hr
  have hc2 : c 2 = 0 := (mul_eq_zero.mp (h' 2)).resolve_right hs
  have hc0 : c 0 = 0 := by
    have h0 := h' 0; dsimp at h0; rwa [hc1, zero_mul, zero_mul, sub_zero] at h0
  intro i; fin_cases i <;> assumption

private theorem exists_basis_with_last {Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)}
    {u e : algRing Z} (hli : LinearIndependent ℂ ![u, e]) :
    ∃ w : algRing Z, LinearIndependent ℂ ![u, w, e] := by
  classical
  obtain ⟨w, hw⟩ := exists_not_mem_span_of_lt {u, e}
    ((Finset.card_insert_le u {e}).trans_lt (by simp))
  rw [Finset.coe_insert, Finset.coe_singleton] at hw
  exact ⟨w, linearIndependent_swap12 (linearIndependent_triple_of_not_mem hli hw)⟩

private theorem exists_basis_from_nonzero {Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)}
    {e : algRing Z} (he : e ≠ 0) :
    ∃ f₀ f₁ : algRing Z, LinearIndependent ℂ ![f₀, f₁, e] := by
  classical
  obtain ⟨f₀, hf₀⟩ := exists_not_mem_span_of_lt ({e} : Finset (algRing Z)) (by simp)
  rw [Finset.coe_singleton] at hf₀
  obtain ⟨f₁, hf₁⟩ := exists_not_mem_span_of_lt {e, f₀}
    ((Finset.card_insert_le e {f₀}).trans_lt (by simp))
  rw [Finset.coe_insert, Finset.coe_singleton] at hf₁
  exact ⟨f₀, f₁, linearIndependent_rot
    (linearIndependent_triple_of_not_mem (linearIndependent_pair_of_not_mem he hf₀) hf₁)⟩

end BasisAndLinearAlgebra

section CubeNonZeroCase

private theorem equiv_z3Seven_of_cube_ne_zero (Z : ZinbielAlgebra ℂ (Fin 3 → ℂ))
    {u : algRing Z} (hu : let s := symmEquiv Z u; s * (s * s) ≠ 0) :
    Nonempty (ZinbielEquiv Z (z3Seven ℂ)) := by
  let e₀ := u
  let e₁ := u * u
  let e₂ := (u * u) * u
  have h01 : e₀ * e₁ = (2 : ℂ)⁻¹ • e₂ := by
    have hz := zinbiel_mul_assoc_symm Z u u u
    change e₂ = e₀ * (e₁ + e₁) at hz
    rw [← two_smul ℂ e₁, mul_smul_comm] at hz
    calc e₀ * e₁ = (2 : ℂ)⁻¹ • ((2 : ℂ) • (e₀ * e₁)) := by
          rw [← mul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
      _ = (2 : ℂ)⁻¹ • e₂ := by rw [← hz]
  have hcube : symmEquiv Z u * (symmEquiv Z u * symmEquiv Z u) = (3 : ℂ) • symmEquiv Z e₂ := by
    rw [symmEquiv_mul_eq, symmEquiv_mul_eq, ← map_smul]
    congr 1
    calc u * (u * u + u * u) + (u * u + u * u) * u = 2 • (u * e₁) + 2 • (e₁ * u) := by
          simp only [e₁, two_smul, mul_add, add_mul]
      _ = 2 • ((2 : ℂ)⁻¹ • e₂) + 2 • e₂ := by rw [h01]
      _ = (3 : ℂ) • e₂ := by
          rw [← Nat.cast_smul_eq_nsmul ℂ 2, ← Nat.cast_smul_eq_nsmul ℂ 2, ← mul_smul, ← add_smul]
          congr 1; norm_num
  have he₂_ne : e₂ ≠ 0 := fun h0 ↦ hu (by simp only [hcube, h0, map_zero, smul_zero])
  have he₂₀ : e₂ * e₀ = (2 : ℂ) • (e₁ * e₁) := by
    calc e₂ * e₀ = e₁ * (e₁ + e₁) := zinbiel_mul_assoc_symm Z (u * u) u u
      _ = (2 : ℂ) • (e₁ * e₁) := by rw [← two_smul ℂ e₁, mul_smul_comm]
  have he₁₁ : e₁ * e₁ = ((3 : ℂ) / 2) • (e₀ * e₂) := by
    calc e₁ * e₁ = u * (u * e₁ + e₁ * u) := zinbiel_mul_assoc_symm Z u u e₁
      _ = u * (((3 : ℂ) / 2) • e₂) := by
          rw [show u * e₁ = (2 : ℂ)⁻¹ • e₂ from h01, show e₁ * u = e₂ from rfl]
          congr 1
          conv_lhs => rhs; rw [← one_smul ℂ e₂]
          rw [← add_smul]; congr 1; norm_num
      _ = ((3 : ℂ) / 2) • (e₀ * e₂) := mul_smul_comm _ _ _
  have he₀₂ : e₀ * e₂ = 0 := by
    have h4 := symmPow_four_eq_zero Z u
    dsimp only at h4
    rw [hcube, mul_smul_comm, symmEquiv_mul_eq] at h4
    have h4' : (3 : ℂ) • (e₀ * e₂ + e₂ * e₀) = 0 := (symmEquiv Z).injective (by simpa using h4)
    have h4'' : e₀ * e₂ + e₂ * e₀ = 0 := (smul_eq_zero.mp h4').resolve_left (by norm_num)
    have hsum : e₀ * e₂ + e₂ * e₀ = (4 : ℂ) • (e₀ * e₂) := by
      rw [he₂₀, he₁₁, ← mul_smul]
      conv_lhs => lhs; rw [← one_smul ℂ (e₀ * e₂)]
      rw [← add_smul]; congr 1; norm_num
    rw [hsum] at h4''
    exact (smul_eq_zero.mp h4'').resolve_left (by norm_num)
  have he₁₁_0 : e₁ * e₁ = 0 := by rw [he₁₁, he₀₂, smul_zero]
  have he₂₀_0 : e₂ * e₀ = 0 := by rw [he₂₀, he₁₁_0, smul_zero]
  have he₁₂ : e₁ * e₂ = 0 := by
    rw [show e₁ * e₂ = u * (u * e₂ + e₂ * u) from zinbiel_mul_assoc_symm Z u u e₂,
      he₀₂, he₂₀_0, add_zero, mul_zero]
  have he₂₁ : e₂ * e₁ = 0 := by
    calc e₂ * e₁ = e₁ * (u * e₁ + e₁ * u) := zinbiel_mul_assoc_symm Z e₁ u e₁
      _ = e₁ * ((2 : ℂ)⁻¹ • e₂ + e₂) := by
          rw [show u * e₁ = (2 : ℂ)⁻¹ • e₂ from h01, show e₁ * u = e₂ from rfl]
      _ = 0 := by rw [mul_add, mul_smul_comm, he₁₂, smul_zero, add_zero]
  have he₂₂ : e₂ * e₂ = 0 := by
    rw [show e₂ * e₂ = e₁ * (u * e₂ + e₂ * u) from zinbiel_mul_assoc_symm Z e₁ u e₂,
      he₀₂, he₂₀_0, add_zero, mul_zero]
  let v : Fin 3 → algRing Z := ![e₀, e₁, e₂]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_three] at hc
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    have hmul1 : (c 0 • e₀ + c 1 • e₁ + c 2 • e₂) * e₀ = 0 := by rw [hc, zero_mul]
    simp only [add_mul, smul_mul_assoc, show e₀ * e₀ = e₁ from rfl,
      show e₁ * e₀ = e₂ from rfl, he₂₀_0, smul_zero, add_zero] at hmul1
    have hmul2 : (c 0 • e₁ + c 1 • e₂) * e₀ = 0 := by rw [hmul1, zero_mul]
    simp only [add_mul, smul_mul_assoc, show e₁ * e₀ = e₂ from rfl, he₂₀_0,
      smul_zero, add_zero] at hmul2
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hmul2).resolve_right he₂_ne
    have hc1 : c 1 = 0 := (smul_eq_zero.mp (by simpa [hc0] using hmul1)).resolve_right he₂_ne
    have hc2 : c 2 = 0 := (smul_eq_zero.mp (by simpa [hc0, hc1] using hc)).resolve_right he₂_ne
    intro i; fin_cases i <;> assumption
  refine ⟨zinbielEquivOfBasis Z (z3Seven ℂ) (z3SevenStruct ℂ) (z3Seven_prec_apply ℂ) v hli ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [v, Fin.sum_univ_three, show e₀ * e₀ = e₁ from rfl,
      show e₁ * e₀ = e₂ from rfl, h01, he₀₂, he₁₁_0, he₁₂, he₂₀_0, he₂₁, he₂₂]

end CubeNonZeroCase

section EquivalenceAndNonIsomorphism

/-- `Z₃⁶(0)` is isomorphic to `Z₃⁵` via `e₀ ↦ f₁`, `e₁ ↦ f₀ - f₁`, `e₂ ↦ f₂`. -/
theorem z3Six_equiv_z3Five_of_zero :
    Nonempty (ZinbielEquiv (z3Six ℂ 0) (z3Five ℂ)) := by
  let f₀ := structBasis (z3Six ℂ 0) 0
  let f₁ := structBasis (z3Six ℂ 0) 1
  let f₂ := structBasis (z3Six ℂ 0) 2
  have hf00 : f₀ * f₀ = f₂ := by ext k; fin_cases k <;> simp [f₀, f₂, Fin.sum_univ_three]
  have hf01 : f₀ * f₁ = f₂ := by ext k; fin_cases k <;> simp [f₀, f₁, f₂, Fin.sum_univ_three]
  have hf10 : f₁ * f₀ = 0 := by ext k; fin_cases k <;> simp [f₀, f₁, Fin.sum_univ_three]
  have hf11 : f₁ * f₁ = 0 := by ext k; fin_cases k <;> simp [f₁, Fin.sum_univ_three]
  have hf2_c : f₂ ∈ zinbielCenter (z3Six ℂ 0) := by
    rw [NonAssocAlgebra.mem_annihilator_iff]
    intro y
    constructor <;> ext k <;> fin_cases k <;> simp [f₂, Fin.sum_univ_three]
  let v : Fin 3 → algRing (z3Six ℂ 0) := ![f₁, f₀ - f₁, f₂]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc1 : c 1 = 0 := by
      simpa [v, Fin.sum_univ_three, f₀, f₁, f₂] using
        congrArg (fun x : algRing (z3Six ℂ 0) ↦ x.val 0) hc
    have hc0 : c 0 = 0 := by
      simpa [v, Fin.sum_univ_three, f₀, f₁, f₂, hc1] using
        congrArg (fun x : algRing (z3Six ℂ 0) ↦ x.val 1) hc
    have hc2 : c 2 = 0 := by
      simpa [v, Fin.sum_univ_three, f₀, f₁, f₂] using
        congrArg (fun x : algRing (z3Six ℂ 0) ↦ x.val 2) hc
    intro i; fin_cases i <;> assumption
  refine ⟨zinbielEquivOfBasis (z3Six ℂ 0) (z3Five ℂ) (z3FiveStruct ℂ)
    (z3Five_prec_apply ℂ) v hli ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [v, mul_sub, sub_mul, hf00, hf01, hf10, hf11,
      center_mul_left hf2_c, center_mul_right hf2_c]

private theorem z3Six_center_coord_eq_zero (lam : ℂ)
    {w : algRing (z3Six ℂ lam)} (hw : w ∈ zinbielCenter (z3Six ℂ lam)) :
    w.val 0 = 0 ∧ w.val 1 = 0 := by
  rw [NonAssocAlgebra.mem_annihilator_iff] at hw
  have h1 : w.val 0 = 0 := by
    simpa [Fin.sum_univ_three] using
      congrArg (fun x : algRing (z3Six ℂ lam) ↦ x.val 2) (hw (structBasis (z3Six ℂ lam) 0)).1
  have h2 : w.val 1 = 0 := by
    simpa [Fin.sum_univ_three, h1] using
      congrArg (fun x : algRing (z3Six ℂ lam) ↦ x.val 2) (hw (structBasis (z3Six ℂ lam) 0)).2
  exact ⟨h1, h2⟩

/-- Classification invariant for the `Z₃⁶(λ)` family (`det M_λ = λ`, equivalently the `4λ - 1`
symmetric/skew-symmetric discriminant invariant): `Z₃⁶(λ₁) ≃ Z₃⁶(λ₂)` if and only if `λ₁ = λ₂`. -/
theorem z3Six_equiv_iff (lam₁ lam₂ : ℂ) :
    Nonempty (ZinbielEquiv (z3Six ℂ lam₁) (z3Six ℂ lam₂)) ↔ lam₁ = lam₂ := by
  constructor
  · rintro ⟨e⟩
    let e₀ := structBasis (z3Six ℂ lam₁) 0
    let e₁ := structBasis (z3Six ℂ lam₁) 1
    let e₂ := structBasis (z3Six ℂ lam₁) 2
    have he₂_c : e₂ ∈ zinbielCenter (z3Six ℂ lam₁) := (NonAssocAlgebra.mem_annihilator_iff).mpr
      fun y ↦ ⟨by ext k; fin_cases k <;> simp [e₂, Fin.sum_univ_three],
        by ext k; fin_cases k <;> simp [e₂, Fin.sum_univ_three]⟩
    have hee₂_c : e e₂ ∈ zinbielCenter (z3Six ℂ lam₂) := by
      rw [NonAssocAlgebra.mem_annihilator_iff] at he₂_c ⊢
      intro y
      rw [← e.apply_symm_apply y, ← map_mul, (he₂_c (e.symm y)).1, map_zero,
        ← map_mul, (he₂_c (e.symm y)).2, map_zero]
      exact ⟨rfl, rfl⟩
    obtain ⟨h0, h1⟩ := z3Six_center_coord_eq_zero lam₂ hee₂_c
    let r : ℂ := (e e₂).val 2
    have hr : r ≠ 0 := fun hr0 ↦ by
      have hz := congrArg (fun x : algRing (z3Six ℂ lam₁) ↦ x.val 2)
        (e.injective (by simpa using (by ext k; fin_cases k; exacts [h0, h1, hr0] : e e₂ = 0)))
      simp [e₂] at hz
    let p : ℂ := (e e₀).val 0
    let q : ℂ := (e e₀).val 1
    let s : ℂ := (e e₁).val 0
    let t : ℂ := (e e₁).val 1
    have h00 : e₀ * e₀ = e₂ := by ext k; fin_cases k <;> simp [e₀, e₂, Fin.sum_univ_three]
    have h01 : e₀ * e₁ = e₂ := by ext k; fin_cases k <;> simp [e₀, e₁, e₂, Fin.sum_univ_three]
    have h10 : e₁ * e₀ = 0 := by ext k; fin_cases k <;> simp [e₀, e₁, Fin.sum_univ_three]
    have h11 : e₁ * e₁ = lam₁ • e₂ := by
      ext k; fin_cases k <;> simp [e₁, e₂, Fin.sum_univ_three]
    have eq1 : p ^ 2 + p * q + lam₂ * q ^ 2 = r := by
      have h := congrArg (fun x : algRing (z3Six ℂ lam₂) ↦ x.val 2) (map_mul e e₀ e₀)
      rw [h00] at h; simp [Fin.sum_univ_three] at h
      dsimp only [p, q, r]; linear_combination -h
    have eq2 : p * s + p * t + lam₂ * q * t = r := by
      have h := congrArg (fun x : algRing (z3Six ℂ lam₂) ↦ x.val 2) (map_mul e e₀ e₁)
      rw [h01] at h; simp [Fin.sum_univ_three] at h
      dsimp only [p, q, s, t, r]; linear_combination -h
    have eq3 : s * p + s * q + lam₂ * t * q = 0 := by
      have h := congrArg (fun x : algRing (z3Six ℂ lam₂) ↦ x.val 2) (map_mul e e₁ e₀)
      rw [h10, map_zero] at h; simp [Fin.sum_univ_three] at h
      dsimp only [p, q, s, t]; linear_combination -h
    have eq4 : s ^ 2 + s * t + lam₂ * t ^ 2 = lam₁ * r := by
      have h := congrArg (fun x : algRing (z3Six ℂ lam₂) ↦ x.val 2) (map_mul e e₁ e₁)
      rw [h11, map_smul] at h; simp [Fin.sum_univ_three] at h
      dsimp only [s, t, r]; linear_combination -h
    have hdet : p * t - s * q = r := by linear_combination eq2 - eq3
    have hsq : (lam₂ - lam₁) * r ^ 2 = 0 := by
      linear_combination (-lam₂ * (p * t - s * q + r)) * hdet +
        (s ^ 2 + s * t + lam₂ * t ^ 2) * eq1 + r * eq4 -
        (s * p + s * q + lam₂ * t * q) * eq2 - r * eq3
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right (pow_ne_zero 2 hr))).symm
  · rintro rfl
    exact ⟨NonUnitalAlgEquiv.refl ℂ _⟩

end EquivalenceAndNonIsomorphism

section CubeZeroCase

private theorem linearIndependent_mul_self {Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)}
    {u : algRing Z} (hu : u * u ≠ 0) (hc : u * u ∈ zinbielCenter Z) :
    LinearIndependent ℂ ![u, u * u] := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  have hmul : (c 0 • u + c 1 • (u * u)) * u = 0 := by
    simpa [Fin.sum_univ_two] using congrArg (· * u) hsum
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, center_mul_left hc u, smul_zero, add_zero] at hmul
  have hc0 : c 0 = 0 := (smul_eq_zero.mp hmul).resolve_right hu
  have hc1 : c 1 = 0 :=
    (smul_eq_zero.mp (by simpa [Fin.sum_univ_two, hc0] using hsum)).resolve_right hu
  intro i; fin_cases i <;> assumption

private theorem symm_triple_eq_zero_of_cube_zero (Z : ZinbielAlgebra ℂ (Fin 3 → ℂ))
    (hc : ∀ s : symmetrizedAlgebra Z, s * (s * s) = 0)
    (x y z : symmetrizedAlgebra Z) : x * y * z = 0 := by
  let x' : Unitization ℂ (symmetrizedAlgebra Z) := Unitization.inr x
  let y' : Unitization ℂ (symmetrizedAlgebra Z) := Unitization.inr y
  let z' : Unitization ℂ (symmetrizedAlgebra Z) := Unitization.inr z
  have hcube : ∀ u : symmetrizedAlgebra Z,
      (Unitization.inr u : Unitization ℂ (symmetrizedAlgebra Z)) ^ 3 = 0 := fun u ↦ by
    rw [show ∀ a : Unitization ℂ (symmetrizedAlgebra Z), a ^ 3 = a * a * a from fun a ↦ by ring,
      ← Unitization.inr_mul, ← Unitization.inr_mul, mul_comm (u * u) u, hc u]; rfl
  have hzero : (6 : Unitization ℂ (symmetrizedAlgebra Z)) * (x' * y' * z') = 0 := by
    have hpol : (6 : Unitization ℂ (symmetrizedAlgebra Z)) * (x' * y' * z') =
        (x' + y' + z') ^ 3 - (x' + y') ^ 3 - (x' + z') ^ 3 - (y' + z') ^ 3 +
          x' ^ 3 + y' ^ 3 + z' ^ 3 := by ring
    rw [hpol]; dsimp only [x', y', z']
    simp only [← Unitization.inr_add, hcube, sub_zero, add_zero]
  have h6 : (6 : Unitization ℂ (symmetrizedAlgebra Z)) * (x' * y' * z') =
      Unitization.inr ((6 : ℂ) • (x * y * z)) := by
    dsimp only [x', y', z']
    rw [← Unitization.inr_mul, ← Unitization.inr_mul, Unitization.inr_smul]
    calc (6 : Unitization ℂ (symmetrizedAlgebra Z)) * Unitization.inr (x * y * z) =
          ((6 : ℕ) : Unitization ℂ (symmetrizedAlgebra Z)) * Unitization.inr (x * y * z) := by
            norm_cast
      _ = (6 : ℕ) • Unitization.inr (x * y * z) := by rw [nsmul_eq_mul]
      _ = (6 : ℂ) • Unitization.inr (x * y * z) := by
            rw [← Nat.cast_smul_eq_nsmul ℂ 6]; norm_num
  rw [h6] at hzero
  exact (smul_eq_zero.mp (Unitization.inr_injective (R := ℂ) hzero)).resolve_left (by norm_num)

private theorem finrank_span_mul_le_one_of_ann {S : Type*} [NonUnitalNonAssocRing S]
    [Module ℂ S] [Module.Finite ℂ S] [IsScalarTower ℂ S S] [SMulCommClass ℂ S S]
    (hdim : Module.finrank ℂ S = 3)
    (hann : ∀ x y z : S, (x * y) * z = 0 ∧ z * (x * y) = 0) :
    Module.finrank ℂ (Submodule.span ℂ {w : S | ∃ x y : S, x * y = w}) ≤ 1 := by
  let I : Submodule ℂ S := Submodule.span ℂ {w : S | ∃ x y : S, x * y = w}
  have hI_ann : ∀ w ∈ I, ∀ z : S, w * z = 0 ∧ z * w = 0 := fun w hw ↦ by
    refine Submodule.span_induction (p := fun w _ ↦ ∀ z : S, w * z = 0 ∧ z * w = 0)
      ?_ (fun _ ↦ by simp)
      (fun a b _ _ ha hb z ↦ by
        simp only [add_mul, mul_add, (ha z).1, (hb z).1, (ha z).2, (hb z).2, add_zero, and_self])
      (fun r a _ ha z ↦ by
        simp only [smul_mul_assoc, mul_smul_comm, (ha z).1, (ha z).2, smul_zero, and_self]) hw
    rintro _ ⟨x, y, rfl⟩ z; exact hann x y z
  by_contra hlt
  have hlt' : ¬Module.finrank ℂ I ≤ 1 := hlt
  have h2 : 2 ≤ Module.finrank ℂ I := by omega
  by_cases htop : I = ⊤
  · have hbot : I = ⊥ := eq_bot_iff.mpr fun w hw ↦ by
      refine Submodule.span_induction (p := fun w _ ↦ w = 0) ?_ rfl
        (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun r a _ ha ↦ by simp [ha]) hw
      rintro _ ⟨x, y, rfl⟩; exact (hI_ann x (htop ▸ Submodule.mem_top) y).1
    rw [hbot, finrank_bot] at h2; omega
  · obtain ⟨u, hu⟩ : ∃ u : S, u ∉ I := by
      by_contra h; push Not at h; exact htop (eq_top_iff.mpr fun x _ ↦ h x)
    have hlt_sup : I < I ⊔ Submodule.span ℂ {u} := lt_of_le_of_ne le_sup_left fun heq ↦ hu <| by
      rw [heq]; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton u))
    have hrank_gt : 2 < Module.finrank ℂ ↥(I ⊔ Submodule.span ℂ {u}) :=
      lt_of_le_of_lt h2 (Submodule.finrank_lt_finrank_of_lt hlt_sup)
    have hrank_le : Module.finrank ℂ ↥(I ⊔ Submodule.span ℂ {u}) ≤ 3 :=
      (Submodule.finrank_le _).trans_eq hdim
    have hsup_top : I ⊔ Submodule.span ℂ {u} = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    have hsub : I ≤ Submodule.span ℂ {u * u} := by
      rw [Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩
      rcases Submodule.mem_sup.mp (hsup_top ▸ Submodule.mem_top : x ∈ I ⊔ Submodule.span ℂ {u})
        with ⟨w₁, hw₁, _, hs₁, rfl⟩
      rcases Submodule.mem_sup.mp (hsup_top ▸ Submodule.mem_top : y ∈ I ⊔ Submodule.span ℂ {u})
        with ⟨w₂, hw₂, _, hs₂, rfl⟩
      rcases Submodule.mem_span_singleton.mp hs₁ with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hs₂ with ⟨b, rfl⟩
      have hmul : (w₁ + a • u) * (w₂ + b • u) = (a * b) • (u * u) := by
        rw [add_mul, mul_add, mul_add, (hI_ann w₁ hw₁ w₂).1, (hI_ann w₁ hw₁ (b • u)).1,
          (hI_ann w₂ hw₂ (a • u)).2, smul_mul_assoc, mul_smul_comm, smul_smul]; simp
      rw [hmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hle1 : Module.finrank ℂ I ≤ 1 := by
      classical
      exact (Submodule.finrank_mono hsub).trans
        ((finrank_span_le_card ({u * u} : Set S)).trans (by simp))
    omega

private theorem mul_mem_center_and_span_of_cube_zero (Z : ZinbielAlgebra ℂ (Fin 3 → ℂ))
    (hc : ∀ s : symmetrizedAlgebra Z, s * (s * s) = 0) :
    ∃ e₂ : algRing Z, e₂ ∈ zinbielCenter Z ∧
      ∀ x y : algRing Z, x * y ∈ Submodule.span ℂ {e₂} := by
  have : Module.Finite ℂ (symmetrizedAlgebra Z) :=
    Module.Finite.equiv (LinearMap.toBilinAlg Z.totalMul)
  have : Module.Finite ℂ (algRing Z) := Module.Finite.equiv (LinearMap.toBilinAlg Z.prec)
  have h3 := symm_triple_eq_zero_of_cube_zero Z hc
  have hdimS : Module.finrank ℂ (symmetrizedAlgebra Z) = 3 := by
    rw [(symmEquiv Z).symm.finrank_eq, finrank_algRing_eq_three]
  have hI_le := finrank_span_mul_le_one_of_ann hdimS fun x y z ↦
    ⟨h3 x y z, mul_comm z (x * y) ▸ h3 x y z⟩
  let I : Submodule ℂ (symmetrizedAlgebra Z) :=
    Submodule.span ℂ {w : symmetrizedAlgebra Z | ∃ x y : symmetrizedAlgebra Z, x * y = w}
  by_cases hI0 : I = ⊥
  · have hskew : ∀ x y : algRing Z, x * y + y * x = 0 := fun x y ↦ by
      have hmem : symmEquiv Z x * symmEquiv Z y ∈ I :=
        Submodule.subset_span ⟨symmEquiv Z x, symmEquiv Z y, rfl⟩
      rw [hI0, Submodule.mem_bot, symmEquiv_mul_eq] at hmem
      exact (symmEquiv Z).injective (by simpa using hmem)
    let M : Submodule ℂ (algRing Z) :=
      Submodule.span ℂ {w : algRing Z | ∃ x y : algRing Z, x * y = w}
    have hM_le : M ≤ zinbielCenter Z := by
      rw [Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩
      refine (NonAssocAlgebra.mem_annihilator_iff).mpr fun z ↦ ?_
      have hL : (x * y) * z = 0 := by rw [zinbiel_mul_assoc_symm Z x y z, hskew y z, mul_zero]
      have hR : z * (x * y) = 0 := by have h := hskew (x * y) z; rwa [hL, zero_add] at h
      exact ⟨hL, hR⟩
    have hM_rank : Module.finrank ℂ M ≤ 1 :=
      finrank_span_mul_le_one_of_ann (finrank_algRing_eq_three Z) fun x y z ↦
        (NonAssocAlgebra.mem_annihilator_iff).mp (hM_le (Submodule.subset_span ⟨x, y, rfl⟩)) z
    by_cases hM0 : M = ⊥
    · refine ⟨0, Submodule.zero_mem _, fun x y ↦ ?_⟩
      have hmem : x * y ∈ M := Submodule.subset_span ⟨x, y, rfl⟩
      rw [hM0, Submodule.mem_bot] at hmem; rw [hmem]; exact Submodule.zero_mem _
    · obtain ⟨e₂, he₂M, he₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
      have hspan_eq : Submodule.span ℂ {e₂} = M := by
        refine Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem e₂ M).mpr he₂M) ?_
        have h1 : Module.finrank ℂ (Submodule.span ℂ {e₂}) = 1 := finrank_span_singleton he₂0
        have h2 : 1 ≤ Module.finrank ℂ M := h1 ▸ Submodule.finrank_mono
          ((Submodule.span_singleton_le_iff_mem e₂ M).mpr he₂M)
        omega
      exact ⟨e₂, hM_le he₂M, fun x y ↦ hspan_eq ▸ Submodule.subset_span ⟨x, y, rfl⟩⟩
  · have hsq_ne : ∃ u : algRing Z, u * u ≠ 0 := by
      by_contra hsq; push Not at hsq; apply hI0; rw [eq_bot_iff]
      intro w hw
      refine Submodule.span_induction (p := fun w _ ↦ w = 0) ?_ rfl
        (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun r a _ ha ↦ by simp [ha]) hw
      rintro _ ⟨x, y, rfl⟩
      have hxy : (symmEquiv Z).symm x * (symmEquiv Z).symm y +
          (symmEquiv Z).symm y * (symmEquiv Z).symm x = 0 := by
        have hadd := hsq ((symmEquiv Z).symm x + (symmEquiv Z).symm y)
        rwa [add_mul, mul_add, mul_add, hsq _, hsq _, zero_add, add_zero] at hadd
      have hmul := congrArg (symmEquiv Z) hxy
      rw [← symmEquiv_mul_eq] at hmul; simpa using hmul
    obtain ⟨u, hu⟩ := hsq_ne
    let e₂ := u * u
    have he₂_ne : e₂ ≠ 0 := hu
    have hs₂_ne : symmEquiv Z e₂ ≠ 0 := fun h ↦
      he₂_ne ((symmEquiv Z).injective (by simpa using h))
    have hs₂_mem : symmEquiv Z e₂ ∈ I := by
      have h2mem : symmEquiv Z u * symmEquiv Z u ∈ I :=
        Submodule.subset_span ⟨symmEquiv Z u, symmEquiv Z u, rfl⟩
      rw [symmEquiv_mul_eq, ← two_smul ℂ e₂, map_smul] at h2mem
      have h1 := I.smul_mem (2 : ℂ)⁻¹ h2mem
      rwa [← mul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at h1
    have hI_eq : I = Submodule.span ℂ {symmEquiv Z e₂} := by
      refine (Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem (symmEquiv Z e₂) I).mpr hs₂_mem) ?_).symm
      have h1 : Module.finrank ℂ (Submodule.span ℂ {symmEquiv Z e₂}) = 1 :=
        finrank_span_singleton hs₂_ne
      have h2 : 1 ≤ Module.finrank ℂ I := h1 ▸ Submodule.finrank_mono
        ((Submodule.span_singleton_le_iff_mem (symmEquiv Z e₂) I).mpr hs₂_mem)
      have hI_le' : Module.finrank ℂ I ≤ 1 := hI_le
      omega
    have hsymm_span : ∀ x y : algRing Z, x * y + y * x ∈ Submodule.span ℂ {e₂} := fun x y ↦ by
      have hmem : symmEquiv Z (x * y + y * x) ∈ Submodule.span ℂ {symmEquiv Z e₂} := by
        rw [← hI_eq, ← symmEquiv_mul_eq]
        exact Submodule.subset_span ⟨symmEquiv Z x, symmEquiv Z y, rfl⟩
      rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
      rw [← map_smul] at hα
      rw [← (symmEquiv Z).injective hα]
      exact Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_singleton e₂))
    have he₂_symm : ∀ z : algRing Z, e₂ * z + z * e₂ = 0 := fun z ↦ by
      have h := h3 (symmEquiv Z u) (symmEquiv Z u) (symmEquiv Z z)
      rw [symmEquiv_mul_eq, ← two_smul ℂ e₂, map_smul, smul_mul_assoc,
        symmEquiv_mul_eq, ← map_smul] at h
      have h' : (2 : ℂ) • (e₂ * z + z * e₂) = 0 := (symmEquiv Z).injective (by simpa using h)
      exact (smul_eq_zero.mp h').resolve_left (by norm_num)
    have hue₂ : u * e₂ = 0 := by
      have h1 : e₂ * u = (2 : ℂ) • (u * e₂) := by
        calc e₂ * u = u * (u * u + u * u) := zinbiel_mul_assoc_symm Z u u u
          _ = (2 : ℂ) • (u * e₂) := by rw [← two_smul ℂ e₂, mul_smul_comm]
      have h2 := he₂_symm u
      rw [h1, add_comm] at h2
      have h3u : (3 : ℂ) • (u * e₂) = 0 := by
        conv_lhs at h2 => lhs; rw [← one_smul ℂ (u * e₂)]
        rw [← add_smul] at h2; convert h2 using 2; norm_num
      exact (smul_eq_zero.mp h3u).resolve_left (by norm_num)
    have he₂_c : e₂ ∈ zinbielCenter Z := (NonAssocAlgebra.mem_annihilator_iff).mpr fun z ↦ by
      rcases Submodule.mem_span_singleton.mp (hsymm_span u z) with ⟨α, hα⟩
      have hL : e₂ * z = 0 := by
        calc e₂ * z = u * (u * z + z * u) := zinbiel_mul_assoc_symm Z u u z
          _ = α • (u * e₂) := by rw [← hα, mul_smul_comm]
          _ = 0 := by rw [hue₂, smul_zero]
      exact ⟨hL, by have h := he₂_symm z; rwa [hL, zero_add] at h⟩
    obtain ⟨w, hli⟩ := exists_basis_with_last (linearIndependent_mul_self he₂_ne he₂_c)
    let b : Module.Basis (Fin 3) ℂ (algRing Z) :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp [finrank_algRing_eq_three])
    have hb : ∀ i, b i = ![u, w, e₂] i := fun i ↦ by
      simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
    let a : ℂ := b.repr (u * w) 0
    let c : ℂ := b.repr (u * w) 1
    let d : ℂ := b.repr (u * w) 2
    have huw_eq : u * w = a • u + c • w + d • e₂ := by
      have hs := (b.sum_repr (u * w)).symm
      rw [Fin.sum_univ_three, hb 0, hb 1, hb 2] at hs
      simpa [a, c, d, add_assoc] using hs
    rcases Submodule.mem_span_singleton.mp (hsymm_span u w) with ⟨α, hα⟩
    have huwu : (u * w) * u = 0 := by
      calc (u * w) * u = u * (w * u + u * w) := zinbiel_mul_assoc_symm Z u w u
        _ = α • (u * e₂) := by rw [add_comm, ← hα, mul_smul_comm]
        _ = 0 := by rw [hue₂, smul_zero]
    have hwu_eq : w * u = (-a) • u + (-c) • w + (α - d) • e₂ := by
      rw [eq_sub_of_add_eq' hα.symm, huw_eq]; simp only [sub_smul, neg_smul]; module
    have hcomb : (-c * a) • u + (-(c * c)) • w + (a + c * (α - d)) • e₂ = 0 := by
      have hcalc : (u * w) * u =
          (-c * a) • u + (-(c * c)) • w + (a + c * (α - d)) • e₂ := by
        nth_rw 1 [huw_eq]
        rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
          show u * u = e₂ from rfl, center_mul_left he₂_c u,
          smul_zero, add_zero, hwu_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
        simp only [add_smul, neg_smul]; module
      rw [← hcalc, huwu]
    have hli' := (Fintype.linearIndependent_iff).mp hli
      ![-c * a, -(c * c), a + c * (α - d)] (by
        rw [Fin.sum_univ_three]
        simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hcomb)
    have hc0 : c = 0 := mul_self_eq_zero.mp (neg_eq_zero.mp (by simpa using hli' 1))
    have ha0 : a = 0 := by have h2 := hli' 2; dsimp at h2; rwa [hc0, zero_mul, add_zero] at h2
    have huw_mem : u * w ∈ Submodule.span ℂ {e₂} := by
      rw [huw_eq, ha0, hc0, zero_smul, zero_smul, zero_add, zero_add]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₂))
    have hwu_mem : w * u ∈ Submodule.span ℂ {e₂} := by
      have hα' : u * w + w * u ∈ Submodule.span ℂ {e₂} := by
        rw [← hα]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₂))
      exact (show w * u = (u * w + w * u) - u * w by abel) ▸ Submodule.sub_mem _ hα' huw_mem
    have hww_mem : w * w ∈ Submodule.span ℂ {e₂} := by
      have h2 : w * w = (2 : ℂ)⁻¹ • (w * w + w * w) := by
        rw [← two_smul ℂ (w * w), ← mul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
      exact h2 ▸ Submodule.smul_mem _ _ (hsymm_span w w)
    have hbasis_mul : ∀ i j : Fin 3, b i * b j ∈ Submodule.span ℂ {e₂} := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> dsimp <;>
        simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          show u * u = e₂ from rfl, huw_mem, hwu_mem, hww_mem,
          center_mul_left he₂_c, center_mul_right he₂_c, Submodule.zero_mem]
      exact Submodule.mem_span_singleton_self e₂
    refine ⟨e₂, he₂_c, fun x y ↦ ?_⟩
    rw [← b.sum_repr x, ← b.sum_repr y, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hbasis_mul i j))

end CubeZeroCase

section Exhaustiveness

private noncomputable def zinbielEquivOfSpanCenter {Z₁ Z₂ : ZinbielAlgebra ℂ (Fin 3 → ℂ)}
    {γ : Fin 3 → Fin 3 → Fin 3 → ℂ} (hprec : ∀ x y, Z₂.prec x y = structBil γ x y)
    {u v e : algRing Z₁} (hli : LinearIndependent ℂ ![u, v, e]) (he : e ∈ zinbielCenter Z₁)
    (h00 : u * u = γ 0 0 2 • e) (h01 : u * v = γ 0 1 2 • e)
    (h10 : v * u = γ 1 0 2 • e) (h11 : v * v = γ 1 1 2 • e)
    (hother : ∀ i j k, k ≠ 2 → γ i j k = 0)
    (h2 : ∀ k, γ 2 k 2 = 0 ∧ γ k 2 2 = 0) :
    ZinbielEquiv Z₁ Z₂ :=
  zinbielEquivOfBasis Z₁ Z₂ γ hprec ![u, v, e] hli fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, h00, h01, h10, h11, hother, h2,
        center_mul_left he, center_mul_right he]

private theorem equiv_of_center_span (Z : ZinbielAlgebra ℂ (Fin 3 → ℂ))
    {e₂ : algRing Z} (he₂_c : e₂ ∈ zinbielCenter Z)
    (hspan : ∀ x y : algRing Z, x * y ∈ Submodule.span ℂ {e₂}) :
    Nonempty (ZinbielEquiv Z (z3One ℂ)) ∨
    Nonempty (ZinbielEquiv Z (z3Two ℂ)) ∨
    Nonempty (ZinbielEquiv Z (z3Three ℂ)) ∨
    Nonempty (ZinbielEquiv Z (z3Four ℂ)) ∨
    Nonempty (ZinbielEquiv Z (z3Five ℂ)) ∨
    (∃ lam : ℂ, lam ≠ 0 ∧ Nonempty (ZinbielEquiv Z (z3Six ℂ lam))) := by
  by_cases hz : ∀ x y : algRing Z, x * y = 0
  · exact Or.inl ⟨zinbielEquivOfBasis Z (z3One ℂ) (z3OneStruct ℂ) (z3One_prec_apply ℂ)
      (structBasis Z) (structBasis Z).linearIndependent (fun i j ↦ by simp [hz])⟩
  · push Not at hz
    obtain ⟨x₀, y₀, hxy₀⟩ := hz
    have he₂_ne : e₂ ≠ 0 := fun h0 ↦ hxy₀ (by simpa [h0] using hspan x₀ y₀)
    by_cases hsq0 : ∀ x : algRing Z, x * x = 0
    · obtain ⟨f₀, f₁, hli⟩ := exists_basis_from_nonzero he₂_ne
      let b : Module.Basis (Fin 3) ℂ (algRing Z) :=
        basisOfLinearIndependentOfCardEqFinrank hli (by simp [finrank_algRing_eq_three])
      have hb : ∀ i, b i = ![f₀, f₁, e₂] i := fun i ↦ by
        simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
      have hskew : ∀ x y : algRing Z, y * x = -(x * y) := fun x y ↦ by
        have hadd := hsq0 (x + y)
        rw [add_mul, mul_add, mul_add, hsq0 x, hsq0 y, zero_add, add_zero] at hadd
        exact eq_neg_of_add_eq_zero_right hadd
      have hf₀₁ : f₀ * f₁ ≠ 0 := fun h01 ↦ hxy₀ <| by
        have h10 : f₁ * f₀ = 0 := by rw [hskew f₀ f₁, h01, neg_zero]
        have hbas : ∀ i j : Fin 3, b i * b j = 0 := fun i j ↦ by
          fin_cases i <;> fin_cases j <;> dsimp <;>
            simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              hsq0, h01, h10, center_mul_left he₂_c, center_mul_right he₂_c]
        rw [← b.sum_repr x₀, ← b.sum_repr y₀, Finset.sum_mul]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_eq_zero fun j _ ↦ by
            rw [smul_mul_assoc, mul_smul_comm, hbas i j, smul_zero, smul_zero]
      rcases Submodule.mem_span_singleton.mp (hspan f₀ f₁) with ⟨c, hc⟩
      have hc0 : c ≠ 0 := fun h0 ↦ hf₀₁ (by rw [← hc, h0, zero_smul])
      let e₂' := (2 * c) • e₂
      have hli' : LinearIndependent ℂ ![f₀, f₁, e₂'] := by
        simpa using linearIndependent_tri_transform hli 0 one_ne_zero
          (mul_ne_zero (by norm_num) hc0)
      have he₂'c : e₂' ∈ zinbielCenter Z := Submodule.smul_mem _ _ he₂_c
      have h01' : f₀ * f₁ = (2 : ℂ)⁻¹ • e₂' := by
        rw [← hc]; dsimp [e₂']; rw [← mul_smul]; congr 1; field_simp [hc0]
      have h10' : f₁ * f₀ = (-(2 : ℂ)⁻¹) • e₂' := by rw [hskew f₀ f₁, h01', neg_smul]
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨zinbielEquivOfSpanCenter (z3Four_prec_apply ℂ)
        hli' he₂'c (by simp [hsq0 f₀]) (by simpa using h01') (by simpa using h10')
        (by simp [hsq0 f₁]) (fun _ _ _ hk ↦ by simp [hk]) (fun _ ↦ by simp)⟩)))
    · push Not at hsq0
      obtain ⟨u, hu⟩ := hsq0
      let e₂' := u * u
      have he₂'ne : e₂' ≠ 0 := hu
      rcases Submodule.mem_span_singleton.mp (hspan u u) with ⟨κ, hκ⟩
      have hκ0 : κ ≠ 0 := fun h0 ↦ he₂'ne (by dsimp only [e₂']; rw [← hκ, h0, zero_smul])
      have he₂'c : e₂' ∈ zinbielCenter Z := by
        dsimp only [e₂']; rw [← hκ]; exact Submodule.smul_mem _ _ he₂_c
      have hspan' : ∀ x y : algRing Z, x * y ∈ Submodule.span ℂ {e₂'} := fun x y ↦ by
        rcases Submodule.mem_span_singleton.mp (hspan x y) with ⟨r, hr⟩
        have heq : e₂ = κ⁻¹ • e₂' := by
          dsimp only [e₂']; rw [← hκ, ← mul_smul, inv_mul_cancel₀ hκ0, one_smul]
        rw [← hr, heq, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₂'))
      obtain ⟨w, hli⟩ := exists_basis_with_last (linearIndependent_mul_self he₂'ne he₂'c)
      let b : Module.Basis (Fin 3) ℂ (algRing Z) :=
        basisOfLinearIndependentOfCardEqFinrank hli (by simp [finrank_algRing_eq_three])
      have hb : ∀ i, b i = ![u, w, e₂'] i := fun i ↦ by
        simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
      have hbil : ∀ x y : algRing Z, x * y = (b.repr (x * y) 2) • e₂' := fun x y ↦ by
        rcases Submodule.mem_span_singleton.mp (hspan' x y) with ⟨r, hr⟩
        have h2 : b.repr e₂' 2 = 1 := by
          have hb2 : b 2 = e₂' := by simpa using hb 2
          rw [← hb2, b.repr_self]; simp
        have hcoord : b.repr (x * y) 2 = r := by
          rw [← hr, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, h2, mul_one]
        rw [hcoord, hr]
      by_cases hcomm : ∀ x y : algRing Z, x * y = y * x
      · let α := b.repr (u * w) 2
        let v := w - α • u
        have hli_v : LinearIndependent ℂ ![u, v, e₂'] := by
          simpa [v] using linearIndependent_tri_transform hli α one_ne_zero one_ne_zero
        have huv : u * v = 0 := by
          rw [mul_sub, mul_smul_comm, hbil u w]; exact sub_self _
        have hvu : v * u = 0 := by rw [← hcomm u v, huv]
        let γ := b.repr (v * v) 2
        have hvv : v * v = γ • e₂' := hbil v v
        by_cases hγ : γ = 0
        · exact Or.inr (Or.inl ⟨zinbielEquivOfSpanCenter (z3Two_prec_apply ℂ) hli_v he₂'c
            (by simp [show u * u = e₂' from rfl]) (by simp [huv]) (by simp [hvu])
            (by simp [hvv, hγ]) (fun _ _ _ hk ↦ by simp [hk]) (fun _ ↦ by simp)⟩)
        · obtain ⟨d, hd⟩ := IsAlgClosed.isSquare γ
          have hd0 : d ≠ 0 := fun h0 ↦ hγ (by rw [hd, h0, mul_zero])
          let v' := d⁻¹ • v
          have hli_v' : LinearIndependent ℂ ![u, v', e₂'] := by
            simpa [v'] using linearIndependent_tri_transform hli_v 0 (inv_ne_zero hd0) one_ne_zero
          have huv' : u * v' = 0 := by rw [mul_smul_comm, huv, smul_zero]
          have hv'u : v' * u = 0 := by rw [smul_mul_assoc, hvu, smul_zero]
          have hv'v' : v' * v' = e₂' := by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul, hvv, hd, smul_smul,
              show (d⁻¹ * d⁻¹) * (d * d) = 1 by field_simp [hd0], one_smul]
          exact Or.inr (Or.inr (Or.inl ⟨zinbielEquivOfSpanCenter (z3Three_prec_apply ℂ) hli_v'
            he₂'c (by simp [show u * u = e₂' from rfl]) (by simp [huv']) (by simp [hv'u])
            (by simp [hv'v']) (fun _ _ _ hk ↦ by simp [hk]) (fun _ ↦ by simp)⟩))
      · have huw_ne_wu : u * w ≠ w * u := fun heq ↦ hcomm fun x y ↦ by
          have hbas : ∀ i j : Fin 3, b i * b j = b j * b i := fun i j ↦ by
            fin_cases i <;> fin_cases j <;> dsimp <;>
              simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                heq, center_mul_left he₂'c, center_mul_right he₂'c]
          rw [← b.sum_repr x, ← b.sum_repr y]
          simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hbas i j, smul_comm]
        let α := b.repr (w * u) 2
        let v := w - α • u
        have hli_v : LinearIndependent ℂ ![u, v, e₂'] := by
          simpa [v] using linearIndependent_tri_transform hli α one_ne_zero one_ne_zero
        have hvu : v * u = 0 := by rw [sub_mul, smul_mul_assoc, hbil w u]; exact sub_self _
        have huv_ne : u * v ≠ 0 := fun h0 ↦ huw_ne_wu <| by
          rw [mul_sub, mul_smul_comm, show u * u = e₂' from rfl, ← hbil w u] at h0
          exact sub_eq_zero.mp h0
        let β := b.repr (u * v) 2
        have huv : u * v = β • e₂' := hbil u v
        have hβ0 : β ≠ 0 := fun h0 ↦ huv_ne (by rw [huv, h0, zero_smul])
        let v' := β⁻¹ • v
        have hli_v' : LinearIndependent ℂ ![u, v', e₂'] := by
          simpa [v'] using linearIndependent_tri_transform hli_v 0 (inv_ne_zero hβ0) one_ne_zero
        have huv' : u * v' = e₂' := by
          rw [mul_smul_comm, huv, smul_smul, inv_mul_cancel₀ hβ0, one_smul]
        have hv'u : v' * u = 0 := by rw [smul_mul_assoc, hvu, smul_zero]
        let lam := b.repr (v' * v') 2
        have heq6 : ZinbielEquiv Z (z3Six ℂ lam) :=
          zinbielEquivOfSpanCenter (z3Six_prec_apply ℂ lam) hli_v' he₂'c
            (by simp [show u * u = e₂' from rfl]) (by simp [huv']) (by simp [hv'u])
            (by simpa using hbil v' v') (fun _ _ _ hk ↦ by simp [hk]) (fun _ ↦ by simp)
        by_cases hlam : lam = 0
        · rw [hlam] at heq6
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨heq6.trans (Classical.choice z3Six_equiv_z3Five_of_zero)⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lam, hlam, ⟨heq6⟩⟩))))

/-- Every 3-dimensional complex Zinbiel algebra is isomorphic to one of `z3One ℂ`, `z3Two ℂ`,
`z3Three ℂ`, `z3Four ℂ`, `z3Five ℂ`, `z3Six ℂ lam` (`lam ≠ 0`), or `z3Seven ℂ`. -/
theorem zinbielEquiv_threeDim_classification (Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)) :
    Nonempty (ZinbielEquiv Z (z3One ℂ)) ∨
    Nonempty (ZinbielEquiv Z (z3Two ℂ)) ∨
    Nonempty (ZinbielEquiv Z (z3Three ℂ)) ∨
    Nonempty (ZinbielEquiv Z (z3Four ℂ)) ∨
    Nonempty (ZinbielEquiv Z (z3Five ℂ)) ∨
    (∃ lam : ℂ, lam ≠ 0 ∧ Nonempty (ZinbielEquiv Z (z3Six ℂ lam))) ∨
    Nonempty (ZinbielEquiv Z (z3Seven ℂ)) := by
  by_cases hcube : ∃ u : algRing Z,
      let s := symmEquiv Z u; s * (s * s) ≠ 0
  · obtain ⟨u, hu⟩ := hcube
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (equiv_z3Seven_of_cube_ne_zero Z hu))))))
  · push Not at hcube
    have hcube' : ∀ s : symmetrizedAlgebra Z, s * (s * s) = 0 := fun s ↦ by
      simpa using hcube ((symmEquiv Z).symm s)
    obtain ⟨e₂, he₂_c, hspan⟩ := mul_mem_center_and_span_of_cube_zero Z hcube'
    rcases equiv_of_center_span Z he₂_c hspan with h1 | h2 | h3 | h4 | h5 | h6
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))

end Exhaustiveness

section PairwiseNonIsomorphism

private theorem isEmpty_of_zero_mul {Z₁ Z₂ : ZinbielAlgebra ℂ (Fin 3 → ℂ)}
    (hz : ∀ x y : algRing Z₁, x * y = 0)
    (hnz : NonAssocAlgebra.IsNonZeroMul (algRing Z₂)) :
    IsEmpty (ZinbielEquiv Z₁ Z₂) :=
  ⟨fun e ↦ by
    obtain ⟨x, y, hxy⟩ := (NonAssocAlgebra.isNonZeroMul_congr e).mpr hnz
    exact hxy (hz x y)⟩

private theorem isNonZeroMul_of_fin3_ne_zero {Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)}
    {γ : Fin 3 → Fin 3 → Fin 3 → ℂ} (hprec : ∀ x y, Z.prec x y = structBil γ x y)
    (i j k : Fin 3) (h : γ i j k ≠ 0) :
    NonAssocAlgebra.IsNonZeroMul (algRing Z) := by
  refine ⟨structBasis Z i, structBasis Z j, fun heq ↦ h ?_⟩
  have hk := congrArg (fun x : algRing Z ↦ x.val k) heq
  rwa [LinearMap.BilinAlg.mul_val, hprec, structBasis_val, structBasis_val, structBil_basis,
    LinearMap.BilinAlg.zero_val, Pi.zero_apply] at hk

private theorem zinbielPower_three_eq_bot_of_fin3_out2 {Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)}
    {γ : Fin 3 → Fin 3 → Fin 3 → ℂ} (hprec : ∀ x y, Z.prec x y = structBil γ x y)
    (h01 : ∀ i j k, k ≠ 2 → γ i j k = 0) (h2 : ∀ k p, γ 2 k p = 0 ∧ γ k 2 p = 0) :
    zinbielPower Z 3 = ⊥ := by
  have hmem2 : ∀ w ∈ zinbielPower Z 2, ∀ j : Fin 3, j ≠ 2 → w.val j = 0 := by
    rw [zinbielPower_succ_of_pos Z (by omega : 1 ≤ 1), zinbielPower_one]
    intro w hw
    refine Submodule.span_induction (p := fun u _ ↦ ∀ j : Fin 3, j ≠ 2 → u.val j = 0) ?_
      (fun _ _ ↦ rfl) (fun a b _ _ ha hb j hj ↦ by simp [ha j hj, hb j hj])
      (fun r a _ ha j hj ↦ by simp [ha j hj]) hw
    rintro _ ⟨x, _, y, _, rfl⟩ j hj
    rw [LinearMap.BilinAlg.mul_val, hprec, structBil_apply]
    exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
      rw [h01 a b j hj, mul_zero]
  rw [eq_bot_iff, zinbielPower_succ_of_pos Z (by omega : 1 ≤ 2)]
  intro w hw
  rw [Submodule.mem_bot]
  refine Submodule.span_induction (p := fun u _ ↦ u = 0) ?_ rfl
    (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun r a _ ha ↦ by simp [ha]) hw
  rintro _ ⟨x, _, y, hy, rfl⟩
  ext p
  rw [LinearMap.BilinAlg.mul_val, hprec, structBil_apply,
    LinearMap.BilinAlg.zero_val, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j = 2
  · subst hj; rw [(h2 i p).2, mul_zero]
  · rw [hmem2 y hy j hj, mul_zero, zero_mul]

private theorem isEmpty_of_power_three {Z₁ Z₂ : ZinbielAlgebra ℂ (Fin 3 → ℂ)}
    (h1 : zinbielPower Z₁ 3 = ⊥) (h2 : zinbielPower Z₂ 3 ≠ ⊥) :
    IsEmpty (ZinbielEquiv Z₁ Z₂) :=
  ⟨fun e ↦ by
    have hmap := NonAssocAlgebra.lowerPower_map e 3
    rw [← zinbielPower_eq_lowerPower Z₁ (by omega), ← zinbielPower_eq_lowerPower Z₂ (by omega),
      h1, Submodule.map_bot] at hmap
    exact h2 hmap.symm⟩

private theorem zinbielPower_z3Seven_three_ne_bot : zinbielPower (z3Seven ℂ) 3 ≠ ⊥ := fun hbot ↦ by
  have hmem : structBasis (z3Seven ℂ) 0 *
      (structBasis (z3Seven ℂ) 0 * structBasis (z3Seven ℂ) 0) ∈ zinbielPower (z3Seven ℂ) 3 := by
    rw [zinbielPower_succ_of_pos (z3Seven ℂ) (by omega : 1 ≤ 2),
      zinbielPower_succ_of_pos (z3Seven ℂ) (by omega : 1 ≤ 1), zinbielPower_one]
    exact NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top
      (NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top)
  have h2 := congrArg (fun x : algRing (z3Seven ℂ) ↦ x.val 2)
    ((Submodule.mem_bot ℂ).mp (hbot ▸ hmem))
  simp [Fin.sum_univ_three] at h2

private theorem isEmpty_of_comm {Z₁ Z₂ : ZinbielAlgebra ℂ (Fin 3 → ℂ)}
    (h1 : ∀ x y : algRing Z₁, x * y = y * x) (a b : algRing Z₂) (h2 : a * b ≠ b * a) :
    IsEmpty (ZinbielEquiv Z₁ Z₂) :=
  ⟨fun e ↦ h2 <| by simpa [map_mul] using congrArg e (h1 (e.symm a) (e.symm b))⟩

private theorem isEmpty_of_skew {Z₁ Z₂ : ZinbielAlgebra ℂ (Fin 3 → ℂ)}
    (h1 : ∀ x : algRing Z₁, x * x = 0) (a : algRing Z₂) (h2 : a * a ≠ 0) :
    IsEmpty (ZinbielEquiv Z₁ Z₂) :=
  ⟨fun e ↦ h2 <| by simpa [map_mul] using congrArg e (h1 (e.symm a))⟩

private theorem isEmpty_z3Two_z3Three : IsEmpty (ZinbielEquiv (z3Two ℂ) (z3Three ℂ)) :=
  ⟨fun e ↦ by
    let u₁ := structBasis (z3Two ℂ) 1
    let u₂ := structBasis (z3Two ℂ) 2
    have hmem : ∀ u ∈ zinbielCenter (z3Two ℂ), e u ∈ zinbielCenter (z3Three ℂ) := fun u hu ↦ by
      rw [NonAssocAlgebra.mem_annihilator_iff] at hu ⊢
      intro y
      rw [← e.apply_symm_apply y, ← map_mul, (hu (e.symm y)).1, map_zero,
        ← map_mul, (hu (e.symm y)).2, map_zero]
      exact ⟨rfl, rfl⟩
    have hu₁ : u₁ ∈ zinbielCenter (z3Two ℂ) := (NonAssocAlgebra.mem_annihilator_iff).mpr fun y ↦
      ⟨by ext k; fin_cases k <;> simp [u₁, Fin.sum_univ_three],
       by ext k; fin_cases k <;> simp [u₁, Fin.sum_univ_three]⟩
    have hu₂ : u₂ ∈ zinbielCenter (z3Two ℂ) := (NonAssocAlgebra.mem_annihilator_iff).mpr fun y ↦
      ⟨by ext k; fin_cases k <;> simp [u₂, Fin.sum_univ_three],
       by ext k; fin_cases k <;> simp [u₂, Fin.sum_univ_three]⟩
    have h3c : ∀ w ∈ zinbielCenter (z3Three ℂ), w.val 0 = 0 ∧ w.val 1 = 0 := fun w hw ↦ by
      rw [NonAssocAlgebra.mem_annihilator_iff] at hw
      exact ⟨by simpa [Fin.sum_univ_three] using
          congrArg (fun x : algRing (z3Three ℂ) ↦ x.val 2) (hw (structBasis (z3Three ℂ) 0)).1,
        by simpa [Fin.sum_univ_three] using
          congrArg (fun x : algRing (z3Three ℂ) ↦ x.val 2) (hw (structBasis (z3Three ℂ) 1)).1⟩
    obtain ⟨h10, h11⟩ := h3c _ (hmem u₁ hu₁)
    obtain ⟨h20, h21⟩ := h3c _ (hmem u₂ hu₂)
    have hzero : (e u₂).val 2 • u₁ + (-(e u₁).val 2) • u₂ = 0 := e.injective <| by
      simp only [map_add, map_zero]; ext k; fin_cases k
      · simp [h10, h20]
      · simp [h11, h21]
      · simp; ring
    have h1 : (e u₂).val 2 = 0 := by
      simpa [u₁, u₂] using congrArg (fun x : algRing (z3Two ℂ) ↦ x.val 1) hzero
    have h_e2 : e u₂ = 0 := by ext k; fin_cases k; exacts [h20, h21, h1]
    have hu2_0 := congrArg (fun x : algRing (z3Two ℂ) ↦ x.val 2)
      (e.injective (by simpa using h_e2))
    simp [u₂] at hu2_0⟩

end PairwiseNonIsomorphism

section TheoremT2

/-- Full classification of 3-dimensional complex Zinbiel algebras (`main.tex` Theorem
`\label{t2}`): every 3-dimensional complex Zinbiel algebra is isomorphic to one of `z3One ℂ`,
`z3Two ℂ`, `z3Three ℂ`, `z3Four ℂ`, `z3Five ℂ`, `z3Six ℂ lam` (`lam ≠ 0`), or `z3Seven ℂ`, and all
listed classes are pairwise non-isomorphic. -/
theorem thm_t2_classification :
    (∀ Z : ZinbielAlgebra ℂ (Fin 3 → ℂ),
      Nonempty (ZinbielEquiv Z (z3One ℂ)) ∨
      Nonempty (ZinbielEquiv Z (z3Two ℂ)) ∨
      Nonempty (ZinbielEquiv Z (z3Three ℂ)) ∨
      Nonempty (ZinbielEquiv Z (z3Four ℂ)) ∨
      Nonempty (ZinbielEquiv Z (z3Five ℂ)) ∨
      (∃ lam : ℂ, lam ≠ 0 ∧ Nonempty (ZinbielEquiv Z (z3Six ℂ lam))) ∨
      Nonempty (ZinbielEquiv Z (z3Seven ℂ))) ∧
    IsEmpty (ZinbielEquiv (z3One ℂ) (z3Two ℂ)) ∧
    IsEmpty (ZinbielEquiv (z3One ℂ) (z3Three ℂ)) ∧
    IsEmpty (ZinbielEquiv (z3One ℂ) (z3Four ℂ)) ∧
    IsEmpty (ZinbielEquiv (z3One ℂ) (z3Five ℂ)) ∧
    (∀ lam : ℂ, lam ≠ 0 → IsEmpty (ZinbielEquiv (z3One ℂ) (z3Six ℂ lam))) ∧
    IsEmpty (ZinbielEquiv (z3One ℂ) (z3Seven ℂ)) ∧
    IsEmpty (ZinbielEquiv (z3Two ℂ) (z3Three ℂ)) ∧
    IsEmpty (ZinbielEquiv (z3Two ℂ) (z3Four ℂ)) ∧
    IsEmpty (ZinbielEquiv (z3Two ℂ) (z3Five ℂ)) ∧
    (∀ lam : ℂ, lam ≠ 0 → IsEmpty (ZinbielEquiv (z3Two ℂ) (z3Six ℂ lam))) ∧
    IsEmpty (ZinbielEquiv (z3Two ℂ) (z3Seven ℂ)) ∧
    IsEmpty (ZinbielEquiv (z3Three ℂ) (z3Four ℂ)) ∧
    IsEmpty (ZinbielEquiv (z3Three ℂ) (z3Five ℂ)) ∧
    (∀ lam : ℂ, lam ≠ 0 → IsEmpty (ZinbielEquiv (z3Three ℂ) (z3Six ℂ lam))) ∧
    IsEmpty (ZinbielEquiv (z3Three ℂ) (z3Seven ℂ)) ∧
    IsEmpty (ZinbielEquiv (z3Four ℂ) (z3Five ℂ)) ∧
    (∀ lam : ℂ, lam ≠ 0 → IsEmpty (ZinbielEquiv (z3Four ℂ) (z3Six ℂ lam))) ∧
    IsEmpty (ZinbielEquiv (z3Four ℂ) (z3Seven ℂ)) ∧
    (∀ lam : ℂ, lam ≠ 0 → IsEmpty (ZinbielEquiv (z3Five ℂ) (z3Six ℂ lam))) ∧
    IsEmpty (ZinbielEquiv (z3Five ℂ) (z3Seven ℂ)) ∧
    (∀ lam : ℂ, lam ≠ 0 → IsEmpty (ZinbielEquiv (z3Six ℂ lam) (z3Seven ℂ))) ∧
    (∀ lam₁ lam₂ : ℂ, lam₁ ≠ lam₂ → IsEmpty (ZinbielEquiv (z3Six ℂ lam₁) (z3Six ℂ lam₂))) := by
  have hz1 : ∀ x y : algRing (z3One ℂ), x * y = 0 := fun x y ↦ by ext k; simp
  have hc2 : ∀ x y : algRing (z3Two ℂ), x * y = y * x := fun x y ↦ by
    ext k; fin_cases k <;> simp [Fin.sum_univ_three]; ring
  have hc3 : ∀ x y : algRing (z3Three ℂ), x * y = y * x := fun x y ↦ by
    ext k; fin_cases k <;> simp [Fin.sum_univ_three]; ring
  have hs4 : ∀ x : algRing (z3Four ℂ), x * x = 0 := fun x ↦ by
    ext k; fin_cases k <;> simp [Fin.sum_univ_three]; ring
  have hn4 : structBasis (z3Four ℂ) 0 * structBasis (z3Four ℂ) 1 ≠
      structBasis (z3Four ℂ) 1 * structBasis (z3Four ℂ) 0 := fun h ↦ by
    have h2 := congrArg (fun x : algRing (z3Four ℂ) ↦ x.val 2) h
    simp [Fin.sum_univ_three] at h2; norm_num at h2
  have hn5 : structBasis (z3Five ℂ) 0 * structBasis (z3Five ℂ) 1 ≠
      structBasis (z3Five ℂ) 1 * structBasis (z3Five ℂ) 0 := fun h ↦ by
    have h2 := congrArg (fun x : algRing (z3Five ℂ) ↦ x.val 2) h
    simp [Fin.sum_univ_three] at h2
  have hn6 : ∀ lam : ℂ, structBasis (z3Six ℂ lam) 0 * structBasis (z3Six ℂ lam) 1 ≠
      structBasis (z3Six ℂ lam) 1 * structBasis (z3Six ℂ lam) 0 := fun lam h ↦ by
    have h2 := congrArg (fun x : algRing (z3Six ℂ lam) ↦ x.val 2) h
    simp [Fin.sum_univ_three] at h2
  have hsq5 : (structBasis (z3Five ℂ) 0 + structBasis (z3Five ℂ) 1) *
      (structBasis (z3Five ℂ) 0 + structBasis (z3Five ℂ) 1) ≠ 0 := fun h ↦ by
    have h2 := congrArg (fun x : algRing (z3Five ℂ) ↦ x.val 2) h
    simp [Fin.sum_univ_three] at h2
  have hsq6 : ∀ lam : ℂ, structBasis (z3Six ℂ lam) 0 * structBasis (z3Six ℂ lam) 0 ≠ 0 :=
    fun lam h ↦ by
      have h2 := congrArg (fun x : algRing (z3Six ℂ lam) ↦ x.val 2) h
      simp [Fin.sum_univ_three] at h2
  have hp2 : zinbielPower (z3Two ℂ) 3 = ⊥ := zinbielPower_three_eq_bot_of_fin3_out2
    (z3Two_prec_apply ℂ) (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp)
  have hp3 : zinbielPower (z3Three ℂ) 3 = ⊥ := zinbielPower_three_eq_bot_of_fin3_out2
    (z3Three_prec_apply ℂ) (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp)
  have hp4 : zinbielPower (z3Four ℂ) 3 = ⊥ := zinbielPower_three_eq_bot_of_fin3_out2
    (z3Four_prec_apply ℂ) (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp)
  have hp5 : zinbielPower (z3Five ℂ) 3 = ⊥ := zinbielPower_three_eq_bot_of_fin3_out2
    (z3Five_prec_apply ℂ) (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp)
  have hp6 : ∀ lam : ℂ, zinbielPower (z3Six ℂ lam) 3 = ⊥ := fun lam ↦
    zinbielPower_three_eq_bot_of_fin3_out2 (z3Six_prec_apply ℂ lam)
      (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp)
  have hp7 := zinbielPower_z3Seven_three_ne_bot
  refine ⟨zinbielEquiv_threeDim_classification,
    isEmpty_of_zero_mul hz1 (isNonZeroMul_of_fin3_ne_zero (z3Two_prec_apply ℂ) 0 0 2 (by simp)),
    isEmpty_of_zero_mul hz1 (isNonZeroMul_of_fin3_ne_zero (z3Three_prec_apply ℂ)
      0 0 2 (by simp)),
    isEmpty_of_zero_mul hz1 (isNonZeroMul_of_fin3_ne_zero (z3Four_prec_apply ℂ) 0 1 2 (by simp)),
    isEmpty_of_zero_mul hz1 (isNonZeroMul_of_fin3_ne_zero (z3Five_prec_apply ℂ) 1 0 2 (by simp)),
    fun lam _ ↦ isEmpty_of_zero_mul hz1 (isNonZeroMul_of_fin3_ne_zero
      (z3Six_prec_apply ℂ lam) 0 0 2 (by simp)),
    isEmpty_of_zero_mul hz1 (isNonZeroMul_of_fin3_ne_zero (z3Seven_prec_apply ℂ) 0 0 1 (by simp)),
    isEmpty_z3Two_z3Three,
    isEmpty_of_comm hc2 _ _ hn4,
    isEmpty_of_comm hc2 _ _ hn5,
    fun lam _ ↦ isEmpty_of_comm hc2 _ _ (hn6 lam),
    isEmpty_of_power_three hp2 hp7,
    isEmpty_of_comm hc3 _ _ hn4,
    isEmpty_of_comm hc3 _ _ hn5,
    fun lam _ ↦ isEmpty_of_comm hc3 _ _ (hn6 lam),
    isEmpty_of_power_three hp3 hp7,
    isEmpty_of_skew hs4 _ hsq5,
    fun lam _ ↦ isEmpty_of_skew hs4 _ (hsq6 lam),
    isEmpty_of_power_three hp4 hp7,
    fun lam hlam ↦ ⟨fun e ↦ hlam.symm
      ((z3Six_equiv_iff 0 lam).mp ⟨(Classical.choice z3Six_equiv_z3Five_of_zero).trans e⟩)⟩,
    isEmpty_of_power_three hp5 hp7,
    fun lam _ ↦ isEmpty_of_power_three (hp6 lam) hp7,
    fun lam₁ lam₂ hne ↦ ⟨fun e ↦ hne ((z3Six_equiv_iff lam₁ lam₂).mp ⟨e⟩)⟩⟩

end TheoremT2

end Papers.arxiv_2411_09532
