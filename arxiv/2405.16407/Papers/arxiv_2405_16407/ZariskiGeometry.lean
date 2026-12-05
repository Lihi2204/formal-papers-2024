module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Liang, Jingyu Lu, Manolis C. Tsakiris,
   Lihong Zhi, "Unlabeled Sensing Using Rank-One Moment Matrix Completion", arXiv:2405.16407,
   https://arxiv.org/abs/2405.16407. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16407.DeterminantalGeometry
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Zariski Irreducibility and Open-Locus Density on Determinantal Varieties

This file formalizes the Zariski-closure, irreducibility, and open-density statements of
Section 2.1 (`\label{2.1}`) of Hao Liang, Jingyu Lu, Manolis C. Tsakiris, and Lihong Zhi,
*Unlabeled Sensing Using Rank-One Moment Matrix Completion* (`arXiv:2405.16407v1`), under standard
Lean axioms:

1. **Irreducibility and dominance on `D_{n+1}(A | y)` (`\label{2.1}`, `\label{lem:1}`)**:
   `zariskiClosure_range_alphaMap_eq_detVariety`, `vanishingIdeal_detVariety_isPrime`, and
   `detVariety_irreducible` prove that `α` has Zariski closure equal to `D_{n+1}(A | y)` and that
   `D_{n+1}(A | y)` is Zariski-irreducible over any infinite field `K`.
2. **Zariski density of `S₀`, `S₁`, `W₁`, `σ(W₁)`, `S`, `W`, and `β(W₁)`
   (`\label{lem:1}`, `\label{lem:2}`, `\label{rmk3}`)**:
   `zariskiClosure_sampleS0_eq_univ`, `zariskiClosure_sampleS1_eq_detVariety`,
   `zariskiClosure_openLocusW1_eq_detVariety`,
   `zariskiClosure_permFiber_openLocusW1_eq_permDetVariety`,
   `zariskiClosure_sampleS_eq_unionDetVariety`, `zariskiClosure_openLocusW_eq_unionDetVariety`,
   `zariskiClosure_betaMap_detVariety_eq_range_gMap`, and
   `zariskiClosure_betaMap_openLocusW1_eq_range_gMap`.

## Source correspondence

* Section 2.1 (`\label{2.1}`, `\label{lem:1}`, `\label{lem:2}`, `\label{rmk3}`) of
  `arxiv.tex` (`arXiv:2405.16407v1`).
-/

namespace Papers.arxiv_2405_16407

open MvPolynomial
open scoped Matrix

public section ZariskiGeometry

/-- Flattening equivalence `(Matrix (Fin m) (Fin n) K × (Fin n → K)) ≃ (Var m n → K)` identifying
domain pairs `(A, ξ)` with coordinate tuples on `K^{m×n} × K^n`. -/
def varArrowEquiv (m n : ℕ) (K : Type*) :
    (Matrix (Fin m) (Fin n) K × (Fin n → K)) ≃ (Var m n → K) where
  toFun p := Sum.elim (fun ij : Fin m × Fin n ↦ p.1 ij.1 ij.2) p.2
  invFun v := (Matrix.of fun i j ↦ v (.inl (i, j)), fun j ↦ v (.inr j))
  left_inv p := by ext <;> simp
  right_inv v := by
    ext x
    rcases x with ⟨i, j⟩ | j <;> rfl

@[simp] lemma varArrowEquiv_apply_inl {m n : ℕ} {K : Type*}
    (p : Matrix (Fin m) (Fin n) K × (Fin n → K)) (ij : Fin m × Fin n) :
    varArrowEquiv m n K p (.inl ij) = p.1 ij.1 ij.2 := by
  rfl

@[simp] lemma varArrowEquiv_apply_inr {m n : ℕ} {K : Type*}
    (p : Matrix (Fin m) (Fin n) K × (Fin n → K)) (j : Fin n) :
    varArrowEquiv m n K p (.inr j) = p.2 j := by
  rfl

/-- Flattening equivalence
`(Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K)) ≃ ((Fin m × Fin n) ⊕ Fin (n + 1) → K)`
identifying target pairs `(A, z)` of `f` with coordinate tuples on `K^{m×n} × K^{n+1}`. -/
def succArrowEquiv (m n : ℕ) (K : Type*) :
    (Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K)) ≃ ((Fin m × Fin n) ⊕ Fin (n + 1) → K) where
  toFun q := Sum.elim (fun ij : Fin m × Fin n ↦ q.1 ij.1 ij.2) q.2
  invFun v := (Matrix.of fun i j ↦ v (.inl (i, j)), fun k ↦ v (.inr k))
  left_inv q := by ext <;> simp
  right_inv v := by
    ext x
    rcases x with ⟨i, j⟩ | k <;> rfl

@[simp] lemma succArrowEquiv_apply_inl {m n : ℕ} {K : Type*}
    (q : Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K)) (ij : Fin m × Fin n) :
    succArrowEquiv m n K q (.inl ij) = q.1 ij.1 ij.2 := by
  rfl

@[simp] lemma succArrowEquiv_apply_inr {m n : ℕ} {K : Type*}
    (q : Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K)) (k : Fin (n + 1)) :
    succArrowEquiv m n K q (.inr k) = q.2 k := by
  rfl

private noncomputable def alphaPoly (m n : ℕ) (K : Type*) [CommRing K] :
    (Fin m × Fin n) ⊕ Fin m → PolyRing m n K :=
  Sum.elim (fun ij ↦ X (.inl ij)) (axEntry m n K)

private lemma aeval_alphaPoly_eq {m n : ℕ} {K : Type*} [CommRing K]
    (p : Matrix (Fin m) (Fin n) K × (Fin n → K)) :
    (fun s ↦ aeval (varArrowEquiv m n K p) (alphaPoly m n K s)) =
      prodArrowEquiv m n K (alphaMap p) := by
  ext s
  rcases s with ⟨i, j⟩ | i
  · simp [alphaPoly]
  · simp [alphaPoly, axEntry_def, Matrix.mulVec, dotProduct]

private noncomputable def betaPoly (m n : ℕ) (K : Type*) [CommRing K] :
    (Fin m × Fin n) ⊕ Fin m → MvPolynomial ((Fin m × Fin n) ⊕ Fin m) K :=
  Sum.elim (fun ij ↦ X (.inl ij)) (fun k ↦ ∑ i : Fin m, X (.inr i) ^ (k.1 + 1))

private lemma aeval_betaPoly_eq {m n : ℕ} {K : Type*} [CommRing K]
    (p : Matrix (Fin m) (Fin n) K × (Fin m → K)) :
    (fun s ↦ aeval (prodArrowEquiv m n K p) (betaPoly m n K s)) =
      prodArrowEquiv m n K (betaMap p) := by
  ext s
  rcases s with ⟨i, j⟩ | k <;> simp [betaPoly]

private lemma isClosed_zariskiClosure {σ : Type*} {K : Type*} [Field K] (S : Set (σ → K)) :
    (zariskiClosure K).IsClosed (zariskiClosure K S) := by
  rw [zariskiClosure_apply]
  exact zariskiClosure_isClosed_zeroLocus (vanishingIdeal K S)

private lemma isClosed_union_zariskiClosure {σ : Type*} {K : Type*} [Field K]
    {S₁ S₂ : Set (σ → K)} (h₁ : (zariskiClosure K).IsClosed S₁)
    (h₂ : (zariskiClosure K).IsClosed S₂) :
    (zariskiClosure K).IsClosed (S₁ ∪ S₂) := by
  rw [zariskiClosure_isClosed_iff] at h₁ h₂ ⊢
  obtain ⟨I, rfl⟩ := h₁
  obtain ⟨J, rfl⟩ := h₂
  refine ⟨I * J, Set.ext fun x ↦ ?_⟩
  simp only [mem_zeroLocus_iff, Set.mem_union]
  constructor
  · intro hx
    by_cases hI : ∀ p ∈ I, aeval x p = 0
    · exact Or.inl hI
    · right
      push Not at hI
      obtain ⟨p, hpI, hp0⟩ := hI
      intro q hqJ
      have hmul := hx (p * q) (Ideal.mul_mem_mul hpI hqJ)
      rw [map_mul] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hp0
  · rintro (hI | hJ) r hr
    · exact hI r (Ideal.mul_le_left hr)
    · exact hJ r (Ideal.mul_le_right hr)

/-- Over any infinite field `K`, the Zariski closure of the image of `α(A, ξ) = (A, A *ᵥ ξ)` is
the determinantal variety `D_{n+1}(A | y)` (`\label{lem:1}`). -/
theorem zariskiClosure_range_alphaMap_eq_detVariety {m n : ℕ} (K : Type*) [Field K] [Infinite K] :
    zariskiClosure K (prodArrowEquiv m n K '' Set.range alphaMap) =
      prodArrowEquiv m n K '' detVariety m n K := by
  apply le_antisymm
  · rw [(zariskiClosure_isClosed_detVariety K).closure_le_iff]
    rintro _ ⟨_, ⟨⟨A, ξ⟩, rfl⟩, rfl⟩
    exact ⟨alphaMap (A, ξ), alphaMap_mem_detVariety A ξ, rfl⟩
  · rintro _ ⟨⟨A, y⟩, hdet, rfl⟩
    by_cases hcol : ∃ ξ : Fin n → K, A *ᵥ ξ = y
    · obtain ⟨ξ, rfl⟩ := hcol
      exact (zariskiClosure K).le_closure _ ⟨alphaMap (A, ξ), ⟨(A, ξ), rfl⟩, rfl⟩
    · have hrank_ne : Matrix.rank A ≠ n := by
        intro hr
        obtain ⟨⟨A', ξ⟩, _, hα⟩ := alphaMap_bijOn_S0_S1.surjOn ⟨hdet, hr⟩
        obtain ⟨rfl, hmul⟩ := Prod.mk.inj hα
        exact hcol ⟨ξ, hmul⟩
      have hnot_inj : ¬ Function.Injective A.mulVecLin := by
        intro hinj
        apply hrank_ne
        rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
      have hex_ker : ∃ v : Fin n → K, v ≠ 0 ∧ A *ᵥ v = 0 := by
        rw [Function.Injective] at hnot_inj
        push Not at hnot_inj
        obtain ⟨a, b, hab_eq, hab_ne⟩ := hnot_inj
        refine ⟨a - b, sub_ne_zero.mpr hab_ne, ?_⟩
        change A.mulVecLin (a - b) = 0
        rw [map_sub, hab_eq, sub_self]
      obtain ⟨v, hv_ne, hAv⟩ := hex_ker
      have hex_j : ∃ j₀ : Fin n, v j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv_ne (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex_j
      let w : Fin n → K := (v j₀)⁻¹ • v
      have hw_j₀ : w j₀ = 1 := by simp [w, inv_mul_cancel₀ hj₀]
      have hAw : A *ᵥ w = 0 := by simp [w, Matrix.mulVec_smul, hAv]
      let E : Matrix (Fin m) (Fin n) K := Matrix.of fun i j ↦ if j = j₀ then y i else 0
      have hEw : E *ᵥ w = y := by
        ext i
        simp [E, Matrix.mulVec, dotProduct, hw_j₀]
      rw [zariskiClosure_apply]
      refine mem_zeroLocus_vanishingIdeal_of_forall_add_smul_mem
        (v := prodArrowEquiv m n K (E, 0)) fun t ht ↦ ?_
      refine ⟨alphaMap (A + t • E, t⁻¹ • w), ⟨(A + t • E, t⁻¹ • w), rfl⟩, ?_⟩
      have hmul_t : (A + t • E) *ᵥ (t⁻¹ • w) = y := by
        rw [Matrix.add_mulVec, Matrix.mulVec_smul, hAw, smul_zero, zero_add,
          Matrix.smul_mulVec, Matrix.mulVec_smul, hEw, smul_smul, mul_inv_cancel₀ ht, one_smul]
      ext s
      rcases s with ⟨i, j⟩ | i <;> simp [hmul_t]

/-- Over an infinite field `K`, the vanishing ideal of `detVariety m n K` is prime. -/
theorem vanishingIdeal_detVariety_isPrime {m n : ℕ} (K : Type*) [Field K] [Infinite K] :
    (vanishingIdeal K (prodArrowEquiv m n K '' detVariety m n K)).IsPrime := by
  rw [← zariskiClosure_range_alphaMap_eq_detVariety K, vanishingIdeal_zariskiClosure]
  have hker : vanishingIdeal K (prodArrowEquiv m n K '' Set.range alphaMap) =
      RingHom.ker (aeval (alphaPoly m n K)).toRingHom := by
    ext P
    simp only [mem_vanishingIdeal_iff, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom]
    constructor
    · intro hP
      refine MvPolynomial.funext fun pt ↦ ?_
      rw [← aeval_eq_eval]
      let p := (varArrowEquiv m n K).symm pt
      have hpt : pt = varArrowEquiv m n K p := ((varArrowEquiv m n K).apply_symm_apply pt).symm
      change aeval pt (bind₁ (alphaPoly m n K) P) = 0
      rw [hpt, aeval_bind₁, aeval_alphaPoly_eq]
      exact hP _ ⟨alphaMap p, ⟨p, rfl⟩, rfl⟩
    · rintro hP _ ⟨_, ⟨p, rfl⟩, rfl⟩
      rw [← aeval_alphaPoly_eq p]
      have hcomp : aeval (fun s ↦ aeval (varArrowEquiv m n K p) (alphaPoly m n K s)) P =
          aeval (varArrowEquiv m n K p) (aeval (alphaPoly m n K) P) :=
        (aeval_bind₁ (varArrowEquiv m n K p) (alphaPoly m n K) P).symm
      rw [hcomp, hP, map_zero]
  rw [hker]
  exact RingHom.ker_isPrime _

/-- Irreducibility of the determinantal variety `D_{n+1}(A | y)` (`arxiv.tex:498`): over an
infinite field `K`, `detVariety m n K` is nonempty and is not contained in the union of any two
Zariski-closed sets unless it is contained in one of them. -/
theorem detVariety_irreducible {m n : ℕ} (K : Type*) [Field K] [Infinite K] :
    (prodArrowEquiv m n K '' detVariety m n K).Nonempty ∧
      ∀ C₁ C₂ : Set ((Fin m × Fin n) ⊕ Fin m → K),
        (zariskiClosure K).IsClosed C₁ → (zariskiClosure K).IsClosed C₂ →
        prodArrowEquiv m n K '' detVariety m n K ⊆ C₁ ∪ C₂ →
        prodArrowEquiv m n K '' detVariety m n K ⊆ C₁ ∨
          prodArrowEquiv m n K '' detVariety m n K ⊆ C₂ := by
  let D := prodArrowEquiv m n K '' detVariety m n K
  have hprime := vanishingIdeal_detVariety_isPrime (m := m) (n := n) K
  refine ⟨⟨prodArrowEquiv m n K (alphaMap (0, 0)), alphaMap (0, 0),
    alphaMap_mem_detVariety 0 0, rfl⟩, fun C₁ C₂ hC₁ hC₂ hsub ↦ ?_⟩
  rw [zariskiClosure_isClosed_iff] at hC₁ hC₂
  obtain ⟨I₁, rfl⟩ := hC₁
  obtain ⟨I₂, rfl⟩ := hC₂
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hnot₁, hnot₂⟩
  rw [Set.not_subset] at hnot₁ hnot₂
  obtain ⟨x₁, hx₁D, hx₁⟩ := hnot₁
  obtain ⟨x₂, hx₂D, hx₂⟩ := hnot₂
  rw [mem_zeroLocus_iff] at hx₁ hx₂
  push Not at hx₁ hx₂
  obtain ⟨p₁, hp₁I, hp₁0⟩ := hx₁
  obtain ⟨p₂, hp₂I, hp₂0⟩ := hx₂
  have hp₁_not : p₁ ∉ vanishingIdeal K D := fun h ↦ hp₁0 (mem_vanishingIdeal_iff.mp h x₁ hx₁D)
  have hp₂_not : p₂ ∉ vanishingIdeal K D := fun h ↦ hp₂0 (mem_vanishingIdeal_iff.mp h x₂ hx₂D)
  have hprod_mem : p₁ * p₂ ∈ vanishingIdeal K D := by
    rw [mem_vanishingIdeal_iff]
    intro x hxD
    rcases hsub hxD with hxC₁ | hxC₂
    · rw [map_mul, mem_zeroLocus_iff.mp hxC₁ p₁ hp₁I, zero_mul]
    · rw [map_mul, mem_zeroLocus_iff.mp hxC₂ p₂ hp₂I, mul_zero]
  exact (hprime.mem_or_mem hprod_mem).elim hp₁_not hp₂_not

/-- For `n ≤ m` over an infinite field `K`, the full-rank solution locus `S₀ = {rank(A) = n}` is
Zariski-dense in `K^{m×n} × K^n` (`arxiv.tex:404, 510`). -/
theorem zariskiClosure_sampleS0_eq_univ {m n : ℕ} (hnm : n ≤ m) (K : Type*)
    [Field K] [Infinite K] :
    zariskiClosure K (varArrowEquiv m n K '' sampleS0 m n K) = Set.univ := by
  let M_poly : Matrix (Fin n) (Fin n) (PolyRing m n K) :=
    Matrix.of fun i j ↦ X (.inl (Fin.castLE hnm i, j))
  have hdet_ne : M_poly.det ≠ 0 := by
    intro h0
    let pt₀ : Var m n → K := Sum.elim (fun ij ↦ if ij.1.1 = ij.2.1 then 1 else 0) (fun _ ↦ 0)
    have hev := congrArg (eval pt₀) h0
    rw [map_zero, RingHom.map_det] at hev
    have hmat : (eval pt₀).mapMatrix M_poly = (1 : Matrix (Fin n) (Fin n) K) := by
      ext i j
      simp [M_poly, pt₀, Matrix.one_apply, Fin.ext_iff]
    rw [hmat, Matrix.det_one] at hev
    exact one_ne_zero hev
  ext pt
  simp only [Set.mem_univ, iff_true, mem_zariskiClosure_iff]
  intro P hP
  have hmul_zero : ∀ q : Var m n → K, eval q (P * M_poly.det) = 0 := by
    intro q
    rw [map_mul]
    by_cases hdet_q : eval q M_poly.det = 0
    · rw [hdet_q, mul_zero]
    · let p := (varArrowEquiv m n K).symm q
      have hq_eq : varArrowEquiv m n K p = q := (varArrowEquiv m n K).apply_symm_apply q
      have hp_S0 : p ∈ sampleS0 m n K := by
        rw [mem_sampleS0_iff]
        let A_sub : Matrix (Fin n) (Fin n) K := p.1.submatrix (Fin.castLE hnm) id
        have hsub_det : A_sub.det ≠ 0 := by
          have heq : A_sub = (eval q).mapMatrix M_poly := by
            ext i j
            simp [A_sub, M_poly, ← hq_eq]
          rw [heq, ← RingHom.map_det]
          exact hdet_q
        have hinj : Function.Injective p.1.mulVecLin := by
          intro u v huv
          have hsub_uv : A_sub *ᵥ u = A_sub *ᵥ v := by
            ext i
            exact congrFun huv (Fin.castLE hnm i)
          have hinv := congrArg (Matrix.mulVec A_sub⁻¹) hsub_uv
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hsub_det),
            Matrix.one_mulVec, Matrix.one_mulVec] at hinv
          exact hinv
        rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
      have hPq : eval q P = 0 := by
        rw [← aeval_eq_eval, ← hq_eq]
        exact hP _ ⟨p, hp_S0, rfl⟩
      rw [hPq, zero_mul]
  have hP0 : P = 0 := (mul_eq_zero.mp (MvPolynomial.funext hmul_zero)).resolve_right hdet_ne
  simp [hP0]

/-- For `n ≤ m` over an infinite field `K`, the sorted sample locus `S₁ = α(S₀)` is Zariski-dense
in `D_{n+1}(A | y)` (`arxiv.tex:411, 511`). -/
theorem zariskiClosure_sampleS1_eq_detVariety {m n : ℕ} (hnm : n ≤ m) (K : Type*)
    [Field K] [Infinite K] :
    zariskiClosure K (prodArrowEquiv m n K '' sampleS1 m n K) =
      prodArrowEquiv m n K '' detVariety m n K := by
  apply le_antisymm
  · rw [(zariskiClosure_isClosed_detVariety K).closure_le_iff]
    exact Set.image_mono fun _ hp ↦ hp.1
  · rw [← zariskiClosure_range_alphaMap_eq_detVariety K,
      (isClosed_zariskiClosure _).closure_le_iff]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    have hmem_univ : varArrowEquiv m n K p ∈
        zariskiClosure K (varArrowEquiv m n K '' sampleS0 m n K) := by
      rw [zariskiClosure_sampleS0_eq_univ hnm K]; trivial
    have himg := image_zariskiClosure_subset_zariskiClosure_image (alphaPoly m n K)
      (varArrowEquiv m n K '' sampleS0 m n K) ⟨varArrowEquiv m n K p, hmem_univ, rfl⟩
    change (fun s ↦ aeval (varArrowEquiv m n K p) (alphaPoly m n K s)) ∈ _ at himg
    rw [aeval_alphaPoly_eq] at himg
    refine (zariskiClosure K).monotone ?_ himg
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    change (fun s ↦ aeval (varArrowEquiv m n K q) (alphaPoly m n K s)) ∈ _
    rw [aeval_alphaPoly_eq]
    exact ⟨alphaMap q, alphaMap_mapsTo_S0_S1 hq, rfl⟩

/-- For `0 < n` and `n + 1 ≤ m` over a characteristic-zero field `K`, `openLocusW1 m n K` is
Zariski-dense in `detVariety m n K` (`arxiv.tex:581, 586`). -/
theorem zariskiClosure_openLocusW1_eq_detVariety {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] :
    zariskiClosure K (prodArrowEquiv m n K '' openLocusW1 m n K) =
      prodArrowEquiv m n K '' detVariety m n K := by
  classical
  have _ : Infinite K := CharZero.infinite K
  apply le_antisymm
  · rw [(zariskiClosure_isClosed_detVariety K).closure_le_iff]
    exact Set.image_mono fun _ hp ↦ hp.1
  · let badSet : Finset (Equiv.Perm (Fin m)) → Set ((Fin m × Fin n) ⊕ Fin m → K) :=
      fun s ↦ ⋃ τ ∈ s, prodArrowEquiv m n K '' permDetVariety K τ
    have hclosed_bad : ∀ s : Finset (Equiv.Perm (Fin m)),
        (zariskiClosure K).IsClosed (badSet s) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [badSet, Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
        rw [zariskiClosure_isClosed_iff]
        exact ⟨⊤, zeroLocus_top⟩
      | insert τ s _ ih =>
        have heq : badSet (insert τ s) =
            (prodArrowEquiv m n K '' permDetVariety K τ) ∪ badSet s := by
          ext x; simp [badSet, Finset.mem_insert]
        rw [heq]
        exact isClosed_union_zariskiClosure (zariskiClosure_isClosed_permDetVariety K τ) ih
    let C := badSet (Finset.univ.erase 1)
    have hsub : prodArrowEquiv m n K '' detVariety m n K ⊆
        zariskiClosure K (prodArrowEquiv m n K '' openLocusW1 m n K) ∪ C := by
      rintro _ ⟨p, hp, rfl⟩
      by_cases hpW1 : p ∈ openLocusW1 m n K
      · exact Or.inl ((zariskiClosure K).le_closure _ ⟨p, hpW1, rfl⟩)
      · right
        rw [mem_openLocusW1_iff] at hpW1
        push Not at hpW1
        obtain ⟨τ, hτ1, hτmem⟩ := hpW1 hp
        exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hτ1, Finset.mem_univ τ⟩) ⟨p, hτmem, rfl⟩
    have hnot_C : ¬ (prodArrowEquiv m n K '' detVariety m n K ⊆ C) := by
      intro hsubC
      obtain ⟨p₀, ⟨hp₀W1, _⟩, _⟩ := exists_mem_openLocusW1_inter_sampleS1 hn hmn K
      have hmemC : prodArrowEquiv m n K p₀ ∈ C := hsubC ⟨p₀, hp₀W1.1, rfl⟩
      simp only [C, badSet, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true] at hmemC
      obtain ⟨τ, hτ1, q, hq, heq⟩ := hmemC
      have hpq : q = p₀ := (prodArrowEquiv m n K).injective heq
      subst hpq
      rw [mem_openLocusW1_iff] at hp₀W1
      exact hp₀W1.2 τ hτ1 hq
    exact ((detVariety_irreducible K).2 _ C
      (isClosed_zariskiClosure _) (hclosed_bad _) hsub).resolve_right hnot_C

private def permCoordLinearEquiv (m n : ℕ) (K : Type*) [Semiring K] (σ : Equiv.Perm (Fin m)) :
    ((Fin m × Fin n) ⊕ Fin m → K) ≃ₗ[K] ((Fin m × Fin n) ⊕ Fin m → K) :=
  LinearEquiv.piCongrLeft' K (fun _ ↦ K) (Equiv.sumCongr (Equiv.refl _) σ)

private lemma permCoordLinearEquiv_prodArrowEquiv {m n : ℕ} {K : Type*} [Semiring K]
    (σ : Equiv.Perm (Fin m)) (p : Matrix (Fin m) (Fin n) K × (Fin m → K)) :
    permCoordLinearEquiv m n K σ (prodArrowEquiv m n K p) =
      prodArrowEquiv m n K (permFiber σ p) := by
  ext s
  rcases s with ⟨i, j⟩ | i
  · simp [permCoordLinearEquiv]
  · simp [permCoordLinearEquiv, permuteVec_apply]

/-- For `0 < n`, `n + 1 ≤ m`, `CharZero K`, and any `σ : Equiv.Perm (Fin m)`, `σ(W₁)` is
Zariski-dense in `σ(D_{n+1}(A | y))` (`arxiv.tex:670-671`). -/
theorem zariskiClosure_permFiber_openLocusW1_eq_permDetVariety {m n : ℕ} (hn : 0 < n)
    (hmn : n + 1 ≤ m) (K : Type*) [Field K] [CharZero K] (σ : Equiv.Perm (Fin m)) :
    zariskiClosure K (prodArrowEquiv m n K '' (permFiber σ '' openLocusW1 m n K)) =
      prodArrowEquiv m n K '' permDetVariety K σ := by
  have himg : prodArrowEquiv m n K '' (permFiber σ '' openLocusW1 m n K) =
      permCoordLinearEquiv m n K σ '' (prodArrowEquiv m n K '' openLocusW1 m n K) := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨prodArrowEquiv m n K p, ⟨p, hp, rfl⟩, permCoordLinearEquiv_prodArrowEquiv σ p⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨permFiber σ p, ⟨p, hp, rfl⟩, (permCoordLinearEquiv_prodArrowEquiv σ p).symm⟩
  rw [himg, zariskiClosure_image_linearEquiv, zariskiClosure_openLocusW1_eq_detVariety hn hmn K]
  ext x
  simp only [Set.mem_image, permDetVariety_def]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨permFiber σ p, ⟨p, hp, rfl⟩, (permCoordLinearEquiv_prodArrowEquiv σ p).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨prodArrowEquiv m n K p, ⟨p, hp, rfl⟩, permCoordLinearEquiv_prodArrowEquiv σ p⟩

/-- For `n ≤ m` over an infinite field `K`, the USP sample set `S` is Zariski-dense in
`X = unionDetVariety m n K` (`arxiv.tex:661`). -/
theorem zariskiClosure_sampleS_eq_unionDetVariety {m n : ℕ} (hnm : n ≤ m) (K : Type*)
    [Field K] [Infinite K] :
    zariskiClosure K (prodArrowEquiv m n K '' sampleS m n K) =
      prodArrowEquiv m n K '' unionDetVariety m n K := by
  apply le_antisymm
  · rw [(zariskiClosure_isClosed_unionDetVariety K).closure_le_iff]
    exact Set.image_mono (sampleS_subset_unionDetVariety K)
  · rintro _ ⟨_, ⟨_, ⟨σ, rfl⟩, ⟨p, hp, rfl⟩⟩, rfl⟩
    have hp_cl : prodArrowEquiv m n K p ∈
        zariskiClosure K (prodArrowEquiv m n K '' sampleS1 m n K) := by
      rw [zariskiClosure_sampleS1_eq_detVariety hnm K]
      exact ⟨p, hp, rfl⟩
    have himg : permCoordLinearEquiv m n K σ (prodArrowEquiv m n K p) ∈
        zariskiClosure K
          (permCoordLinearEquiv m n K σ '' (prodArrowEquiv m n K '' sampleS1 m n K)) := by
      rw [zariskiClosure_image_linearEquiv]
      exact ⟨prodArrowEquiv m n K p, hp_cl, rfl⟩
    rw [permCoordLinearEquiv_prodArrowEquiv] at himg
    refine (zariskiClosure K).monotone ?_ himg
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rw [permCoordLinearEquiv_prodArrowEquiv]
    exact ⟨permFiber σ q, Set.mem_iUnion.mpr ⟨σ, q, hq, rfl⟩, rfl⟩

/-- For `0 < n` and `n + 1 ≤ m` over a characteristic-zero field `K`, `W = openLocusW m n K` is
Zariski-dense in `X = unionDetVariety m n K` (`arxiv.tex:676-677`). -/
theorem zariskiClosure_openLocusW_eq_unionDetVariety {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] :
    zariskiClosure K (prodArrowEquiv m n K '' openLocusW m n K) =
      prodArrowEquiv m n K '' unionDetVariety m n K := by
  apply le_antisymm
  · rw [(zariskiClosure_isClosed_unionDetVariety K).closure_le_iff]
    exact Set.image_mono (openLocusW_subset_unionDetVariety K)
  · rintro _ ⟨p, hp, rfl⟩
    rcases mem_unionDetVariety_iff.mp hp with ⟨σ, hpσ⟩
    have hmem : prodArrowEquiv m n K p ∈
        zariskiClosure K (prodArrowEquiv m n K '' (permFiber σ '' openLocusW1 m n K)) := by
      rw [zariskiClosure_permFiber_openLocusW1_eq_permDetVariety hn hmn K σ]
      exact ⟨p, hpσ, rfl⟩
    refine (zariskiClosure K).monotone (Set.image_mono ?_) hmem
    rintro _ ⟨q, hq, rfl⟩
    exact Set.mem_iUnion.mpr ⟨σ, q, hq, rfl⟩

/-- Over any infinite field `K`, `cl(β(D_{n+1}(A | y))) = cl(g(K^{m×n} × K^n))`
(`arxiv.tex:531`). -/
theorem zariskiClosure_betaMap_detVariety_eq_range_gMap {m n : ℕ} (K : Type*)
    [Field K] [Infinite K] :
    zariskiClosure K (prodArrowEquiv m n K '' (betaMap '' detVariety m n K)) =
      zariskiClosure K (prodArrowEquiv m n K '' Set.range gMap) := by
  apply le_antisymm
  · rw [(isClosed_zariskiClosure _).closure_le_iff]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hp_cl : prodArrowEquiv m n K p ∈
        zariskiClosure K (prodArrowEquiv m n K '' Set.range alphaMap) := by
      rw [zariskiClosure_range_alphaMap_eq_detVariety K]
      exact ⟨p, hp, rfl⟩
    have himg := image_zariskiClosure_subset_zariskiClosure_image (betaPoly m n K)
      (prodArrowEquiv m n K '' Set.range alphaMap) ⟨prodArrowEquiv m n K p, hp_cl, rfl⟩
    change (fun s ↦ aeval (prodArrowEquiv m n K p) (betaPoly m n K s)) ∈ _ at himg
    rw [aeval_betaPoly_eq] at himg
    refine (zariskiClosure K).monotone ?_ himg
    rintro _ ⟨_, ⟨_, ⟨q, rfl⟩, rfl⟩, rfl⟩
    change (fun s ↦ aeval (prodArrowEquiv m n K (alphaMap q)) (betaPoly m n K s)) ∈ _
    rw [aeval_betaPoly_eq]
    exact ⟨gMap q, ⟨q, rfl⟩, rfl⟩
  · refine (zariskiClosure K).monotone (Set.image_mono ?_)
    rintro _ ⟨⟨A, ξ⟩, rfl⟩
    exact ⟨alphaMap (A, ξ), alphaMap_mem_detVariety A ξ, rfl⟩

/-- For `0 < n` and `n + 1 ≤ m` over a characteristic-zero field `K`, `β(W₁)` is Zariski-dense
in `β(D_{n+1}(A | y))` and in `g(K^{m×n} × K^n)` (`arxiv.tex:597`). -/
theorem zariskiClosure_betaMap_openLocusW1_eq_range_gMap {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] :
    zariskiClosure K (prodArrowEquiv m n K '' (betaMap '' openLocusW1 m n K)) =
      zariskiClosure K (prodArrowEquiv m n K '' Set.range gMap) := by
  have _ : Infinite K := CharZero.infinite K
  rw [← zariskiClosure_betaMap_detVariety_eq_range_gMap K]
  apply le_antisymm
  · exact (zariskiClosure K).monotone (Set.image_mono (Set.image_mono fun _ hp ↦ hp.1))
  · rw [(isClosed_zariskiClosure _).closure_le_iff]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hp_cl : prodArrowEquiv m n K p ∈
        zariskiClosure K (prodArrowEquiv m n K '' openLocusW1 m n K) := by
      rw [zariskiClosure_openLocusW1_eq_detVariety hn hmn K]
      exact ⟨p, hp, rfl⟩
    have himg := image_zariskiClosure_subset_zariskiClosure_image (betaPoly m n K)
      (prodArrowEquiv m n K '' openLocusW1 m n K) ⟨prodArrowEquiv m n K p, hp_cl, rfl⟩
    change (fun s ↦ aeval (prodArrowEquiv m n K p) (betaPoly m n K s)) ∈ _ at himg
    rw [aeval_betaPoly_eq] at himg
    refine (zariskiClosure K).monotone ?_ himg
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    change (fun s ↦ aeval (prodArrowEquiv m n K q) (betaPoly m n K s)) ∈ _
    rw [aeval_betaPoly_eq]
    exact ⟨betaMap q, ⟨q, hq, rfl⟩, rfl⟩

end ZariskiGeometry

end Papers.arxiv_2405_16407
