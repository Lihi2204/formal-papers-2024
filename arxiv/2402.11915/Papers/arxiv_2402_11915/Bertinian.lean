module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Dwivedi, Zeyu Guo, Ben Lee Volk,
   "Optimal Pseudorandom Generators for Low-Degree Polynomials Over Moderately Large Fields",
   arXiv:2402.11915, https://arxiv.org/abs/2402.11915. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11915.LecerfGeneric
public import Papers.arxiv_2402_11915.Indecomposable

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bertinian Bad Point Covering Lemmas (`arXiv:2402.11915` §4)

This module proves Lemma 4.5 (`lem:Bertinian`, `main.tex:502-518`), the upper bounds
$N(d, D, \mathbb{K}) \le 2^{d-1} - 1$ for $D \ge 2d - 1$ (`main.tex:550`) and
$N(d, D, \mathbb{K}) \le 1$ for $D \ge (d-1)(2d-1)$ (Lecerf's Theorem 6, `main.tex:496-498,546`),
the prime-degree single-polynomial Bertinian covering lemma (`main.tex:562-564,684-693`).

## Main results

* `lem_Bertinian` (`lem:Bertinian`, `main.tex:502-518`): $2^{d-1} - 1$ nonzero polynomials of
  degree $\le 2d - 1$ covering all Bertinian bad points of an irreducible $f$ under Hyp (H).
* `bertinianBadCoverNum_le_two_pow_sub_one` (`main.tex:550`):
  $N(d, D, \mathbb{K}) \le 2^{d-1} - 1$ for $D \ge 2d - 1$.
* `bertinianBadCoverNum_le_one` (`main.tex:546`):
  $N(d, D, \mathbb{K}) \le 1$ for $D \ge (d - 1)(2d - 1)$.
* `lem_Bertinian_prime_degree` (`main.tex:562-564,684-693`): for prime-degree $f$, a single
  nonzero polynomial of degree $\le 2d - 1$ covers all Bertinian bad points of $f - t$ in
  $\overline{\mathbb{F}}^n$.
-/

public section

namespace Papers.arxiv_2402_11915

/-! ### 1. UFD Factorization Helper and Linear-Algebra Minor Extraction -/

/-- Factor any nonzero non-unit element of a unique factorization domain into a `Fin s`-indexed
product of irreducible elements, with `2 ≤ s` whenever the element is reducible. -/
theorem exists_fin_irreducible_prod {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {h : R} (hh : h ≠ 0) (hnu : ¬ IsUnit h) :
    ∃ (s : ℕ) (fs : Fin s → R), 1 ≤ s ∧ (∀ r, Irreducible (fs r)) ∧ h = ∏ r : Fin s, fs r := by
  classical
  obtain ⟨factors, hprime, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors h hh
  obtain ⟨u, hu⟩ := hassoc
  have hne : factors ≠ 0 := by
    intro h0
    rw [h0, Multiset.prod_zero, one_mul] at hu
    exact hnu (hu ▸ u.isUnit)
  obtain ⟨p₀, hp₀⟩ := Multiset.exists_mem_of_ne_zero hne
  let rest := factors.erase p₀
  have hfac_eq : factors = p₀ ::ₘ rest := (Multiset.cons_erase hp₀).symm
  rw [hfac_eq] at hu hprime
  let L : List R := (p₀ * (u : R)) :: rest.toList
  refine ⟨L.length, fun r ↦ L[r.1], by simp [L], fun r ↦ ?_, ?_⟩
  · have hmem : L[r.1] ∈ L := List.getElem_mem r.2
    rcases List.mem_cons.mp hmem with hfirst | htail
    · dsimp only
      rw [hfirst]
      have hp0 : Irreducible p₀ := (hprime p₀ (Multiset.mem_cons_self _ _)).irreducible
      exact (associated_mul_unit_right p₀ _ u.isUnit).irreducible hp0
    · exact (hprime _ (Multiset.mem_cons_of_mem (Multiset.mem_toList.mp htail))).irreducible
  · dsimp only
    rw [Fin.prod_univ_getElem L]
    change h = (p₀ * (u : R)) * rest.toList.prod
    rw [Multiset.prod_toList, ← hu, Multiset.prod_cons]
    ring

/-- If `f` satisfies Hypothesis (H), then so does its line restriction `restrictLine a f`, with
the same `totalDegree`. -/
theorem satisfiesHypH_restrictLine {K : Type*} [Field K] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) K} (hH : SatisfiesHypH f) (a : Fin n → K) :
    SatisfiesHypH (restrictLine a f) ∧ (restrictLine a f).totalDegree = f.totalDegree := by
  let ψ : MvPolynomial (Fin n) K →+* MvPolynomial (Fin 1) K :=
    (MvPolynomial.aeval fun i : Fin n ↦
      MvPolynomial.C (a i) * (MvPolynomial.X 0 : MvPolynomial (Fin 1) K)).toRingHom
  have hmap_fin : finLastEquiv K 1 (restrictLine a f) = (finLastEquiv K n f).map ψ := by
    have hcomp :
        (finLastEquiv K 1).toRingHom.comp (restrictLine a).toRingHom =
          (Polynomial.mapRingHom ψ).comp (finLastEquiv K n).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change finLastEquiv K 1 (restrictLine a (MvPolynomial.C c)) =
          (finLastEquiv K n (MvPolynomial.C c)).map ψ
        have hrc : restrictLine a (MvPolynomial.C c) = MvPolynomial.C c := by
          simp [MvPolynomial.algebraMap_eq]
        have h1 : finLastEquiv K 1 (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
          have hc := (finLastEquiv K 1).commutes c
          rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 1) K)
            (Polynomial (MvPolynomial (Fin 1) K))] at hc
          simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hc
        have hn : finLastEquiv K n (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
          have hc := (finLastEquiv K n).commutes c
          rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
            (Polynomial (MvPolynomial (Fin n) K))] at hc
          simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hc
        rw [hrc, h1, hn, Polynomial.map_C]
        congr 1
        simp [ψ]
      · intro j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · change finLastEquiv K 1 (restrictLine a (MvPolynomial.X (Fin.last n))) =
            (finLastEquiv K n (MvPolynomial.X (Fin.last n))).map ψ
          rw [restrictLine_X_last, show (1 : Fin 2) = Fin.last 1 from rfl,
            finLastEquiv_X_last, finLastEquiv_X_last, Polynomial.map_X]
        · change finLastEquiv K 1 (restrictLine a (MvPolynomial.X i.castSucc)) =
            (finLastEquiv K n (MvPolynomial.X i.castSucc)).map ψ
          rw [restrictLine_X_castSucc, map_mul, show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
            finLastEquiv_X_castSucc, finLastEquiv_X_castSucc, Polynomial.map_C]
          have hC : finLastEquiv K 1 (MvPolynomial.C (a i)) =
              Polynomial.C (MvPolynomial.C (a i)) := by
            have hc := (finLastEquiv K 1).commutes (a i)
            rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 1) K)
              (Polynomial (MvPolynomial (Fin 1) K))] at hc
            simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hc
          rw [hC, ← Polynomial.C_mul]
          congr 1
          simp [ψ]
    exact congr_fun (congr_arg DFunLike.coe hcomp) f
  have hmonic : (finLastEquiv K 1 (restrictLine a f)).Monic := by
    rw [hmap_fin]; exact hH.monic_y.map ψ
  have hdegY : MvPolynomial.degreeOf (Fin.last 1) (restrictLine a f) = f.totalDegree := by
    rw [← natDegree_finLastEquiv, hmap_fin, hH.monic_y.natDegree_map ψ,
      natDegree_finLastEquiv, hH.degreeOf_y_eq_totalDegree]
  have hdeg_eq : (restrictLine a f).totalDegree = f.totalDegree :=
    le_antisymm (totalDegree_restrictLine_le a f)
      (hdegY ▸ MvPolynomial.degreeOf_le_totalDegree _ _)
  have hev0 : evalZeroY (restrictLine a f) = evalZeroY f := by
    rw [evalZeroY_eq_map_finLastEquiv, evalZeroY_eq_map_finLastEquiv, hmap_fin, Polynomial.map_map]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c; simp [ψ]
    · intro i; simp [ψ]
  exact ⟨{ one_le_totalDegree := hdeg_eq ▸ hH.one_le_totalDegree
           monic_y := hmonic
           degreeOf_y_eq_totalDegree := hdegY.trans hdeg_eq.symm
           resultant_ne_zero := hev0 ▸ hH.resultant_ne_zero }, hdeg_eq⟩

/-- The `F`-linear map sending `v : Fin m → F` to the matrix-vector product
`idx ↦ ∑ j, ι (A idx j) * v j`. -/
@[expose] def matrixMulVecLin {R F I : Type*} [CommRing R] [Field F] (ι : R →+* F)
    {m : ℕ} (A : I → Fin m → R) : (Fin m → F) →ₗ[F] (I → F) where
  toFun v idx := ∑ j : Fin m, ι (A idx j) * v j
  map_add' v₁ v₂ := by ext idx; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext idx
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Coordinate formula for `matrixMulVecLin ι A v`. -/
theorem matrixMulVecLin_apply {R F I : Type*} [CommRing R] [Field F] (ι : R →+* F)
    {m : ℕ} (A : I → Fin m → R) (v : Fin m → F) (idx : I) :
    matrixMulVecLin ι A v idx = ∑ j : Fin m, ι (A idx j) * v j := rfl

/-- Linear algebra minor extraction: if an `I × Fin m` matrix `A` over a domain `R` embedded in a
field `F` has kernel of `F`-dimension at most `k ≤ m`, then there exist `t = m - k` rows and
`t` columns forming a `t × t` minor `Q ∈ R` with `Q ≠ 0`. Moreover, for any ring map `ev : R →+* E`
into a field `E` with `ev Q ≠ 0`, the specialized linear system over `E` has kernel dimension at
most `k`. -/
theorem exists_nonvanishing_minor_of_finrank_ker_le
    {R F I : Type*} [CommRing R] [Field F] (ι : R →+* F)
    {m k : ℕ} (hk : k ≤ m) (A : I → Fin m → R)
    (hker : Module.finrank F (LinearMap.ker (matrixMulVecLin ι A)) ≤ k) :
    ∃ (r : Fin (m - k) → I) (c : Fin (m - k) → Fin m),
      Function.Injective c ∧
      Matrix.det (fun i j : Fin (m - k) ↦ A (r i) (c j)) ≠ 0 ∧
      ∀ {E : Type*} [Field E] (ev : R →+* E),
        ev (Matrix.det (fun i j : Fin (m - k) ↦ A (r i) (c j))) ≠ 0 →
        Module.finrank E (LinearMap.ker (matrixMulVecLin ev A)) ≤ k := by
  classical
  let T : (Fin m → F) →ₗ[F] (I → F) := matrixMulVecLin ι A
  let row : I → (Fin m → F) := fun idx j ↦ ι (A idx j)
  let W : Submodule F (Fin m → F) := Submodule.span F (Set.range row)
  -- Step 1: `m - k ≤ finrank F W` via rank-nullity on `Φ : (Fin m → F) →ₗ[F] Module.Dual F W`.
  let Φ : (Fin m → F) →ₗ[F] Module.Dual F W :=
    { toFun := fun v ↦
        { toFun := fun w ↦ ∑ j : Fin m, w.1 j * v j
          map_add' := fun w₁ w₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun s w ↦ by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun v₁ v₂ ↦ by
        ext w; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s v ↦ by
        ext w
        simp only [Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
          LinearMap.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hker_eq : LinearMap.ker Φ = LinearMap.ker T := by
    ext v
    simp only [LinearMap.mem_ker]
    constructor
    · intro hv
      ext idx
      have h1 := congr_arg (fun f : Module.Dual F W ↦ f ⟨row idx, Submodule.subset_span ⟨idx,
        rfl⟩⟩) hv
      simpa [Φ, T, matrixMulVecLin, row] using h1
    · intro hv
      ext ⟨w, hw⟩
      change ∑ j : Fin m, w j * v j = 0
      refine Submodule.span_induction (p := fun u _ ↦ ∑ j : Fin m, u j * v j = 0)
        (fun u hu ↦ ?_) (by simp) (fun x y _ _ hx hy ↦ by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero])
        (fun s x _ hx ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]
          calc ∑ j : Fin m, s * x j * v j = s * ∑ j : Fin m, x j * v j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = 0 := by rw [hx, mul_zero]) hw
      rcases hu with ⟨idx, rfl⟩
      exact congr_fun hv idx
  have hfinW : m - k ≤ Module.finrank F W := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [Module.finrank_fin_fun, hker_eq] at hrn
    have hdual : Module.finrank F (LinearMap.range Φ) ≤ Module.finrank F W := by
      calc Module.finrank F (LinearMap.range Φ)
          ≤ Module.finrank F (Module.Dual F W) := Submodule.finrank_le _
        _ = Module.finrank F W := Subspace.dual_finrank_eq
    have hkerT : Module.finrank F (LinearMap.ker T) ≤ k := hker
    omega
  -- Step 2: Pick `t = m - k` linearly independent rows `row (r i)`.
  let t := m - k
  obtain ⟨s, hs_sub, hspan_s, hli_s⟩ := exists_linearIndependent F (Set.range row)
  have hs_fin : s.Finite :=
    Cardinal.lt_aleph0_iff_set_finite.mp (hli_s.cardinal_le_rank.trans_lt
      (Module.rank_lt_aleph0 F (Fin m → F)))
  have hcard_s : t ≤ s.ncard := by
    let _ : Fintype s := hs_fin.fintype
    have hfin_eq : Module.finrank F W = s.ncard := by
      have hW_eq : W = Submodule.span F s := hspan_s.symm
      rw [hW_eq, finrank_span_set_eq_card (s := s) hli_s, Set.ncard_eq_toFinset_card s hs_fin]
      congr 1
    omega
  have hs_card : t ≤ hs_fin.toFinset.card := by rwa [← Set.ncard_eq_toFinset_card s hs_fin]
  obtain ⟨s', hs'_sub, hs'_card⟩ := Finset.exists_subset_card_eq hs_card
  let e_s : Fin t ≃ s' := (Fintype.equivFinOfCardEq (by simpa using hs'_card)).symm
  have hr_ex : ∀ i : Fin t, ∃ idx : I, row idx = (e_s i).1 := fun i ↦
    hs_sub (hs_fin.mem_toFinset.mp (hs'_sub (e_s i).2))
  choose r hr_eq using hr_ex
  have hli_r : LinearIndependent F (fun i : Fin t ↦ row (r i)) := by
    have hinj : Function.Injective (fun i : Fin t ↦ (⟨row (r i),
        hs_fin.mem_toFinset.mp (hs'_sub (by rw [hr_eq i]; exact (e_s i).2))⟩ : s)) := by
      intro i₁ i₂ h
      have h1 : (e_s i₁).1 = (e_s i₂).1 := by
        rw [← hr_eq i₁, ← hr_eq i₂]; exact congr_arg Subtype.val h
      exact e_s.injective (Subtype.ext h1)
    exact hli_s.comp _ hinj
  -- Step 3: Columns of the `t × m` matrix `B i j = row (r i) j` span `Fin t → F`.
  let col : Fin m → (Fin t → F) := fun j i ↦ row (r i) j
  have hcol_span : Submodule.span F (Set.range col) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_zero⟩ :=
      Submodule.exists_le_ker_of_lt_top (Submodule.span F (Set.range col))
        (lt_top_iff_ne_top.mpr hne)
    let u : Fin t → F := fun i ↦ φ (Pi.single i 1)
    have hu_ne : u ≠ 0 := by
      intro h0
      apply hφ_ne
      apply LinearMap.ext; intro x
      have hx : x = ∑ i : Fin t, x i • Pi.single i (1 : F) := by
        ext i'; simp [Pi.single_apply]
      rw [hx, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, show φ (Pi.single i 1) = u i from rfl, h0, Pi.zero_apply, smul_zero]
    have hcomb : ∑ i : Fin t, u i • row (r i) = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hcj : φ (col j) = 0 := hφ_zero (Submodule.subset_span ⟨j, rfl⟩)
      have hcj_eq : col j = ∑ i : Fin t, row (r i) j • Pi.single i (1 : F) := by
        ext i'; simp [col, Pi.single_apply]
      rw [hcj_eq, map_sum] at hcj
      simpa only [map_smul, smul_eq_mul, mul_comm, u] using hcj
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu_ne
    exact hi₀ (Fintype.linearIndependent_iff.mp hli_r u hcomb i₀)
  -- Step 4: Extract `t` linearly independent columns `c : Fin t → Fin m`.
  obtain ⟨sc, hsc_sub, hspan_sc, hli_sc⟩ := exists_linearIndependent F (Set.range col)
  have hsc_fin : sc.Finite :=
    Cardinal.lt_aleph0_iff_set_finite.mp (hli_sc.cardinal_le_rank.trans_lt
      (Module.rank_lt_aleph0 F (Fin t → F)))
  have hsc_card : sc.ncard = t := by
    let _ : Fintype sc := hsc_fin.fintype
    have htop : (⊤ : Submodule F (Fin t → F)) = Submodule.span F sc :=
      hcol_span.symm.trans hspan_sc.symm
    have h1 := congr_arg (fun M : Submodule F (Fin t → F) ↦ Module.finrank F M) htop
    rw [finrank_top, Module.finrank_fin_fun, finrank_span_set_eq_card (s := sc) hli_sc] at h1
    have hto : sc.toFinset.card = sc.ncard := by
      rw [Set.ncard_eq_toFinset_card sc hsc_fin]; congr 1
    exact hto.symm.trans h1.symm
  have hsc_fcard : hsc_fin.toFinset.card = t := by
    rw [← Set.ncard_eq_toFinset_card sc hsc_fin, hsc_card]
  let e_c : Fin t ≃ hsc_fin.toFinset := (Fintype.equivFinOfCardEq (by simpa using hsc_fcard)).symm
  have hc_ex : ∀ j : Fin t, ∃ idx : Fin m, col idx = (e_c j).1 := fun j ↦
    hsc_sub (hsc_fin.mem_toFinset.mp (e_c j).2)
  choose c hc_eq using hc_ex
  have hc_inj : Function.Injective c := by
    intro j₁ j₂ h
    have h1 : (e_c j₁).1 = (e_c j₂).1 := by rw [← hc_eq j₁, ← hc_eq j₂, h]
    exact e_c.injective (Subtype.ext h1)
  have hli_c : LinearIndependent F (fun j : Fin t ↦ col (c j)) := by
    have hinj : Function.Injective (fun j : Fin t ↦ (⟨col (c j),
        hsc_fin.mem_toFinset.mp (by rw [hc_eq j]; exact (e_c j).2)⟩ : sc)) := by
      intro j₁ j₂ h
      have h1 : (e_c j₁).1 = (e_c j₂).1 := by
        rw [← hc_eq j₁, ← hc_eq j₂]; exact congr_arg Subtype.val h
      exact e_c.injective (Subtype.ext h1)
    exact hli_sc.comp _ hinj
  -- Step 5: `det (A (r i) (c j)) ≠ 0` in `R`.
  let M_R : Matrix (Fin t) (Fin t) R := fun i j ↦ A (r i) (c j)
  have hdetF : Matrix.det (M_R.map ι) ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hcomb : ∑ j : Fin t, v j • col (c j) = 0 := by
      ext i
      have hi := congr_fun hv_mul i
      change ∑ x : Fin t, M_R.map ι i x * v x = 0 at hi
      simp_rw [Matrix.map_apply] at hi
      simpa [M_R, col, row, mul_comm] using hi
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv_ne
    exact hj₀ (Fintype.linearIndependent_iff.mp hli_c v hcomb j₀)
  have hdetR : Matrix.det M_R ≠ 0 := fun h0 ↦
    hdetF (by rw [show M_R.map ι = ι.mapMatrix M_R from rfl, ← RingHom.map_det, h0, map_zero])
  -- Step 6: Specialization kernel dimension bound when `ev (det M_R) ≠ 0`.
  refine ⟨r, c, hc_inj, hdetR, ?_⟩
  intro E _ ev hev
  let T_E : (Fin m → E) →ₗ[E] (I → E) := matrixMulVecLin ev A
  let P_E : (Fin m → E) →ₗ[E] (Fin t → E) :=
    { toFun := fun v i ↦ ∑ j : Fin m, ev (A (r i) j) * v j
      map_add' := fun v₁ v₂ ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s v ↦ by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hker_le : LinearMap.ker T_E ≤ LinearMap.ker P_E := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    ext i
    exact congr_fun hv (r i)
  have hP_surj : Function.Surjective P_E := by
    let M_E : Matrix (Fin t) (Fin t) E := M_R.map ev
    have hdetE : IsUnit M_E.det := isUnit_iff_ne_zero.mpr (by
      rw [show M_E = ev.mapMatrix M_R from rfl, ← RingHom.map_det]; exact hev)
    have : Invertible M_E := Matrix.invertibleOfIsUnitDet M_E hdetE
    intro w
    let u : Fin t → E := M_E⁻¹.mulVec w
    let v : Fin m → E := fun j ↦
      if h : ∃ j₀ : Fin t, c j₀ = j then u h.choose else 0
    refine ⟨v, ?_⟩
    ext i
    change ∑ j : Fin m, ev (A (r i) j) * v j = w i
    have hsum : ∑ j : Fin m, ev (A (r i) j) * v j = ∑ j₀ : Fin t, M_E i j₀ * u j₀ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ ∃ j₀ : Fin t, c j₀ =
        j)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ ∃ j₀ : Fin t, c j₀ = j),
          ev (A (r i) j) * v j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnot := (Finset.mem_filter.mp hj).2
        simp [v, hnot]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun j₀ _ ↦ c j₀) (fun j₀ _ ↦ by simp)
        (fun a _ b _ hab ↦ hc_inj hab)
        (fun j hj ↦ by
          obtain ⟨j₀, rfl⟩ := (Finset.mem_filter.mp hj).2
          exact ⟨j₀, Finset.mem_univ _, rfl⟩)
        (fun j₀ _ ↦ ?_) |>.symm
      have hex : ∃ j₁ : Fin t, c j₁ = c j₀ := ⟨j₀, rfl⟩
      have hch : hex.choose = j₀ := hc_inj hex.choose_spec
      change M_E i j₀ * u j₀ = ev (A (r i) (c j₀)) * v (c j₀)
      rw [show M_E i j₀ = ev (A (r i) (c j₀)) from rfl]
      simp [v, hex, hch]
    rw [hsum]
    have hmul := congr_fun (Matrix.mulVec_mulVec w M_E M_E⁻¹) i
    rw [Matrix.mul_nonsing_inv M_E hdetE, Matrix.one_mulVec] at hmul
    simpa [Matrix.mulVec, dotProduct, u] using hmul
  have hrn := LinearMap.finrank_range_add_finrank_ker P_E
  rw [LinearMap.range_eq_top.mpr hP_surj, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at hrn
  have hle := Submodule.finrank_mono hker_le
  change Module.finrank E (LinearMap.ker T_E) ≤ k
  omega

/-! ### 2. Lemma 4.5 (`lem:Bertinian`) and Covering Number Upper Bounds -/

/-- Lemma 4.5 (`lem:Bertinian`, `main.tex:502-518`): if $\mathrm{char}(\mathbb{K}) = 0$ or
$> d(d-1)$ and $f \in \mathbb{K}[\mathbf{x}, y]$ is irreducible of degree $d \ge 1$ satisfying
Hypothesis (H), then there exist $m = 2^{d-1} - 1$ nonzero polynomials
$Q_1, \dots, Q_m \in \mathbb{K}[\mathbf{z}]$ of degree at most $2d - 1$ such that for every
Bertinian bad point $\mathbf{a} \in \mathbb{K}^n$ for $f$, some $Q_i(\mathbf{a}) = 0$. -/
theorem lem_Bertinian {K : Type*} [Field K] [IsAlgClosed K] {n d : ℕ}
    (hchar : ringChar K = 0 ∨ d * (d - 1) < ringChar K)
    {f : MvPolynomial (Fin (n + 1)) K} (hirr : Irreducible f) (hdeg : f.totalDegree = d)
    (hH : SatisfiesHypH f) :
    ∃ Q : Fin (2 ^ (d - 1) - 1) → MvPolynomial (Fin n) K,
      (∀ i, Q i ≠ 0 ∧ (Q i).totalDegree ≤ 2 * d - 1) ∧
      ∀ a : Fin n → K, IsBertinianBad f a → ∃ i, MvPolynomial.eval a (Q i) = 0 := by
  classical
  have hd1 : 1 ≤ d := hdeg ▸ hH.one_le_totalDegree
  let i₀ : Fin d := ⟨0, by omega⟩
  obtain ⟨lam, hlam_inj, hlam_fac⟩ := exists_henselFactorization hdeg hH
  -- Enumerate all proper subsets of `Fin d` containing `i₀`.
  let P : Finset (Finset (Fin d)) :=
    Finset.univ.filter fun S : Finset (Fin d) ↦ i₀ ∈ S ∧ S ≠ Finset.univ
  have hP_card : P.card = 2 ^ (d - 1) - 1 := by
    let U : Finset (Fin d) := Finset.univ.erase i₀
    have hU_card : U.card = d - 1 := by simp [U]
    let P' : Finset (Finset (Fin d)) := U.powerset.erase U
    have hP'_card : P'.card = 2 ^ (d - 1) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.Subset.refl U)),
        Finset.card_powerset, hU_card]
    refine (Finset.card_bij (fun S _ ↦ S.erase i₀) ?_ ?_ ?_).trans hP'_card
    · intro S hS
      obtain ⟨hi₀, hne⟩ := (Finset.mem_filter.mp hS).2
      rw [Finset.mem_erase, Finset.mem_powerset]
      refine ⟨fun heq ↦ hne ?_, fun x hx ↦ by
        rw [Finset.mem_erase] at hx ⊢; exact ⟨hx.1, Finset.mem_univ _⟩⟩
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_cases hx : x = i₀
      · exact hx ▸ hi₀
      · have : x ∈ U := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
        rw [← heq] at this
        exact Finset.mem_of_mem_erase this
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2.1
      have h2 := (Finset.mem_filter.mp hS₂).2.1
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro T hT
      rw [Finset.mem_erase, Finset.mem_powerset] at hT
      have hi₀T : i₀ ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.2 h)).1 rfl
      refine ⟨insert i₀ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _,
        fun huniv ↦ hT.1 ?_⟩, Finset.erase_insert hi₀T⟩
      ext x
      simp only [U, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hx; exact fun h ↦ hi₀T (h ▸ hx)
      · intro hx
        have hmem : x ∈ insert i₀ T := by rw [huniv]; exact Finset.mem_univ x
        exact (Finset.mem_insert.mp hmem).resolve_left hx
  let eP : Fin (2 ^ (d - 1) - 1) ≃ P :=
    (Fintype.equivFinOfCardEq (by simpa using hP_card)).symm
  -- Apply `thm_lecerf_generic` to the single-factor factorization `f = ∏ _ : Fin 1, f`.
  let Kz := FractionRing (MvPolynomial (Fin n) K)
  let ι : MvPolynomial (Fin n) K →+* Kz := algebraMap _ _
  have hgen := thm_lecerf_generic (s := 1) hdeg hH hchar (le_refl (2 * d)) hlam_inj hlam_fac
    (fs := fun _ ↦ f) (fun _ ↦ hirr) (by simp)
  have hS0_univ : (Finset.univ.filter fun i : Fin d ↦
      (Polynomial.X - Polynomial.C (lam i)) ∣ toMvPowerSeriesPoly f) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [hlam_fac]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  -- For each `S ∈ P`, `indicatorVec S` is NOT a solution of `D_{z, 2*d}`, giving a nonzero `Q_S`.
  have hrow_ex : ∀ S : P, ∃ r : LecerfEqIdx d (2 * d),
      (∑ j ∈ S.1, lecerfEntryPoly lam (2 * d) r j) ≠ 0 := by
    intro S
    have hnot_sol : ¬ IsLecerfSolZ lam (2 * d) (indicatorVec S.1) := by
      intro hsol
      obtain ⟨c, hc⟩ := (hgen.2.2.2 (indicatorVec S.1)).mp hsol
      have hi₀_S : i₀ ∈ S.1 := (Finset.mem_filter.mp S.2).2.1
      have hne_univ : S.1 ≠ Finset.univ := (Finset.mem_filter.mp S.2).2.2
      obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin d, j₁ ∉ S.1 := by
        by_contra hall; push Not at hall
        exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
      have hval0 := congr_fun hc i₀
      have hval1 := congr_fun hc j₁
      simp only [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, hS0_univ, indicatorVec_apply,
        Finset.mem_univ, ↓reduceIte, mul_one, hi₀_S, hj₁] at hval0 hval1
      exact one_ne_zero (hval0.trans hval1.symm)
    rw [isLecerfSolZ_iff] at hnot_sol
    push Not at hnot_sol
    obtain ⟨r, hr⟩ := hnot_sol
    refine ⟨r, fun h0 ↦ hr ?_⟩
    have hsum : ∑ j : Fin d, ι (lecerfEntryPoly lam (2 * d) r j) * (indicatorVec S.1 j : Kz) =
        ι (∑ j ∈ S.1, lecerfEntryPoly lam (2 * d) r j) := by
      rw [map_sum, ← Finset.sum_subset (Finset.subset_univ S.1)]
      · refine Finset.sum_congr rfl fun j hj ↦ by simp [indicatorVec_apply, hj]
      · intro j _ hj; simp [indicatorVec_apply, hj]
    rw [hsum, h0, map_zero]
  choose rS hrS_ne using hrow_ex
  let Q : Fin (2 ^ (d - 1) - 1) → MvPolynomial (Fin n) K :=
    fun idx ↦ ∑ j ∈ (eP idx).1, lecerfEntryPoly lam (2 * d) (rS (eP idx)) j
  refine ⟨Q, fun idx ↦ ⟨hrS_ne (eP idx), ?_⟩, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    exact totalDegree_lecerfEntryPoly_le hd1 lam (2 * d) (rS (eP idx)) j
  · intro a ha_bad
    have hnot_irr : ¬ Irreducible (restrictLine a f) := by
      rwa [isBertinianBad_iff, isBertinianGood_iff_of_irreducible hirr] at ha_bad
    have ⟨hHa, hdega⟩ := satisfiesHypH_restrictLine hH a
    have hfa_ne : restrictLine a f ≠ 0 := by
      intro h0; have := hHa.one_le_totalDegree; simp [h0] at this
    have hfa_nu : ¬ IsUnit (restrictLine a f) := by
      intro hu
      have h0 := (isUnit_mvPolynomial_iff.mp hu).2
      have := hHa.one_le_totalDegree; omega
    obtain ⟨s, fs, hs1, hfs_irr, hfs_prod⟩ := exists_fin_irreducible_prod hfa_ne hfa_nu
    have hs2 : 2 ≤ s := by
      by_contra hlt
      have hs_eq : s = 1 := by omega
      subst hs_eq
      rw [Fin.prod_univ_one] at hfs_prod
      exact hnot_irr (hfs_prod ▸ hfs_irr 0)
    have hspec := thm_lecerf_spec hdeg hH hchar (le_refl (2 * d)) hlam_inj hlam_fac a
      hfs_irr hfs_prod
    let μ : Fin d → PowerSeries K := fun i ↦ evalRay a (substRay (lam i))
    let S : Fin s → Finset (Fin d) :=
      fun r ↦ Finset.univ.filter fun i ↦ (Polynomial.X - Polynomial.C (μ i)) ∣ bivToPS (fs r)
    -- Every `i : Fin d`, in particular `i₀`, lies in some `S r`.
    have hex_r : ∃ r : Fin s, i₀ ∈ S r := by
      have hprod_ps : (∏ r : Fin s, bivToPS (fs r)) =
          ∏ i : Fin d, (Polynomial.X - Polynomial.C (μ i)) := by
        have hμ_fac : bivToPS (restrictLine a f) =
            ∏ i : Fin d, (Polynomial.X - Polynomial.C (μ i)) := by
          rw [bivToPS_eq_finLast, ← map_evalRay_rayPoly, rayPoly_eq_map, hlam_fac,
            Polynomial.map_prod, Polynomial.map_prod]
          refine Finset.prod_congr rfl fun i _ ↦ by simp [μ]
        rw [← hμ_fac, hfs_prod]
        have hprod_biv : ∀ t : Finset (Fin s),
            bivToPS (∏ r ∈ t, fs r) = ∏ r ∈ t, bivToPS (fs r) := fun t ↦
          Finset.induction_on t (by
            rw [Finset.prod_empty, Finset.prod_empty, bivToPS_eq_map, bivToPolyXY_eq_map, map_one,
              Polynomial.map_one, Polynomial.map_one])
            fun a t ha ih ↦ by rw [Finset.prod_insert ha, Finset.prod_insert ha, bivToPS_mul, ih]
        exact (hprod_biv Finset.univ).symm
      have hdvd : (Polynomial.X - Polynomial.C (μ i₀)) ∣ ∏ r : Fin s, bivToPS (fs r) := by
        rw [hprod_ps]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀)
      have hev0 : (∏ r : Fin s, bivToPS (fs r)).eval (μ i₀) = 0 :=
        Polynomial.dvd_iff_isRoot.mp hdvd
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hev0
      obtain ⟨r, _, hr⟩ := hev0
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Polynomial.dvd_iff_isRoot.mpr hr⟩⟩
    obtain ⟨r₀, hr₀⟩ := hex_r
    obtain ⟨r₁, hr₁⟩ : ∃ r₁ : Fin s, r₁ ≠ r₀ := by
      by_cases h0 : (⟨0, by omega⟩ : Fin s) = r₀
      · exact ⟨⟨1, by omega⟩, fun h ↦ by
          have := congr_arg Fin.val (h.trans h0.symm); simp at this⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    obtain ⟨j₁, hj₁⟩ := hspec.1 r₁
    have hSr₀_ne_univ : S r₀ ≠ Finset.univ := by
      intro huniv
      have hj₁_in : j₁ ∈ S r₀ := huniv ▸ Finset.mem_univ j₁
      exact Finset.disjoint_left.mp (hspec.2.1 hr₁) hj₁ hj₁_in
    have hSr₀_mem : S r₀ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀, hSr₀_ne_univ⟩
    refine ⟨eP.symm ⟨S r₀, hSr₀_mem⟩, ?_⟩
    have hsol : IsLecerfSolSpec lam (2 * d) a (indicatorVec (S r₀)) :=
      (hspec.2.2.2 _).mpr ⟨fun r ↦ if r = r₀ then 1 else 0, by
        ext j
        rw [Finset.sum_eq_single r₀]
        · simp [S, μ]
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_univ r₀) h⟩
    have heq0 := hsol (rS ⟨S r₀, hSr₀_mem⟩)
    have hQ_eval : MvPolynomial.eval a (Q (eP.symm ⟨S r₀, hSr₀_mem⟩)) =
        ∑ j : Fin d, MvPolynomial.eval a (lecerfEntryPoly lam (2 * d) (rS ⟨S r₀, hSr₀_mem⟩) j) *
          (indicatorVec (S r₀) j : K) := by
      dsimp only [Q]
      rw [Equiv.apply_symm_apply, map_sum, ← Finset.sum_subset (Finset.subset_univ (S r₀))]
      · refine Finset.sum_congr rfl fun j hj ↦ by simp [indicatorVec_apply, hj]
      · intro j _ hj; simp [indicatorVec_apply, hj]
    rw [hQ_eval, heq0]

/-- Corollary (`main.tex:550`): under $\mathrm{char}(\mathbb{K}) = 0$ or $> d(d-1)$,
$N(d, D, \mathbb{K}) \le 2^{d-1} - 1$ for every $D \ge 2d - 1$. -/
theorem bertinianBadCoverNum_le_two_pow_sub_one {K : Type*} [Field K] [IsAlgClosed K]
    {d D : ℕ} (hd : 1 ≤ d) (hD : 2 * d - 1 ≤ D)
    (hchar : ringChar K = 0 ∨ d * (d - 1) < ringChar K) :
    bertinianBadCoverNum d D K ≤ ((2 ^ (d - 1) - 1 : ℕ) : ENat) := by
  refine bertinianBadCoverNum_le_of_cover fun n f hirr hdeg hH ↦ ?_
  let d' := f.totalDegree
  have hd'1 : 1 ≤ d' := hH.one_le_totalDegree
  have hchar' : ringChar K = 0 ∨ d' * (d' - 1) < ringChar K :=
    hchar.imp id fun hlt ↦ lt_of_le_of_lt
      (Nat.mul_le_mul hdeg (Nat.sub_le_sub_right hdeg 1)) hlt
  obtain ⟨Q', hQ', hcov'⟩ := lem_Bertinian hchar' hirr rfl hH
  have hm_le : 2 ^ (d' - 1) - 1 ≤ 2 ^ (d - 1) - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right hdeg 1)) 1
  let Q : Fin (2 ^ (d - 1) - 1) → MvPolynomial (Fin n) K :=
    fun i ↦ if h : i.1 < 2 ^ (d' - 1) - 1 then Q' ⟨i.1, h⟩ else 1
  refine ⟨Q, fun i ↦ ?_, fun a ha ↦ ?_⟩
  · dsimp only [Q]
    split_ifs with h
    · exact ⟨(hQ' ⟨i.1, h⟩).1, (hQ' ⟨i.1, h⟩).2.trans (by omega)⟩
    · exact ⟨one_ne_zero, by simp⟩
  · obtain ⟨j, hj⟩ := hcov' a ha
    refine ⟨⟨j.1, lt_of_lt_of_le j.2 hm_le⟩, ?_⟩
    simp [Q, j.2, hj]

/-- Lecerf's Theorem 6 (`main.tex:496-498,546`): under $\mathrm{char}(\mathbb{K}) = 0$ or
$> d(d-1)$, a single nonzero polynomial $Q \in \mathbb{K}[\mathbf{z}]$ of degree at most
$(d - 1)(2d - 1)$ vanishes at all Bertinian bad points of an irreducible $f$ of degree $d \ge 1$
satisfying Hypothesis (H). -/
theorem exists_single_poly_cover_bad_lecerf {K : Type*} [Field K] [IsAlgClosed K] {n d : ℕ}
    (hchar : ringChar K = 0 ∨ d * (d - 1) < ringChar K)
    {f : MvPolynomial (Fin (n + 1)) K} (hirr : Irreducible f) (hdeg : f.totalDegree = d)
    (hH : SatisfiesHypH f) :
    ∃ Q : MvPolynomial (Fin n) K,
      Q ≠ 0 ∧ Q.totalDegree ≤ (d - 1) * (2 * d - 1) ∧
      ∀ a : Fin n → K, IsBertinianBad f a → MvPolynomial.eval a Q = 0 := by
  classical
  have hd1 : 1 ≤ d := hdeg ▸ hH.one_le_totalDegree
  obtain ⟨lam, hlam_inj, hlam_fac⟩ := exists_henselFactorization hdeg hH
  let R := MvPolynomial (Fin n) K
  let Kz := FractionRing R
  let ι : R →+* Kz := algebraMap R Kz
  have hgen := thm_lecerf_generic (s := 1) hdeg hH hchar (le_refl (2 * d)) hlam_inj hlam_fac
    (fs := fun _ ↦ f) (fun _ ↦ hirr) (by simp)
  have hS0_univ : (Finset.univ.filter fun i : Fin d ↦
      (Polynomial.X - Polynomial.C (lam i)) ∣ toMvPowerSeriesPoly f) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [hlam_fac]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let A : LecerfEqIdx d (2 * d) → Fin d → R := fun r j ↦ lecerfEntryPoly lam (2 * d) r j
  have hker1 : Module.finrank Kz (LinearMap.ker (matrixMulVecLin ι A)) ≤ 1 := by
    have hle : LinearMap.ker (matrixMulVecLin ι A) ≤
        Submodule.span Kz {(indicatorVec (Finset.univ : Finset (Fin d)) : Fin d → Kz)} := by
      intro v hv
      have hsol : IsLecerfSolZ lam (2 * d) v := fun r ↦ congr_fun hv r
      obtain ⟨c, rfl⟩ := (hgen.2.2.2 v).mp hsol
      rw [Fin.sum_univ_one, hS0_univ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hv_ne : (indicatorVec (Finset.univ : Finset (Fin d)) : Fin d → Kz) ≠ 0 := fun h0 ↦
      (one_ne_zero : (1 : Kz) ≠ 0)
        (by simpa [indicatorVec_apply] using congr_fun h0 ⟨0, by omega⟩)
    have hfin1 : Module.finrank Kz
        (Submodule.span Kz {(indicatorVec (Finset.univ : Finset (Fin d)) : Fin d → Kz)}) = 1 :=
      finrank_span_singleton hv_ne
    exact (Submodule.finrank_mono hle).trans hfin1.le
  obtain ⟨r, c, _, hdet_ne, hspec_ker⟩ :=
    exists_nonvanishing_minor_of_finrank_ker_le ι hd1 A hker1
  let M : Matrix (Fin (d - 1)) (Fin (d - 1)) R := Matrix.of fun i j ↦ A (r i) (c j)
  let Q : R := M.det
  refine ⟨Q, hdet_ne, ?_, ?_⟩
  · -- Degree bound: `det` of `(d - 1) × (d - 1)` matrix with entries of degree `≤ 2d - 1`.
    dsimp only [Q]
    rw [Matrix.det_apply]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
    have hsmul : (Equiv.Perm.sign σ • ∏ i : Fin (d - 1), M (σ i) i).totalDegree ≤
        (∏ i : Fin (d - 1), M (σ i) i).totalDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg
      · rw [h1, one_smul]
      · rw [hneg, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul,
          MvPolynomial.totalDegree_neg]
    refine hsmul.trans ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
    calc ∑ i : Fin (d - 1), (M (σ i) i).totalDegree
        ≤ ∑ _i : Fin (d - 1), (2 * d - 1) :=
          Finset.sum_le_sum fun i _ ↦ totalDegree_lecerfEntryPoly_le hd1 lam (2 * d) _ _
      _ = (d - 1) * (2 * d - 1) := by simp
  · intro a ha_bad
    by_contra hQa_ne
    have hker_a := hspec_ker (MvPolynomial.eval a) hQa_ne
    have hnot_irr : ¬ Irreducible (restrictLine a f) := by
      rwa [isBertinianBad_iff, isBertinianGood_iff_of_irreducible hirr] at ha_bad
    have ⟨hHa, _⟩ := satisfiesHypH_restrictLine hH a
    have hfa_ne : restrictLine a f ≠ 0 := by
      intro h0; have := hHa.one_le_totalDegree; simp [h0] at this
    have hfa_nu : ¬ IsUnit (restrictLine a f) := by
      intro hu; have := (isUnit_mvPolynomial_iff.mp hu).2; have := hHa.one_le_totalDegree; omega
    obtain ⟨s, fs, _, hfs_irr, hfs_prod⟩ := exists_fin_irreducible_prod hfa_ne hfa_nu
    have hs2 : 2 ≤ s := by
      by_contra hlt
      have hs_eq : s = 1 := by omega
      subst hs_eq; rw [Fin.prod_univ_one] at hfs_prod
      exact hnot_irr (hfs_prod ▸ hfs_irr 0)
    have hspec := thm_lecerf_spec hdeg hH hchar (le_refl (2 * d)) hlam_inj hlam_fac a
      hfs_irr hfs_prod
    let μ : Fin d → PowerSeries K := fun i ↦ evalRay a (substRay (lam i))
    let S : Fin s → Finset (Fin d) :=
      fun idx ↦ Finset.univ.filter fun i ↦ (Polynomial.X - Polynomial.C (μ i)) ∣ bivToPS (fs idx)
    have hspan_le : Submodule.span K (Set.range fun idx : Fin s ↦ (indicatorVec (S idx) : Fin d →
      K)) ≤ LinearMap.ker (matrixMulVecLin (MvPolynomial.eval a) A) := by
      rw [Submodule.span_le]
      rintro _ ⟨idx, rfl⟩
      have hsol : IsLecerfSolSpec lam (2 * d) a (indicatorVec (S idx)) :=
        (hspec.2.2.2 _).mpr ⟨fun r' ↦ if r' = idx then 1 else 0, by
          ext j
          rw [Finset.sum_eq_single idx]
          · simp [S, μ]
          · intro r' _ hr'; simp [hr']
          · intro h; exact absurd (Finset.mem_univ idx) h⟩
      ext eqIdx
      exact hsol eqIdx
    have hs_le : s ≤ 1 := by
      calc s = Module.finrank K
              (Submodule.span K (Set.range fun idx : Fin s ↦ (indicatorVec (S idx) : Fin d → K))) :=
            ((finrank_span_eq_card hspec.2.2.1).trans (Fintype.card_fin s)).symm
        _ ≤ 1 := (Submodule.finrank_mono hspan_le).trans hker_a
    omega

/-- Corollary (`main.tex:546`): under $\mathrm{char}(\mathbb{K}) = 0$ or $> d(d-1)$,
$N(d, D, \mathbb{K}) \le 1$ for every $D \ge (d - 1)(2d - 1)$. -/
theorem bertinianBadCoverNum_le_one {K : Type*} [Field K] [IsAlgClosed K]
    {d D : ℕ} (hd : 1 ≤ d) (hD : (d - 1) * (2 * d - 1) ≤ D)
    (hchar : ringChar K = 0 ∨ d * (d - 1) < ringChar K) :
    bertinianBadCoverNum d D K ≤ 1 := by
  refine bertinianBadCoverNum_le_of_cover (m := 1) fun n f hirr hdeg hH ↦ ?_
  let d' := f.totalDegree
  have hchar' : ringChar K = 0 ∨ d' * (d' - 1) < ringChar K :=
    hchar.imp id fun hlt ↦ lt_of_le_of_lt
      (Nat.mul_le_mul hdeg (Nat.sub_le_sub_right hdeg 1)) hlt
  obtain ⟨Q, hQ_ne, hQ_deg, hcov⟩ := exists_single_poly_cover_bad_lecerf hchar' hirr rfl hH
  have hdeg_le : (d' - 1) * (2 * d' - 1) ≤ D :=
    (Nat.mul_le_mul (Nat.sub_le_sub_right hdeg 1) (by omega)).trans hD
  exact ⟨fun _ ↦ Q, fun _ ↦ ⟨hQ_ne, hQ_deg.trans hdeg_le⟩, fun a ha ↦ ⟨0, hcov a ha⟩⟩

/-! ### 3. Prime-Degree Single-Polynomial Bertinian Lemma (`main.tex:562-564,684-693`) -/

/-- Ring isomorphism
`AlgebraicClosure (RatFunc (AlgebraicClosure F)) ≃+* AlgebraicClosure (RatFunc F)`
extending `algClosureToRatFuncAlgClosure F` and sending `RatFunc.X` to `RatFunc.X`. -/
private lemma exists_algClosure_ratFunc_equiv (F : Type*) [Field F] :
    ∃ Φ : AlgebraicClosure (RatFunc (AlgebraicClosure F)) ≃+* AlgebraicClosure (RatFunc F),
      (∀ c : AlgebraicClosure F,
        Φ (toRatFuncAlgClosure (AlgebraicClosure F) c) = algClosureToRatFuncAlgClosure F c) ∧
      Φ (algebraMap (RatFunc (AlgebraicClosure F))
          (AlgebraicClosure (RatFunc (AlgebraicClosure F))) RatFunc.X) =
        algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X := by
  classical
  let K := AlgebraicClosure F
  let L := AlgebraicClosure (RatFunc F)
  let ιK : K →+* L := algClosureToRatFuncAlgClosure F
  let t : L := algebraMap (RatFunc F) L RatFunc.X
  -- `t` is transcendental over `ιK(K)` because `K` is algebraic over `F` and `t` is transcendental
  -- over `F`.
  have ht_trans : ∀ p : Polynomial K, p ≠ 0 → (p.map ιK).eval t ≠ 0 := by
    intro p hp hpt
    -- Since `K / F` is algebraic, `t` would be algebraic over `K`, hence over `F`, contradicting
    -- `RatFunc.X`.
    let _ : Algebra K L := ιK.toAlgebra
    have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun c ↦ by
      change algebraMap F L c = ιK (algebraMap F K c)
      rw [IsScalarTower.algebraMap_apply F (RatFunc F) L]
      exact (congr_fun (congr_arg DFunLike.coe
        (algClosureToRatFuncAlgClosure_comp_algebraMap F)) c).symm
    have hK_alg : IsAlgebraic K t := ⟨p, hp, by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hpt⟩
    have : Algebra.IsIntegral F K := Algebra.IsAlgebraic.isIntegral
    have hF_alg : IsAlgebraic F t :=
      isAlgebraic_iff_isIntegral.mpr (isIntegral_trans _ hK_alg.isIntegral)
    obtain ⟨q, hq_ne, hq_root⟩ := hF_alg
    have hq_rat : Polynomial.aeval (RatFunc.X : RatFunc F) q = 0 := by
      apply (algebraMap (RatFunc F) L).injective
      rw [map_zero]
      have hmap := Polynomial.aeval_algHom_apply
        (IsScalarTower.toAlgHom F (RatFunc F) L) (RatFunc.X : RatFunc F) q
      rw [show (IsScalarTower.toAlgHom F (RatFunc F) L) RatFunc.X = t from rfl] at hmap
      exact hmap.symm.trans hq_root
    have hX_eq : ∀ q' : Polynomial F, Polynomial.aeval (RatFunc.X : RatFunc F) q' =
        algebraMap (Polynomial F) (RatFunc F) q' := fun q' ↦ by
      induction q' using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        rfl
    rw [hX_eq q] at hq_rat
    exact hq_ne (RatFunc.algebraMap_injective F (hq_rat.trans (map_zero _).symm))
  -- Build the field embedding `φ : RatFunc K →+* L` sending `K ↦ ιK`, `X ↦ t`.
  let φPoly : Polynomial K →+* L := Polynomial.eval₂RingHom ιK t
  have hφPoly_inj : Function.Injective φPoly := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hne
    exact ht_trans p hne (by simpa [φPoly, Polynomial.eval₂_eq_eval_map] using hp)
  let φ : RatFunc K →+* L := IsLocalization.lift (M := nonZeroDivisors (Polynomial K))
    (g := φPoly) (fun y ↦ isUnit_iff_ne_zero.mpr (fun h0 ↦
      nonZeroDivisors.ne_zero y.2 (hφPoly_inj (h0.trans (map_zero φPoly).symm))))
  -- Make `L` an algebraic extension of `RatFunc K` via `φ`.
  let _ : Algebra (RatFunc K) L := φ.toAlgebra
  -- Build the natural inclusion `ψ : RatFunc F →+* RatFunc K` extending `algebraMap F K`.
  let ψPoly : Polynomial F →+* RatFunc K :=
    (algebraMap (Polynomial K) (RatFunc K)).comp (Polynomial.mapRingHom (algebraMap F K))
  have hψPoly_inj : Function.Injective ψPoly :=
    (RatFunc.algebraMap_injective K).comp (Polynomial.map_injective _ (algebraMap F K).injective)
  let ψ : RatFunc F →+* RatFunc K := IsLocalization.lift (M := nonZeroDivisors (Polynomial F))
    (g := ψPoly) (fun y ↦ isUnit_iff_ne_zero.mpr (fun h0 ↦
      nonZeroDivisors.ne_zero y.2 (hψPoly_inj (h0.trans (map_zero ψPoly).symm))))
  have hφ_comp_ψ : φ.comp ψ = algebraMap (RatFunc F) L := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial F))
    apply Polynomial.ringHom_ext
    · intro c
      change φ (ψ (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c))) =
        algebraMap (RatFunc F) L (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c))
      rw [IsLocalization.lift_eq, RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.map_C, IsLocalization.lift_eq]
      simp only [φPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      have h1 :=
        congr_fun (congr_arg DFunLike.coe (algClosureToRatFuncAlgClosure_comp_algebraMap F)) c
      simpa [ιK, toRatFuncAlgClosure_apply, RatFunc.algebraMap_C] using h1
    · change φ (ψ (algebraMap (Polynomial F) (RatFunc F) Polynomial.X)) =
        algebraMap (RatFunc F) L (algebraMap (Polynomial F) (RatFunc F) Polynomial.X)
      rw [IsLocalization.lift_eq, RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.map_X, IsLocalization.lift_eq]
      simp [φPoly, t, RatFunc.algebraMap_X]
  have : Algebra.IsAlgebraic (RatFunc K) L := ⟨fun y ↦ by
    obtain ⟨P, hP_ne, hP_root⟩ := Algebra.IsAlgebraic.isAlgebraic (R := RatFunc F) y
    refine ⟨P.map ψ, Polynomial.map_ne_zero hP_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    change Polynomial.eval₂ (φ.comp ψ) y P = 0
    rw [hφ_comp_ψ]
    exact hP_root⟩
  let ΦAlg : AlgebraicClosure (RatFunc K) →ₐ[RatFunc K] L :=
    IsAlgClosed.lift (R := RatFunc K) (S := AlgebraicClosure (RatFunc K)) (M := L)
  have hΦ_surj : Function.Surjective ΦAlg := by
    intro y
    have hy_int : IsIntegral (RatFunc K) y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
    let m := minpoly (RatFunc K) y
    have hm_ne : m ≠ 0 := minpoly.ne_zero hy_int
    have hspl : (m.map (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)))).Splits :=
      IsAlgClosed.splits _
    have hfac := hspl.eq_prod_roots
    have hmap_eq : (m.map (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)))).map
        ΦAlg.toRingHom = m.map (algebraMap (RatFunc K) L) := by
      rw [Polynomial.map_map]; congr 1; ext z; exact ΦAlg.commutes z
    have hy_root : (m.map (algebraMap (RatFunc K) L)).eval y = 0 := by
      rw [← Polynomial.eval₂_eq_eval_map]; exact minpoly.aeval (RatFunc K) y
    rw [← hmap_eq, hfac, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Multiset.map_map, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_multiset_prod, Multiset.map_map] at hy_root
    have hlc_ne :
        ΦAlg (m.map (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)))).leadingCoeff ≠ 0 :=
      (map_ne_zero ΦAlg).mpr (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.map_ne_zero hm_ne))
    have hprod0 := (mul_eq_zero.mp hy_root).resolve_left hlc_ne
    rw [Multiset.prod_eq_zero_iff] at hprod0
    obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp hprod0
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hr
    exact ⟨r, (sub_eq_zero.mp hr).symm⟩
  let ΦEquiv : AlgebraicClosure (RatFunc K) ≃ₐ[RatFunc K] L :=
    AlgEquiv.ofBijective ΦAlg ⟨ΦAlg.injective, hΦ_surj⟩
  refine ⟨ΦEquiv.toRingEquiv, fun c ↦ ?_, ?_⟩
  · change ΦAlg (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K))
      (algebraMap K (RatFunc K) c)) = ιK c
    rw [ΦAlg.commutes]
    change φ (algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c)) = ιK c
    rw [IsLocalization.lift_eq]; simp [φPoly]
  · change ΦAlg (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)) RatFunc.X) = t
    rw [ΦAlg.commutes]
    change φ (algebraMap (Polynomial K) (RatFunc K) Polynomial.X) = t
    rw [IsLocalization.lift_eq]; simp [φPoly]

/-- Prime-degree single-polynomial Bertinian lemma (`main.tex:562-564,684-693`): if
$f \in \mathbb{F}[\mathbf{x}, y]$ has prime total degree $d'$ with $\mathrm{char}(\mathbb{F}) = 0$
or $> d'(d'-1)$ and $f - t$ is irreducible over $\overline{\mathbb{F}(t)}$ satisfying Hypothesis
(H), then a single nonzero polynomial $Q \in \overline{\mathbb{F}(t)}[\mathbf{z}]$ of degree at
most $2d' - 1$ vanishes at every Bertinian bad point $\mathbf{a} \in \overline{\mathbb{F}}^n$ for
$f - t$. -/
theorem lem_Bertinian_prime_degree {F : Type*} [Field F] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) F} (hprime : Nat.Prime f.totalDegree)
    (hchar : ringChar F = 0 ∨ f.totalDegree * (f.totalDegree - 1) < ringChar F)
    (hirr : Irreducible (subTransc f)) (hH : SatisfiesHypH (subTransc f)) :
    ∃ Q : MvPolynomial (Fin n) (AlgebraicClosure (RatFunc F)),
      Q ≠ 0 ∧ Q.totalDegree ≤ 2 * f.totalDegree - 1 ∧
      ∀ a : Fin n → AlgebraicClosure F,
        IsBertinianBad (subTransc f) (fun j ↦ algClosureToRatFuncAlgClosure F (a j)) →
          MvPolynomial.eval (fun j ↦ algClosureToRatFuncAlgClosure F (a j)) Q = 0 := by
  classical
  let d := f.totalDegree
  have hd2 : 2 ≤ d := hprime.two_le
  have hd1 : 1 ≤ d := by omega
  let L := AlgebraicClosure (RatFunc F)
  let ιK : AlgebraicClosure F →+* L := algClosureToRatFuncAlgClosure F
  let t : L := algebraMap (RatFunc F) L RatFunc.X
  have hdeg_sub : (subTransc f).totalDegree = d := by
    have h1 : (MvPolynomial.map (toRatFuncAlgClosure F) f).totalDegree = d := by
      have hsupp : (MvPolynomial.map (toRatFuncAlgClosure F) f).support = f.support := by
        ext m
        simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
      unfold MvPolynomial.totalDegree; rw [hsupp]; rfl
    have hle : (subTransc f).totalDegree ≤ d :=
      (MvPolynomial.totalDegree_sub_C_le _ _).trans h1.le
    have hge : d ≤ (subTransc f).totalDegree := by
      have hadd : MvPolynomial.map (toRatFuncAlgClosure F) f = subTransc f + MvPolynomial.C t := by
        rw [subTransc_eq_map_sub_C]; dsimp only [t]; ring
      have h2 : d ≤ max (subTransc f).totalDegree (MvPolynomial.C t : MvPolynomial (Fin (n +
        1)) L).totalDegree := by
        rw [← h1, hadd]; exact MvPolynomial.totalDegree_add _ _
      rw [MvPolynomial.totalDegree_C] at h2
      omega
    exact le_antisymm hle hge
  have hcharL : ringChar L = 0 ∨ d * (d - 1) < ringChar L := by
    have heq : ringChar L = ringChar F :=
      ringChar.eq_iff.mpr
        (charP_of_injective_ringHom (toRatFuncAlgClosure F).injective (ringChar F))
    rwa [heq]
  obtain ⟨lam, hlam_inj, hlam_fac⟩ := exists_henselFactorization hdeg_sub hH
  -- Take the single singleton subset `S₀ = {0} ⊂ Fin d`.
  let i₀ : Fin d := ⟨0, by omega⟩
  let S₀ : Finset (Fin d) := {i₀}
  have hgen := thm_lecerf_generic (s := 1) hdeg_sub hH hcharL (le_refl (2 * d)) hlam_inj hlam_fac
    (fs := fun _ ↦ subTransc f) (fun _ ↦ hirr) (by simp)
  have hS_univ : (Finset.univ.filter fun i : Fin d ↦
      (Polynomial.X - Polynomial.C (lam i)) ∣ toMvPowerSeriesPoly (subTransc f)) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [hlam_fac]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let Kz := FractionRing (MvPolynomial (Fin n) L)
  let ιZ : MvPolynomial (Fin n) L →+* Kz := algebraMap _ _
  have hnot_sol : ¬ IsLecerfSolZ lam (2 * d) (indicatorVec S₀) := by
    intro hsol
    obtain ⟨c, hc⟩ := (hgen.2.2.2 (indicatorVec S₀)).mp hsol
    let i₁ : Fin d := ⟨1, by omega⟩
    have hval0 := congr_fun hc i₀
    have hval1 := congr_fun hc i₁
    have hne : i₁ ≠ i₀ := fun h ↦ by have := congr_arg Fin.val h; simp [i₀, i₁] at this
    simp only [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, hS_univ, indicatorVec_apply,
      Finset.mem_univ, ↓reduceIte, mul_one, S₀, Finset.mem_singleton, hne] at hval0 hval1
    exact one_ne_zero (hval0.trans hval1.symm)
  rw [isLecerfSolZ_iff] at hnot_sol
  push Not at hnot_sol
  obtain ⟨r₀, hr₀⟩ := hnot_sol
  let Q : MvPolynomial (Fin n) L := lecerfEntryPoly lam (2 * d) r₀ i₀
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hr₀
    have hsum : ∑ i : Fin d, ιZ (lecerfEntryPoly lam (2 * d) r₀ i) * (indicatorVec S₀ i : Kz) =
        ιZ Q := by
      rw [Finset.sum_eq_single i₀]
      · simp [indicatorVec_apply, S₀, Q]
      · intro i _ hi; simp [indicatorVec_apply, S₀, hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hsum, h0, map_zero]
  refine ⟨Q, hQ_ne, totalDegree_lecerfEntryPoly_le hd1 lam (2 * d) r₀ i₀, ?_⟩
  intro a ha_bad
  have hnot_irr : ¬ Irreducible (restrictLine (fun j ↦ ιK (a j)) (subTransc f)) := by
    rwa [isBertinianBad_iff, isBertinianGood_iff_of_irreducible hirr] at ha_bad
  -- Let `fKa := restrictLine a (map (algebraMap F (AlgebraicClosure F)) f) ∈ K[x, y]`.
  let K := AlgebraicClosure F
  let fK : MvPolynomial (Fin (n + 1)) K := MvPolynomial.map (algebraMap F K) f
  let fKa : MvPolynomial (Fin 2) K := restrictLine a fK
  have hres_eq : restrictLine (fun j ↦ ιK (a j)) (subTransc f) =
      MvPolynomial.map ιK fKa - MvPolynomial.C t := by
    have hmap_sub : restrictLine (fun j ↦ ιK (a j)) (subTransc f) =
        restrictLine (fun j ↦ ιK (a j)) (MvPolynomial.map (toRatFuncAlgClosure F) f) -
          MvPolynomial.C t := by
      rw [subTransc_eq_map_sub_C, map_sub]
      congr 1
      change restrictLine (fun j ↦ ιK (a j))
        (MvPolynomial.C (algebraMap (RatFunc F) L RatFunc.X)) =
        MvPolynomial.C (algebraMap (RatFunc F) L RatFunc.X)
      simp [MvPolynomial.algebraMap_eq]
    rw [hmap_sub]
    congr 1
    have h1 : MvPolynomial.map (toRatFuncAlgClosure F) f = MvPolynomial.map ιK fK := by
      rw [MvPolynomial.map_map, algClosureToRatFuncAlgClosure_comp_algebraMap]
    rw [h1]
    have hcomm : (restrictLine (fun j ↦ ιK (a j))).toRingHom.comp (MvPolynomial.map ιK) =
        (MvPolynomial.map ιK).comp (restrictLine a).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.map_C]
        rw [show restrictLine (fun j ↦ ιK (a j)) (MvPolynomial.C (ιK c)) = MvPolynomial.C (ιK c)
            from by simp [MvPolynomial.algebraMap_eq],
          show restrictLine a (MvPolynomial.C c) = MvPolynomial.C c from by
            simp [MvPolynomial.algebraMap_eq],
          MvPolynomial.map_C]
      · intro j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
    exact congr_fun (congr_arg DFunLike.coe hcomm) fK
  -- `fKa` has total degree `d` (prime!).
  have hfKa_deg : fKa.totalDegree = d := by
    have ⟨_, hdega⟩ := satisfiesHypH_restrictLine hH (fun j ↦ ιK (a j))
    rw [hdeg_sub, hres_eq] at hdega
    have hmap_deg : (MvPolynomial.map ιK fKa).totalDegree = fKa.totalDegree := by
      have hsupp : (MvPolynomial.map ιK fKa).support = fKa.support := by
        ext m; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
      unfold MvPolynomial.totalDegree; rw [hsupp]
    have hle : fKa.totalDegree ≤ d := by
      have hadd : MvPolynomial.map ιK fKa = (MvPolynomial.map ιK fKa - MvPolynomial.C t) +
          MvPolynomial.C t := by ring
      have h2 : (MvPolynomial.map ιK fKa).totalDegree ≤
          max (MvPolynomial.map ιK fKa - MvPolynomial.C t).totalDegree
            (MvPolynomial.C t : MvPolynomial (Fin 2) L).totalDegree := by
        conv_lhs => rw [hadd]
        exact MvPolynomial.totalDegree_add _ _
      rw [hmap_deg, hdega, MvPolynomial.totalDegree_C] at h2
      omega
    have hge : d ≤ fKa.totalDegree := by
      have h2 := MvPolynomial.totalDegree_sub_C_le (MvPolynomial.map ιK fKa) t
      rw [hdega, hmap_deg] at h2; exact h2
    exact le_antisymm hle hge
  -- By `exists_algClosure_ratFunc_equiv` + `lem_indec2irred_algClosed`, `fKa` is decomposable!
  obtain ⟨Φ, hΦK, hΦX⟩ := exists_algClosure_ratFunc_equiv F
  have hsub_red : ¬ Irreducible (subTransc fKa) := by
    intro hirr_sub
    apply hnot_irr
    have hmap_Φ : MvPolynomial.map Φ.toRingHom (subTransc fKa) =
        restrictLine (fun j ↦ ιK (a j)) (subTransc f) := by
      rw [hres_eq, subTransc_eq_map_sub_C, map_sub, MvPolynomial.map_map, MvPolynomial.map_C]
      change MvPolynomial.map _ fKa -
          MvPolynomial.C (Φ (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)) RatFunc.X)) =
        MvPolynomial.map ιK fKa - MvPolynomial.C t
      rw [hΦX]
      congr 1
      have hcomp : Φ.toRingHom.comp (toRatFuncAlgClosure K) = ιK := by
        ext c; exact hΦK c
      rw [hcomp]
    rw [← hmap_Φ]
    exact (MulEquiv.irreducible_iff (MvPolynomial.mapEquiv (Fin 2) Φ).toMulEquiv).mpr hirr_sub
  have hfKa_dec : IsDecomposable fKa := by
    by_contra hnot_dec
    have hind : IsIndecomposable fKa := ⟨by omega, hnot_dec⟩
    exact hsub_red ((lem_indec2irred_algClosed (by omega)).mp hind)
  -- Since `d` is prime, `fKa = α(β)` with `deg α = d` and `deg β = 1`!
  obtain ⟨β, α, hα_ge2, hfKa_eq⟩ := hfKa_dec
  have hα_ne : α ≠ 0 := by intro h0; simp [h0] at hα_ge2
  have hβ_pos : 1 ≤ β.totalDegree := by
    by_contra h0
    have hβ0 : β.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hβ0
    have hC : (Polynomial.aeval β α).totalDegree = 0 := by
      have : Polynomial.aeval β α = MvPolynomial.C (Polynomial.aeval (β.coeff 0) α) := by
        rw [hβ0, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
          Polynomial.eval₂_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by simp [map_mul, map_pow]
      rw [this, MvPolynomial.totalDegree_C]
    rw [← hfKa_eq, hfKa_deg] at hC; omega
  have hmul_deg : α.natDegree * β.totalDegree = d := by
    rw [← totalDegree_aeval_polynomial hα_ne hβ_pos, ← hfKa_eq, hfKa_deg]
  have hβ_deg1 : β.totalDegree = 1 := by
    rcases hprime.eq_one_or_self_of_dvd β.totalDegree ⟨α.natDegree, by linarith⟩ with h1 | hself
    · exact h1
    · rw [hself] at hmul_deg
      have : α.natDegree = 1 := Nat.eq_of_mul_eq_mul_right (show 0 < d by omega)
        (by rw [one_mul]; exact hmul_deg)
      omega
  have hα_deg : α.natDegree = d := by rw [hβ_deg1, mul_one] at hmul_deg; exact hmul_deg
  -- Over `L`, `α.map ιK - C t` splits into `d` linear factors, giving `d` degree-1 factors of
  -- `h_a`.
  let αt : Polynomial L := α.map ιK - Polynomial.C t
  have hαt_deg : αt.natDegree = d := by
    have hmap_deg : (α.map ιK).natDegree = d :=
      (Polynomial.natDegree_map_eq_of_injective ιK.injective α).trans hα_deg
    have hlt : (Polynomial.C t : Polynomial L).natDegree < (α.map ιK).natDegree := by
      rw [Polynomial.natDegree_C, hmap_deg]; omega
    rw [show αt = α.map ιK + (-Polynomial.C t) from sub_eq_add_neg _ _,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt), hmap_deg]
  have hαt_ne : αt ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hαt_deg; omega
  have hspl : αt.Splits := IsAlgClosed.splits αt
  have hcard_roots : αt.roots.card = d := by
    rw [Polynomial.splits_iff_card_roots.mp hspl, hαt_deg]
  let rList := αt.roots.toList
  have hrList_len : rList.length = d := by rw [Multiset.length_toList, hcard_roots]
  let βL : MvPolynomial (Fin 2) L := MvPolynomial.map ιK β
  have hβL_deg : βL.totalDegree = 1 := by
    have hsupp : βL.support = β.support := by
      ext m; simp [βL, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    have h1 : βL.totalDegree = β.totalDegree := by unfold MvPolynomial.totalDegree; rw [hsupp]
    rw [h1, hβ_deg1]
  let lc := αt.leadingCoeff
  have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hαt_ne
  let fs : Fin d → MvPolynomial (Fin 2) L := fun r ↦
    if r = i₀ then MvPolynomial.C lc * (βL - MvPolynomial.C (rList[r.1]'(by omega)))
    else βL - MvPolynomial.C (rList[r.1]'(by omega))
  have hdeg1_irr : ∀ (c : L) (u : L), u ≠ 0 →
    Irreducible (MvPolynomial.C u * (βL - MvPolynomial.C c)) := by
    intro c u hu
    have hdeg_lin : (βL - MvPolynomial.C c).totalDegree = 1 := by
      have hle : (βL - MvPolynomial.C c).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_sub_C_le _ _).trans hβL_deg.le
      have hge : 1 ≤ (βL - MvPolynomial.C c).totalDegree := by
        have hadd : βL = (βL - MvPolynomial.C c) + MvPolynomial.C c := by ring
        have h2 : βL.totalDegree ≤
            max (βL - MvPolynomial.C c).totalDegree
              (MvPolynomial.C c : MvPolynomial (Fin 2) L).totalDegree := by
          conv_lhs => rw [hadd]
          exact MvPolynomial.totalDegree_add _ _
        rw [hβL_deg, MvPolynomial.totalDegree_C] at h2; omega
      exact le_antisymm hle hge
    have hirr_lin : Irreducible (βL - MvPolynomial.C c) := by
      refine ⟨fun hu' ↦ by have := (isUnit_mvPolynomial_iff.mp hu').2; omega, fun p q hpq ↦ ?_⟩
      have hne : βL - MvPolynomial.C c ≠ 0 := by intro h0; simp [h0] at hdeg_lin
      have hp_ne : p ≠ 0 := fun h0 ↦ hne (by rw [hpq, h0, zero_mul])
      have hq_ne : q ≠ 0 := fun h0 ↦ hne (by rw [hpq, h0, mul_zero])
      have hsum := MvPolynomial.totalDegree_mul_of_isDomain hp_ne hq_ne
      rw [← hpq, hdeg_lin] at hsum
      rcases Nat.eq_zero_or_pos p.totalDegree with hp0 | hppos
      · exact Or.inl (isUnit_mvPolynomial_iff.mpr ⟨hp_ne, hp0⟩)
      · exact Or.inr (isUnit_mvPolynomial_iff.mpr ⟨hq_ne, by omega⟩)
    have hunit : IsUnit (MvPolynomial.C u : MvPolynomial (Fin 2) L) :=
      (isUnit_iff_ne_zero.mpr hu).map MvPolynomial.C
    rw [mul_comm]
    exact (associated_mul_unit_right _ _ hunit).irreducible hirr_lin
  have hfs_irr : ∀ r : Fin d, Irreducible (fs r) := by
    intro r
    dsimp only [fs]
    split_ifs
    · exact hdeg1_irr _ lc hlc_ne
    · simpa using hdeg1_irr (rList[r.1]'(by omega)) 1 one_ne_zero
  have hfs_prod : restrictLine (fun j ↦ ιK (a j)) (subTransc f) = ∏ r : Fin d, fs r := by
    rw [hres_eq, hfKa_eq]
    have haev_map : MvPolynomial.map ιK (Polynomial.aeval β α) - MvPolynomial.C t =
        Polynomial.aeval βL αt := by
      have h1 : MvPolynomial.map ιK (Polynomial.aeval β α) = Polynomial.aeval βL (α.map ιK) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
        congr 1; ext c; simp [MvPolynomial.algebraMap_eq]
      rw [h1, map_sub, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [haev_map, hspl.eq_prod_roots, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
      map_multiset_prod, Multiset.map_map]
    have hprod_list : (αt.roots.map (Polynomial.aeval βL ∘ fun r ↦ Polynomial.X -
      Polynomial.C r)).prod =
        ∏ r : Fin d, (βL - MvPolynomial.C (rList[r.1]'(by omega))) := by
      have h1 : αt.roots = (rList : Multiset L) := (Multiset.coe_toList αt.roots).symm
      rw [h1, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_getElem]
      refine Fintype.prod_equiv (finCongr (by simp [hrList_len])) _ _ fun r ↦ ?_
      simp [MvPolynomial.algebraMap_eq]
    rw [hprod_list]
    rw [← Finset.mul_prod_erase Finset.univ fs (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun r : Fin d ↦ βL -
        MvPolynomial.C (rList[r.1]'(by omega)))
        (Finset.mem_univ i₀)]
    have herase : ∏ r ∈ Finset.univ.erase i₀, fs r =
        ∏ r ∈ Finset.univ.erase i₀, (βL - MvPolynomial.C (rList[r.1]'(by omega))) :=
      Finset.prod_congr rfl fun r hr ↦ by simp [fs, (Finset.mem_erase.mp hr).1]
    rw [herase]
    simp [fs, lc, mul_assoc]
  -- Apply `thm_lecerf_spec` to this `d`-factor decomposition: every part `S r` has size `1`!
  have hspec := thm_lecerf_spec hdeg_sub hH hcharL (le_refl (2 * d)) hlam_inj hlam_fac
    (fun j ↦ ιK (a j)) hfs_irr hfs_prod
  let μ : Fin d → PowerSeries L := fun i ↦ evalRay (fun j ↦ ιK (a j)) (substRay (lam i))
  let S : Fin d → Finset (Fin d) :=
    fun r ↦ Finset.univ.filter fun i ↦ (Polynomial.X - Polynomial.C (μ i)) ∣ bivToPS (fs r)
  have hcard_sum : ∑ r : Fin d, (S r).card ≤ d := by
    have hdisj : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint S :=
      fun r₁ _ r₂ _ hne ↦ hspec.2.1 hne
    calc ∑ r : Fin d, (S r).card = (Finset.univ.biUnion S).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = d := Fintype.card_fin d
  have hcard_one : ∀ r : Fin d, (S r).card = 1 := by
    intro r
    have hge1 : ∀ r' : Fin d, 1 ≤ (S r').card := fun r' ↦ Finset.card_pos.mpr (hspec.1 r')
    by_contra hne1
    have hge2 : 2 ≤ (S r).card := by have := hge1 r; omega
    have hsum_gt : d < ∑ r' : Fin d, (S r').card := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun r' : Fin d ↦ (S r').card)
        (Finset.mem_univ r)
      have hrest : d - 1 ≤ ∑ r' ∈ Finset.univ.erase r, (S r').card := by
        calc d - 1 = ∑ _r' ∈ Finset.univ.erase r, 1 := by simp
          _ ≤ ∑ r' ∈ Finset.univ.erase r, (S r').card := Finset.sum_le_sum fun r' _ ↦ hge1 r'
      omega
    omega
  -- Find `r₁` with `i₀ ∈ S r₁`; since `(S r₁).card = 1`, `S r₁ = {i₀} = S₀`!
  have hex_r₁ : ∃ r₁ : Fin d, i₀ ∈ S r₁ := by
    have hprod_ps : (∏ r : Fin d, bivToPS (fs r)) =
        ∏ i : Fin d, (Polynomial.X - Polynomial.C (μ i)) := by
      have hμ_fac : bivToPS (restrictLine (fun j ↦ ιK (a j)) (subTransc f)) =
          ∏ i : Fin d, (Polynomial.X - Polynomial.C (μ i)) := by
        rw [bivToPS_eq_finLast, ← map_evalRay_rayPoly, rayPoly_eq_map, hlam_fac,
          Polynomial.map_prod, Polynomial.map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ by simp [μ]
      rw [← hμ_fac, hfs_prod]
      have hprod_biv : ∀ s : Finset (Fin d),
          bivToPS (∏ r ∈ s, fs r) = ∏ r ∈ s, bivToPS (fs r) := fun s ↦
        Finset.induction_on s (by
          rw [Finset.prod_empty, Finset.prod_empty, bivToPS_eq_map, bivToPolyXY_eq_map, map_one,
            Polynomial.map_one, Polynomial.map_one])
          fun a s ha ih ↦ by rw [Finset.prod_insert ha, Finset.prod_insert ha, bivToPS_mul, ih]
      exact (hprod_biv Finset.univ).symm
    have hdvd : (Polynomial.X - Polynomial.C (μ i₀)) ∣ ∏ r : Fin d, bivToPS (fs r) := by
      rw [hprod_ps]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀)
    have hev0 : (∏ r : Fin d, bivToPS (fs r)).eval (μ i₀) = 0 :=
      Polynomial.dvd_iff_isRoot.mp hdvd
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hev0
    obtain ⟨r₁, _, hr₁⟩ := hev0
    exact ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Polynomial.dvd_iff_isRoot.mpr hr₁⟩⟩
  obtain ⟨r₁, hr₁⟩ := hex_r₁
  have hS_eq : S r₁ = S₀ := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hcard_one r₁)
    rw [hx] at hr₁ ⊢
    rw [← Finset.mem_singleton.mp hr₁]
  have hsol : IsLecerfSolSpec lam (2 * d) (fun j ↦ ιK (a j)) (indicatorVec S₀) := by
    rw [← hS_eq]
    exact (hspec.2.2.2 _).mpr ⟨fun r' ↦ if r' = r₁ then 1 else 0, by
      ext j
      rw [Finset.sum_eq_single r₁]
      · simp [S, μ]
      · intro r' _ hr'; simp [hr']
      · intro h; exact absurd (Finset.mem_univ r₁) h⟩
  have heq0 := hsol r₀
  rw [Finset.sum_eq_single i₀] at heq0
  · simpa [indicatorVec_apply, S₀, Q] using heq0
  · intro i _ hi; simp [indicatorVec_apply, S₀, hi]
  · intro h; exact absurd (Finset.mem_univ i₀) h


end Papers.arxiv_2402_11915
