module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sowa, J. Fransson, "Nonlocal coherent
   states in an infinite array of boson sites", arXiv:2412.05991 (v1),
   https://arxiv.org/abs/2412.05991. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05991.NonlocalCoherentStates

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Collective Bosonic Creation and Annihilation Operators

Formalizes the sector correspondence with `SymmetricFock.SymFock` and the collective annihilation
and creation operators $C_s, C_s^\dagger$ on `BosonFock = ℓ²(ℕ₊, ℂ)` (`arXiv:2412.05991v1`,
Section 3, lines 368–460):

* Sector and domain correspondence between `BosonFock` (`particleSector`, `sectorProj`,
  `numberSqrtDomain`, `totalNumberDomain`) and `SymmetricFock.SymFock (ℓ²(Primes, ℂ))`.
* General operators `collectiveAnnihilOf`, `collectiveCreateOf` and unweighted `collectiveAnnihil`,
  `collectiveCreate` ($\mathrm{Re}(s) > 1/2$), together with unitary intertwining, formal
  adjointness, prime-sum actions on basis kets, and the coordinate formula.

Weighted generalizations, Theorem 2, and Corollary 1
appear in `CollectiveOperatorSectors` and `CollectiveOperatorClosures`.
-/

public section

noncomputable section

open Complex Filter Finset PaperLib Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2412_05991

/-! ### Sector and domain correspondence with `SymmetricFock.SymFock` -/

/-- Orthogonal projection `sectorProj n v` always lies in `particleSector n`. -/
theorem sectorProj_mem_particleSector (n : ℕ) (v : BosonFock) :
    sectorProj n v ∈ particleSector n := fun k hk ↦ by
  rw [sectorProj_apply]; split_ifs with h
  · exact absurd h hk
  · rfl

private lemma sectorProj_eq_self_of_mem {n : ℕ} {v : BosonFock} (hv : v ∈ particleSector n) :
    sectorProj n v = v := by
  ext k; rw [sectorProj_apply]; split_ifs with h
  · rfl
  · exact (hv k h).symm

private lemma sectorProj_eq_zero_of_ne {m n : ℕ} (hmn : m ≠ n) {v : BosonFock}
    (hv : v ∈ particleSector n) : sectorProj m v = 0 := by
  ext k; rw [sectorProj_apply, lp.coeFn_zero, Pi.zero_apply]; split_ifs with h
  · exact hv k (fun hkn ↦ hmn (h.symm.trans hkn))
  · rfl

/-- Unconditional orthogonal sector decomposition $v = \sum_{n=0}^\infty \Pi_n v$ in
`BosonFock`. -/
theorem hasSum_sectorProj (v : BosonFock) : HasSum (fun n : ℕ ↦ sectorProj n v) v := by
  have hsing := lp.hasSum_single (E := fun n : ℕ ↦ particleSector n)
    (by simp : (2 : ℝ≥0∞) ≠ ∞) (bosonFockSectorEquiv v)
  have hmap : HasSum (fun n : ℕ ↦
      bosonFockSectorEquiv.symm (lp.single 2 n (bosonFockSectorEquiv v n))) v := by
    simpa only [ContinuousLinearMap.coe_coe, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply] using
      hsing.mapL bosonFockSectorEquiv.symm.toLinearIsometry.toContinuousLinearMap
  refine hmap.congr_fun fun n ↦ ?_
  have heq : bosonFockSectorEquiv ((bosonFockSectorEquiv v n : BosonFock)) =
      lp.single 2 n (bosonFockSectorEquiv v n) := by
    ext m k; rw [bosonFockSectorEquiv_apply]
    by_cases hmn : m = n
    · subst hmn; rw [lp.single_apply_self, sectorProj_eq_self_of_mem (bosonFockSectorEquiv v m).2]
    · rw [lp.single_apply_ne 2 n _ hmn, Submodule.coe_zero, lp.coeFn_zero, Pi.zero_apply,
        sectorProj_eq_zero_of_ne hmn (bosonFockSectorEquiv v n).2, lp.coeFn_zero, Pi.zero_apply]
  rw [← heq, bosonFockSectorEquiv.symm_apply_apply, bosonFockSectorEquiv_apply]

private lemma norm_half_pow_mul_le (n : ℕ) (z : ℂ) :
    ‖(1 / 2 : ℂ) ^ n * z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (pow_nonneg (by norm_num) _) (pow_le_one₀ (by norm_num) (by norm_num)))

private lemma memℓp_bosonHalfScale (v : BosonFock) :
    Memℓp (fun k : ℕ+ ↦ (1 / 2 : ℂ) ^ primeOmega k * v k) 2 := by
  apply memℓp_gen; simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ norm_half_pow_mul_le (primeOmega k) (v k)) (summable_lp_norm_sq v)

private def bosonHalfScale : BosonFock →L[ℂ] BosonFock :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨fun k : ℕ+ ↦ (1 / 2 : ℂ) ^ primeOmega k * v k, memℓp_bosonHalfScale v⟩
      map_add' := fun u v ↦ by
        ext k
        change (1 / 2 : ℂ) ^ primeOmega k * (u + v) k =
          (1 / 2 : ℂ) ^ primeOmega k * u k + (1 / 2 : ℂ) ^ primeOmega k * v k
        rw [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c v ↦ by
        ext k
        change (1 / 2 : ℂ) ^ primeOmega k * (c • v) k = c * ((1 / 2 : ℂ) ^ primeOmega k * v k)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }
    1 fun v ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (⟨fun k : ℕ+ ↦ (1 / 2 : ℂ) ^ primeOmega k * v k, memℓp_bosonHalfScale v⟩ : BosonFock)
      have h2 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
      change ‖(⟨fun k : ℕ+ ↦ (1 / 2 : ℂ) ^ primeOmega k * v k,
        memℓp_bosonHalfScale v⟩ : BosonFock)‖ ^ 2 ≤ ‖v‖ ^ 2
      rw [h1, h2]
      refine Summable.tsum_le_tsum (fun k ↦ norm_half_pow_mul_le (primeOmega k) (v k)) ?_
        (summable_lp_norm_sq v)
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (memℓp_bosonHalfScale v).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

private lemma norm_half_id_le :
    ‖(1 / 2 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : Nat.Primes ↦ ℂ) 2)‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  nlinarith [ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := lp (fun _ : Nat.Primes ↦ ℂ) 2)]

private def symHalfScale :
    SymmetricFock.SymFock (lp (fun _ : Nat.Primes ↦ ℂ) 2) →L[ℂ]
      SymmetricFock.SymFock (lp (fun _ : Nat.Primes ↦ ℂ) 2) :=
  SymmetricFock.secondQuantContraction _ norm_half_id_le

private lemma symHalfScale_apply
    (Ψ : SymmetricFock.SymFock (lp (fun _ : Nat.Primes ↦ ℂ) 2)) (n : ℕ) :
    symHalfScale Ψ n = (1 / 2 : ℂ) ^ n • Ψ n := by
  rw [symHalfScale, SymmetricFock.secondQuantContraction_apply]
  have hclm : SymmetricFock.symMap n
      ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : Nat.Primes ↦ ℂ) 2)) =
      (1 / 2 : ℂ) ^ n • ContinuousLinearMap.id ℂ _ := by
    refine SymmetricFock.ext_symSector_clm fun f ↦ ?_
    simp [SymmetricFock.symMap_symPow, SymmetricFock.symPow_smul]
  rw [hclm]; rfl

private lemma bosonFockSymFockEquiv_bosonHalfScale (v : BosonFock) :
    bosonFockSymFockEquiv (bosonHalfScale v) = symHalfScale (bosonFockSymFockEquiv v) := by
  let U := bosonFockSymFockEquiv.toLinearIsometry.toContinuousLinearMap
  have hclm : U.comp bosonHalfScale = symHalfScale.comp U := by
    refine ContinuousLinearMap.ext fun w ↦ closure_minimal (fun φ hφ ↦ ?_)
      (isClosed_eq (U.comp bosonHalfScale).continuous (symHalfScale.comp U).continuous)
      (dense_span_range_bosonExpVec w)
    refine Submodule.span_induction (by
      rintro _ ⟨f, rfl⟩
      have hb : bosonHalfScale (bosonExpVec f) = bosonExpVec ((1 / 2 : ℂ) • f) := by
        ext k; change (1 / 2 : ℂ) ^ primeOmega k * bosonExpVec f k = _
        rw [bosonExpVec_apply, bosonExpVec_apply, primeOmega_eq_sum_primeExp,
          ← Finset.prod_pow_eq_pow_sum, mul_div_assoc', ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_pow]
      change U (bosonHalfScale (bosonExpVec f)) = symHalfScale (U (bosonExpVec f))
      change bosonFockSymFockEquiv (bosonHalfScale (bosonExpVec f)) =
        symHalfScale (bosonFockSymFockEquiv (bosonExpVec f))
      rw [hb, bosonFockSymFockEquiv_bosonExpVec, bosonFockSymFockEquiv_bosonExpVec, symHalfScale,
        SymmetricFock.secondQuantContraction_expVec]; rfl)
      (by simp)
      (fun x y _ _ hx hy ↦ by
        change U (bosonHalfScale (x + y)) = symHalfScale (U (x + y))
        change U (bosonHalfScale x) = symHalfScale (U x) at hx
        change U (bosonHalfScale y) = symHalfScale (U y) at hy
        rw [map_add, map_add, map_add, map_add, hx, hy])
      (fun c x _ hx ↦ by
        change U (bosonHalfScale (c • x)) = symHalfScale (U (c • x))
        change U (bosonHalfScale x) = symHalfScale (U x) at hx
        rw [map_smul, map_smul, map_smul, map_smul, hx]) hφ
  exact DFunLike.congr_fun hclm v

/-- Any vector in `particleSector n` maps under `bosonFockSymFockEquiv` to a vector vanishing
in every sector `m ≠ n`. -/
theorem bosonFockSymFockEquiv_apply_eq_zero_of_mem {n m : ℕ} (hmn : m ≠ n) {v : BosonFock}
    (hv : v ∈ particleSector n) : (bosonFockSymFockEquiv v) m = 0 := by
  have hbs : bosonHalfScale v = (1 / 2 : ℂ) ^ n • v := by
    ext k; change (1 / 2 : ℂ) ^ primeOmega k * v k = (1 / 2 : ℂ) ^ n * v k
    by_cases hk : primeOmega k = n
    · rw [hk]
    · rw [hv k hk, mul_zero, mul_zero]
  have hsym := congrArg (fun Ψ ↦ Ψ m) (bosonFockSymFockEquiv_bosonHalfScale v)
  rw [hbs, map_smul, lp.coeFn_smul, Pi.smul_apply, symHalfScale_apply] at hsym
  have hdiff : ((1 / 2 : ℂ) ^ n - (1 / 2 : ℂ) ^ m) • (bosonFockSymFockEquiv v) m = 0 := by
    rw [sub_smul, hsym, sub_self]
  have hne : (1 / 2 : ℂ) ^ n - (1 / 2 : ℂ) ^ m ≠ 0 := by
    intro h0
    have hnorm := congrArg norm (sub_eq_zero.mp h0)
    simp only [norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at hnorm
    exact hmn.symm ((pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).injective hnorm)
  exact (smul_eq_zero.mp hdiff).resolve_left hne

/-- Unitary intertwining of the sector projection $\Pi_n$ with symmetric-Fock sector inclusion. -/
theorem bosonFockSymFockEquiv_sectorProj (v : BosonFock) (n : ℕ) :
    bosonFockSymFockEquiv (sectorProj n v) =
      SymmetricFock.sectorIncl n ((bosonFockSymFockEquiv v) n) := by
  have hsum := ((hasSum_sectorProj v).mapL
    bosonFockSymFockEquiv.toLinearIsometry.toContinuousLinearMap).mapL (lp.evalCLM ℂ _ 2 n)
  have hdiag : (bosonFockSymFockEquiv (sectorProj n v)) n = (bosonFockSymFockEquiv v) n := by
    have hterm : ∀ m : ℕ,
        (lp.evalCLM ℂ _ 2 n)
          (bosonFockSymFockEquiv.toLinearIsometry.toContinuousLinearMap (sectorProj m v)) =
        if m = n then (bosonFockSymFockEquiv (sectorProj n v)) n else 0 :=
      fun m ↦ by
        change (bosonFockSymFockEquiv (sectorProj m v)) n = _
        split_ifs with hm
        · subst hm; rfl
        · exact bosonFockSymFockEquiv_apply_eq_zero_of_mem (Ne.symm hm)
            (sectorProj_mem_particleSector m v)
    exact (hsum.unique ((hasSum_ite_eq n _).congr_fun hterm)).symm
  ext m; by_cases hmn : m = n
  · subst hmn; rw [SymmetricFock.sectorIncl_apply_same, hdiag]
  · rw [SymmetricFock.sectorIncl_apply_of_ne hmn,
      bosonFockSymFockEquiv_apply_eq_zero_of_mem hmn (sectorProj_mem_particleSector n v)]

/-- Sector norm preservation `‖(bosonFockSymFockEquiv v) n‖ = ‖sectorProj n v‖`. -/
theorem norm_bosonFockSymFockEquiv_apply (v : BosonFock) (n : ℕ) :
    ‖(bosonFockSymFockEquiv v) n‖ = ‖sectorProj n v‖ := by
  rw [← bosonFockSymFockEquiv.norm_map, bosonFockSymFockEquiv_sectorProj,
    SymmetricFock.norm_sectorIncl]

/-- Characterization of `particleSector n` via `bosonFockSymFockEquiv`. -/
theorem mem_particleSector_iff_symFock (n : ℕ) (v : BosonFock) :
    v ∈ particleSector n ↔ ∀ m : ℕ, m ≠ n → (bosonFockSymFockEquiv v) m = 0 := by
  refine ⟨fun hv m hm ↦ bosonFockSymFockEquiv_apply_eq_zero_of_mem hm hv, fun h ↦ ?_⟩
  have hterm : ∀ m : ℕ, sectorProj m v = if m = n then sectorProj n v else 0 := fun m ↦ by
    split_ifs with hm
    · subst hm; rfl
    · rw [← norm_eq_zero, ← norm_bosonFockSymFockEquiv_apply, h m hm, norm_zero]
  rw [(hasSum_sectorProj v).unique ((hasSum_ite_eq n (sectorProj n v)).congr_fun hterm)]
  exact sectorProj_mem_particleSector n v

/-- Domain correspondence for $D(\hat{N}^{1/2})$ under `bosonFockSymFockEquiv`. -/
theorem mem_numberSqrtDomain_iff_symFock (v : BosonFock) :
    v ∈ numberSqrtDomain ↔
      bosonFockSymFockEquiv v ∈
        (SymmetricFock.numberOpSqrt (H := lp (fun _ : Nat.Primes ↦ ℂ) 2)).domain := by
  rw [mem_numberSqrtDomain_iff_summable_sectorProj, SymmetricFock.mem_numberOpSqrt_domain_iff]
  simp_rw [norm_bosonFockSymFockEquiv_apply]

/-- Domain correspondence for $D(\hat{N})$ under `bosonFockSymFockEquiv`. -/
theorem mem_totalNumberDomain_iff_symFock (v : BosonFock) :
    v ∈ totalNumberDomain ↔
      bosonFockSymFockEquiv v ∈
        (SymmetricFock.numberOp (H := lp (fun _ : Nat.Primes ↦ ℂ) 2)).domain := by
  rw [mem_totalNumberDomain_iff_summable_sectorProj, SymmetricFock.mem_numberOp_domain_iff]
  simp_rw [norm_bosonFockSymFockEquiv_apply]

/-- Every basis ket `ket k` belongs to `numberSqrtDomain`. -/
theorem ket_mem_numberSqrtDomain (k : ℕ+) : ket k ∈ numberSqrtDomain :=
  totalNumberDomain_le_numberSqrtDomain (ket_mem_totalNumberDomain k)

/-- Every $n$-particle sector `particleSector n` is contained in `numberSqrtDomain`. -/
theorem particleSector_le_numberSqrtDomain (n : ℕ) : particleSector n ≤ numberSqrtDomain :=
  fun v hv ↦ (mem_numberSqrtDomain_iff_summable_sectorProj v).mpr <|
    summable_of_ne_finset_zero (s := {n}) fun m hm ↦ by
      rw [Finset.mem_singleton] at hm
      rw [sectorProj_eq_zero_of_ne hm hv, norm_zero, zero_pow two_ne_zero, mul_zero]

/-- Unitary equivalence between `particleSector n` and the symmetric tensor sector
`SymmetricFock.SymSector (ℓ²(Primes, ℂ)) n`. -/
def particleSectorEquivSymSector (n : ℕ) :
    particleSector n ≃ₗᵢ[ℂ] SymmetricFock.SymSector (lp (fun _ : Nat.Primes ↦ ℂ) 2) n where
  toFun v := (bosonFockSymFockEquiv (v : BosonFock)) n
  invFun ψ := ⟨bosonFockSymFockEquiv.symm (SymmetricFock.sectorIncl n ψ),
    (mem_particleSector_iff_symFock n _).mpr fun m hm ↦ by
      rw [bosonFockSymFockEquiv.apply_symm_apply, SymmetricFock.sectorIncl_apply_of_ne hm]⟩
  map_add' u v := by simp [map_add]
  map_smul' c v := by simp [map_smul]
  left_inv v := Subtype.ext (by
    rw [← bosonFockSymFockEquiv.injective.eq_iff, bosonFockSymFockEquiv.apply_symm_apply,
      ← bosonFockSymFockEquiv_sectorProj, sectorProj_eq_self_of_mem v.2])
  right_inv ψ := by
    change (bosonFockSymFockEquiv (bosonFockSymFockEquiv.symm
      (SymmetricFock.sectorIncl n ψ))) n = ψ
    rw [bosonFockSymFockEquiv.apply_symm_apply, SymmetricFock.sectorIncl_apply_same]
  norm_map' v := by
    change ‖(bosonFockSymFockEquiv (v : BosonFock)) n‖ = ‖(v : BosonFock)‖
    rw [norm_bosonFockSymFockEquiv_apply, sectorProj_eq_self_of_mem v.2]

@[simp]
theorem particleSectorEquivSymSector_apply (n : ℕ) (v : particleSector n) :
    particleSectorEquivSymSector n v = (bosonFockSymFockEquiv (v : BosonFock)) n := by rfl

theorem coe_particleSectorEquivSymSector_symm (n : ℕ)
    (ψ : SymmetricFock.SymSector (lp (fun _ : Nat.Primes ↦ ℂ) 2) n) :
    ((particleSectorEquivSymSector n).symm ψ : BosonFock) =
      bosonFockSymFockEquiv.symm (SymmetricFock.sectorIncl n ψ) := by rfl

/-! ### Collective annihilation and creation operators -/

private def toSymNumberSqrt :
    numberSqrtDomain →ₗ[ℂ]
      (SymmetricFock.numberOpSqrt (H := lp (fun _ : Nat.Primes ↦ ℂ) 2)).domain where
  toFun v := ⟨bosonFockSymFockEquiv (v : BosonFock), (mem_numberSqrtDomain_iff_symFock v.1).mp v.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- General collective annihilation operator $\sum_p \overline{f(p)}\,\hat{a}_p$ on
`numberSqrtDomain`, transported from `SymmetricFock.annihilOp f`. -/
def collectiveAnnihilOf (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) : BosonFock →ₗ.[ℂ] BosonFock where
  domain := numberSqrtDomain
  toFun := (bosonFockSymFockEquiv.symm.toLinearMap.comp
    (SymmetricFock.annihilOpLinear f)).comp toSymNumberSqrt

/-- General collective creation operator $\sum_p f(p)\,\hat{a}_p^\dagger$ on
`numberSqrtDomain`, transported from `SymmetricFock.createOp f`. -/
def collectiveCreateOf (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) : BosonFock →ₗ.[ℂ] BosonFock where
  domain := numberSqrtDomain
  toFun := (bosonFockSymFockEquiv.symm.toLinearMap.comp
    (SymmetricFock.createOpLinear f)).comp toSymNumberSqrt

@[simp]
theorem collectiveAnnihilOf_domain (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    (collectiveAnnihilOf f).domain = numberSqrtDomain := by rfl

@[simp]
theorem collectiveCreateOf_domain (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    (collectiveCreateOf f).domain = numberSqrtDomain := by rfl

@[simp]
theorem collectiveCreateOf_add_collectiveAnnihilOf_domain (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    (collectiveCreateOf f + collectiveAnnihilOf f).domain = numberSqrtDomain := by
  rw [LinearPMap.add_domain, collectiveCreateOf_domain, collectiveAnnihilOf_domain, inf_idem]

@[simp]
theorem collectiveCreateOf_sub_collectiveAnnihilOf_domain (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    (collectiveCreateOf f - collectiveAnnihilOf f).domain = numberSqrtDomain := by
  rw [LinearPMap.sub_domain, collectiveCreateOf_domain, collectiveAnnihilOf_domain, inf_idem]

theorem collectiveAnnihilOf_apply (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) {v : BosonFock}
    (hv : v ∈ (collectiveAnnihilOf f).domain) :
    collectiveAnnihilOf f ⟨v, hv⟩ =
      bosonFockSymFockEquiv.symm (SymmetricFock.annihilOp f
        ⟨bosonFockSymFockEquiv v,
          (mem_numberSqrtDomain_iff_symFock v).mp (collectiveAnnihilOf_domain f ▸ hv)⟩) := by rfl

theorem collectiveCreateOf_apply (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) {v : BosonFock}
    (hv : v ∈ (collectiveCreateOf f).domain) :
    collectiveCreateOf f ⟨v, hv⟩ =
      bosonFockSymFockEquiv.symm (SymmetricFock.createOp f
        ⟨bosonFockSymFockEquiv v,
          (mem_numberSqrtDomain_iff_symFock v).mp (collectiveCreateOf_domain f ▸ hv)⟩) := by rfl

/-- Unitary intertwining `unitaryConj bosonFockSymFockEquiv (collectiveAnnihilOf f) = annihilOp f`.
-/
theorem unitaryConj_collectiveAnnihilOf (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    LinearPMap.unitaryConj bosonFockSymFockEquiv (collectiveAnnihilOf f) =
      SymmetricFock.annihilOp f := by
  refine LinearPMap.ext (by
    ext Ψ
    rw [LinearPMap.mem_unitaryConj_domain_iff, collectiveAnnihilOf_domain,
      mem_numberSqrtDomain_iff_symFock, bosonFockSymFockEquiv.apply_symm_apply,
      SymmetricFock.annihilOp_domain]) fun Ψ _ _ ↦ ?_
  rw [LinearPMap.unitaryConj_apply, collectiveAnnihilOf_apply,
    bosonFockSymFockEquiv.apply_symm_apply]
  congr 1; exact Subtype.ext (bosonFockSymFockEquiv.apply_symm_apply Ψ)

/-- Unitary intertwining `unitaryConj bosonFockSymFockEquiv (collectiveCreateOf f) = createOp f`.
-/
theorem unitaryConj_collectiveCreateOf (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    LinearPMap.unitaryConj bosonFockSymFockEquiv (collectiveCreateOf f) =
      SymmetricFock.createOp f := by
  refine LinearPMap.ext (by
    ext Ψ
    rw [LinearPMap.mem_unitaryConj_domain_iff, collectiveCreateOf_domain,
      mem_numberSqrtDomain_iff_symFock, bosonFockSymFockEquiv.apply_symm_apply,
      SymmetricFock.createOp_domain]) fun Ψ _ _ ↦ ?_
  rw [LinearPMap.unitaryConj_apply, collectiveCreateOf_apply,
    bosonFockSymFockEquiv.apply_symm_apply]
  congr 1; exact Subtype.ext (bosonFockSymFockEquiv.apply_symm_apply Ψ)

/-- Unitary intertwining for the symmetric sum `collectiveCreateOf f + collectiveAnnihilOf f`. -/
theorem unitaryConj_collectiveCreateOf_add_collectiveAnnihilOf
    (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    LinearPMap.unitaryConj bosonFockSymFockEquiv
        (collectiveCreateOf f + collectiveAnnihilOf f) =
      SymmetricFock.fieldOp f := by
  refine LinearPMap.ext (by
    ext Ψ
    rw [LinearPMap.mem_unitaryConj_domain_iff,
      collectiveCreateOf_add_collectiveAnnihilOf_domain, mem_numberSqrtDomain_iff_symFock,
      bosonFockSymFockEquiv.apply_symm_apply, SymmetricFock.fieldOp_domain]) fun Ψ _ h2 ↦ ?_
  rw [LinearPMap.unitaryConj_apply, LinearPMap.add_apply, collectiveCreateOf_apply,
    collectiveAnnihilOf_apply, map_add]
  erw [SymmetricFock.fieldOp_apply]
  congr 1 <;>
  · rw [bosonFockSymFockEquiv.apply_symm_apply]
    exact congrArg _ (Subtype.ext (bosonFockSymFockEquiv.apply_symm_apply Ψ))

/-- Unitary intertwining for the skew-symmetric difference
`collectiveCreateOf f - collectiveAnnihilOf f`. -/
theorem unitaryConj_collectiveCreateOf_sub_collectiveAnnihilOf
    (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    LinearPMap.unitaryConj bosonFockSymFockEquiv
        (collectiveCreateOf f - collectiveAnnihilOf f) =
      SymmetricFock.antiFieldOp f := by
  refine LinearPMap.ext (by
    ext Ψ
    rw [LinearPMap.mem_unitaryConj_domain_iff,
      collectiveCreateOf_sub_collectiveAnnihilOf_domain, mem_numberSqrtDomain_iff_symFock,
      bosonFockSymFockEquiv.apply_symm_apply, SymmetricFock.antiFieldOp_domain]) fun Ψ _ h2 ↦ ?_
  rw [LinearPMap.unitaryConj_apply, LinearPMap.sub_apply, collectiveCreateOf_apply,
    collectiveAnnihilOf_apply, map_sub]
  erw [SymmetricFock.antiFieldOp_apply]
  congr 1 <;>
  · rw [bosonFockSymFockEquiv.apply_symm_apply]
    exact congrArg _ (Subtype.ext (bosonFockSymFockEquiv.apply_symm_apply Ψ))

/-- Formal adjointness of `collectiveAnnihilOf f` and `collectiveCreateOf f`. -/
theorem isFormalAdjoint_collectiveAnnihilOf (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    (collectiveAnnihilOf f).IsFormalAdjoint (collectiveCreateOf f) := by
  rw [← LinearPMap.isFormalAdjoint_unitaryConj_iff (U := bosonFockSymFockEquiv),
    unitaryConj_collectiveAnnihilOf, unitaryConj_collectiveCreateOf]
  exact SymmetricFock.annihilOp_isFormalAdjoint_createOp f

/-- Formal adjointness of `collectiveCreateOf f` and `collectiveAnnihilOf f`. -/
theorem isFormalAdjoint_collectiveCreateOf (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    (collectiveCreateOf f).IsFormalAdjoint (collectiveAnnihilOf f) :=
  (isFormalAdjoint_collectiveAnnihilOf f).symm

private lemma bosonExpVec_mem_numberSqrtDomain (g : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    bosonExpVec g ∈ numberSqrtDomain := by
  rw [mem_numberSqrtDomain_iff_symFock, bosonFockSymFockEquiv_bosonExpVec]
  exact SymmetricFock.expVec_mem_numberOpSqrt_domain g

private lemma collectiveAnnihilOf_bosonExpVec (f g : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    collectiveAnnihilOf f
        ⟨bosonExpVec g, (collectiveAnnihilOf_domain f).symm ▸ bosonExpVec_mem_numberSqrtDomain g⟩ =
      ⟪f, g⟫_ℂ • bosonExpVec g := by
  rw [collectiveAnnihilOf_apply]
  have heq : (⟨bosonFockSymFockEquiv (bosonExpVec g),
      (SymmetricFock.annihilOp_domain f).symm ▸
        (mem_numberSqrtDomain_iff_symFock (bosonExpVec g)).mp
          (bosonExpVec_mem_numberSqrtDomain g)⟩ : (SymmetricFock.annihilOp f).domain) =
      ⟨SymmetricFock.expVec g, (SymmetricFock.annihilOp_domain f).symm ▸
        SymmetricFock.expVec_mem_numberOpSqrt_domain g⟩ :=
    Subtype.ext (bosonFockSymFockEquiv_bosonExpVec g)
  erw [heq, SymmetricFock.annihilOp_expVec]
  rw [map_smul, ← bosonFockSymFockEquiv_bosonExpVec g, bosonFockSymFockEquiv.symm_apply_apply]

private lemma annihilSite_bosonExpVec (p : Nat.Primes) (g : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    annihilSite p ⟨bosonExpVec g, numberSqrtDomain_le_siteDomain p
      (bosonExpVec_mem_numberSqrtDomain g)⟩ = g p • bosonExpVec g := by
  ext k; erw [annihilSite_apply]; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [bosonExpVec_apply, bosonExpVec_apply, ← pnatPrimeProd_def, ← pnatPrimeProd_def,
    mul_comm k (p : ℕ+), pnatPrimeProd_mul, pnatPrimeProd_prime, factWeight_mul_prime]
  have hsqrt : ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < primeExp p k + 1)).ne'
  have hfw : (factWeight k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factWeight_ne_zero k)
  push_cast; field_simp [hsqrt, hfw]

private def createKetFn (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (k l : ℕ+) : ℂ :=
  if h : (k : ℕ) ∣ (l : ℕ) ∧ ((l : ℕ) / (k : ℕ)).Prime then
    let p : Nat.Primes := ⟨(l : ℕ) / (k : ℕ), h.2⟩
    f p * ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ)
  else 0

private lemma createKetFn_mul_prime (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (k : ℕ+)
    (p : Nat.Primes) :
    createKetFn f k (k * (p : ℕ+)) =
      f p * ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
  have hdiv : ((k * (p : ℕ+) : ℕ+) : ℕ) / (k : ℕ) = (p : ℕ) :=
    Nat.mul_div_cancel_left (p : ℕ) k.pos
  have hcond : (k : ℕ) ∣ ((k * (p : ℕ+) : ℕ+) : ℕ) ∧
      (((k * (p : ℕ+) : ℕ+) : ℕ) / (k : ℕ)).Prime :=
    ⟨⟨(p : ℕ), rfl⟩, hdiv ▸ p.prop⟩
  rw [createKetFn, dite_eq_left hcond]
  have hp : (⟨((k * (p : ℕ+) : ℕ+) : ℕ) / (k : ℕ), hcond.2⟩ : Nat.Primes) = p :=
    Subtype.ext hdiv
  rw [hp]

private lemma createKetFn_eq_zero (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (k : ℕ+) {l : ℕ+}
    (hl : ∀ p : Nat.Primes, k * (p : ℕ+) ≠ l) : createKetFn f k l = 0 := by
  refine dite_eq_right ?_
  rintro ⟨⟨m, hm⟩, hprime⟩
  have hdiv : (l : ℕ) / (k : ℕ) = m := by rw [hm, Nat.mul_div_cancel_left m k.pos]
  exact hl ⟨m, hdiv ▸ hprime⟩ (PNat.coe_injective hm.symm)

private lemma memℓp_createKetFn (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (k : ℕ+) :
    Memℓp (createKetFn f k) 2 := by
  apply memℓp_gen; simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  let φ : Nat.Primes ↪ ℕ+ :=
    ⟨fun p ↦ k * (p : ℕ+), fun _ _ h ↦ Subtype.ext (congrArg PNat.val (mul_left_cancel h))⟩
  have hsupp : ∀ l : ℕ+, l ∉ Set.range φ → ‖createKetFn f k l‖ ^ 2 = 0 := fun l hl ↦ by
    rw [createKetFn_eq_zero f k (fun p hp ↦ hl ⟨p, hp⟩), norm_zero, zero_pow two_ne_zero]
  rw [← φ.injective.summable_iff hsupp]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun p ↦ ?_)
    ((summable_lp_norm_sq f).mul_left ((primeOmega k + 1 : ℕ) : ℝ))
  change ‖createKetFn f k (k * (p : ℕ+))‖ ^ 2 ≤ _
  rw [createKetFn_mul_prime, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.add_le_add_right (primeExp_le_primeOmega p k) 1) (sq_nonneg _)

/-- Prime-sum expansion of `collectiveCreateOf f` on any basis ket `ket k`. -/
theorem hasSum_collectiveCreateOf_ket (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (k : ℕ+) :
    HasSum (fun p : Nat.Primes ↦ f p • createSite p ⟨ket k, ket_mem_siteDomain p k⟩)
      (collectiveCreateOf f
        ⟨ket k, (collectiveCreateOf_domain f).symm ▸ ket_mem_numberSqrtDomain k⟩) := by
  let φ : Nat.Primes ↪ ℕ+ :=
    ⟨fun p ↦ k * (p : ℕ+), fun _ _ h ↦ Subtype.ext (congrArg PNat.val (mul_left_cancel h))⟩
  let w : BosonFock := ⟨createKetFn f k, memℓp_createKetFn f k⟩
  have hsum_w : HasSum (fun p : Nat.Primes ↦ f p • createSite p ⟨ket k, ket_mem_siteDomain p k⟩)
      w := by
    have h0 : ∀ l ∉ Set.range φ, w l • ket l = 0 := fun l hl ↦ by
      change createKetFn f k l • ket l = 0
      rw [createKetFn_eq_zero f k (fun p hp ↦ hl ⟨p, hp⟩), zero_smul]
    refine ((φ.injective.hasSum_iff h0).mpr (hasSum_ket_repr w)).congr_fun fun p ↦ ?_
    have hwp : w (φ p) = f p * ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) :=
      createKetFn_mul_prime f k p
    dsimp only [Function.comp_def]
    rw [createSite_ket, smul_smul, hwp]; rfl
  have heq_w : w = collectiveCreateOf f
      ⟨ket k, (collectiveCreateOf_domain f).symm ▸ ket_mem_numberSqrtDomain k⟩ := by
    rw [← sub_eq_zero]
    have horth : w - collectiveCreateOf f
        ⟨ket k, (collectiveCreateOf_domain f).symm ▸ ket_mem_numberSqrtDomain k⟩ ∈
        (Submodule.span ℂ (Set.range bosonExpVec))ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      refine Submodule.span_induction (by
        rintro _ ⟨g, rfl⟩
        have hinner_w : ⟪bosonExpVec g, w⟫_ℂ = ⟪g, f⟫_ℂ * star (bosonExpVec g k) := by
          have hs := hsum_w.mapL (innerSL ℂ (bosonExpVec g))
          refine hs.unique (((lp.hasSum_inner (𝕜 := ℂ) g f).mul_right
            (star (bosonExpVec g k))).congr_fun fun p ↦ ?_)
          have hadj : ⟪(annihilSite p ⟨bosonExpVec g,
              numberSqrtDomain_le_siteDomain p (bosonExpVec_mem_numberSqrtDomain g)⟩ : BosonFock),
                ket k⟫_ℂ =
              ⟪bosonExpVec g, (createSite p ⟨ket k, ket_mem_siteDomain p k⟩ : BosonFock)⟫_ℂ :=
            inner_annihilSite_eq_inner_createSite p
              ⟨bosonExpVec g, numberSqrtDomain_le_siteDomain p (bosonExpVec_mem_numberSqrtDomain g)⟩
              ⟨ket k, ket_mem_siteDomain p k⟩
          change ⟪bosonExpVec g, f p • createSite p ⟨ket k, ket_mem_siteDomain p k⟩⟫_ℂ =
            ⟪g p, f p⟫_ℂ * star (bosonExpVec g k)
          rw [RCLike.inner_apply, starRingEnd_apply, inner_smul_right, ← hadj,
            annihilSite_bosonExpVec, inner_smul_left, inner_ket_right, starRingEnd_apply]; ring
        have hinner_c : ⟪bosonExpVec g, collectiveCreateOf f
            ⟨ket k, (collectiveCreateOf_domain f).symm ▸ ket_mem_numberSqrtDomain k⟩⟫_ℂ =
            ⟪g, f⟫_ℂ * star (bosonExpVec g k) := by
          have hbg : bosonExpVec g ∈ (collectiveAnnihilOf f).domain :=
            (collectiveAnnihilOf_domain f).symm ▸ bosonExpVec_mem_numberSqrtDomain g
          have hkk : ket k ∈ (collectiveCreateOf f).domain :=
            (collectiveCreateOf_domain f).symm ▸ ket_mem_numberSqrtDomain k
          have hadj : ⟪(collectiveAnnihilOf f ⟨bosonExpVec g, hbg⟩ : BosonFock), ket k⟫_ℂ =
              ⟪bosonExpVec g, (collectiveCreateOf f ⟨ket k, hkk⟩ : BosonFock)⟫_ℂ :=
            isFormalAdjoint_collectiveAnnihilOf f ⟨bosonExpVec g, hbg⟩ ⟨ket k, hkk⟩
          rw [← hadj, collectiveAnnihilOf_bosonExpVec, inner_smul_left, inner_ket_right,
            starRingEnd_apply, ← inner_conj_symm f g]; simp
        rw [inner_sub_right, hinner_w, hinner_c, sub_self])
        (by simp) (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
    have hbot : (Submodule.span ℂ (Set.range bosonExpVec))ᗮ = ⊥ :=
      Submodule.topologicalClosure_eq_top_iff.mp
        (Submodule.dense_iff_topologicalClosure_eq_top.mp dense_span_range_bosonExpVec)
    exact (Submodule.mem_bot ℂ).mp (hbot ▸ horth)
  rwa [← heq_w]

/-- Finite prime-factor expansion of `collectiveAnnihilOf f` on `ket l`. -/
theorem collectiveAnnihilOf_ket (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (l : ℕ+) :
    collectiveAnnihilOf f
        ⟨ket l, (collectiveAnnihilOf_domain f).symm ▸ ket_mem_numberSqrtDomain l⟩ =
      ∑ p ∈ primeFactorFinset l,
        star (f p) • annihilSite p ⟨ket l, ket_mem_siteDomain p l⟩ := by
  ext m; apply star_injective
  have hl : ket l ∈ (collectiveAnnihilOf f).domain :=
    (collectiveAnnihilOf_domain f).symm ▸ ket_mem_numberSqrtDomain l
  have hm : ket m ∈ (collectiveCreateOf f).domain :=
    (collectiveCreateOf_domain f).symm ▸ ket_mem_numberSqrtDomain m
  have hadj_col : ⟪(collectiveAnnihilOf f ⟨ket l, hl⟩ : BosonFock), ket m⟫_ℂ =
      ⟪ket l, (collectiveCreateOf f ⟨ket m, hm⟩ : BosonFock)⟫_ℂ :=
    isFormalAdjoint_collectiveAnnihilOf f ⟨ket l, hl⟩ ⟨ket m, hm⟩
  rw [← inner_ket_right m, ← inner_ket_right m, hadj_col, sum_inner]
  have hsum := (hasSum_collectiveCreateOf_ket f m).mapL (innerSL ℂ (ket l))
  have hterm : ∀ p ∈ primeFactorFinset l,
      ⟪star (f p) • annihilSite p ⟨ket l, ket_mem_siteDomain p l⟩, ket m⟫_ℂ =
        ⟪ket l, f p • createSite p ⟨ket m, ket_mem_siteDomain p m⟩⟫_ℂ := fun p _ ↦ by
    have hadj : ⟪(annihilSite p ⟨ket l, ket_mem_siteDomain p l⟩ : BosonFock), ket m⟫_ℂ =
        ⟪ket l, (createSite p ⟨ket m, ket_mem_siteDomain p m⟩ : BosonFock)⟫_ℂ :=
      inner_annihilSite_eq_inner_createSite p
        ⟨ket l, ket_mem_siteDomain p l⟩ ⟨ket m, ket_mem_siteDomain p m⟩
    rw [inner_smul_left, starRingEnd_apply, star_star, inner_smul_right, hadj]
  have h0 : ∀ p ∉ primeFactorFinset l,
      ⟪ket l, f p • createSite p ⟨ket m, ket_mem_siteDomain p m⟩⟫_ℂ = 0 := fun p hp ↦ by
    rw [createSite_ket, smul_smul, inner_smul_right, inner_ket_ket]
    split_ifs with h
    · exact False.elim (hp (mem_primeFactorFinset_iff.mpr ⟨m, h.trans (mul_comm _ _)⟩))
    · simp
  have hsum_eq : HasSum (fun p : Nat.Primes ↦
      ⟪ket l, f p • createSite p ⟨ket m, ket_mem_siteDomain p m⟩⟫_ℂ)
      (∑ p ∈ primeFactorFinset l,
        ⟪ket l, f p • createSite p ⟨ket m, ket_mem_siteDomain p m⟩⟫_ℂ) :=
    hasSum_sum_of_ne_finset_zero (s := primeFactorFinset l) h0
  rw [Finset.sum_congr rfl hterm]
  exact hsum.unique hsum_eq

/-- Explicit coordinate action `\label{Av}` of `collectiveCreateOf f` on `numberSqrtDomain`:
$(C_f^\dagger v)_l = \sum_{p \mid l} f(p)\,\sqrt{a_p(l)}\,v_{l/p}$. -/
theorem collectiveCreateOf_coord (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) {v : BosonFock}
    (hv : v ∈ numberSqrtDomain) (l : ℕ+) :
    collectiveCreateOf f ⟨v, (collectiveCreateOf_domain f).symm ▸ hv⟩ l =
      ∑ p ∈ primeFactorFinset l,
        f p * ((Real.sqrt (primeExp p l : ℝ) : ℝ) : ℂ) * v (PNat.divExact l p) := by
  have hl : ket l ∈ (collectiveAnnihilOf f).domain :=
    (collectiveAnnihilOf_domain f).symm ▸ ket_mem_numberSqrtDomain l
  have hv' : v ∈ (collectiveCreateOf f).domain := (collectiveCreateOf_domain f).symm ▸ hv
  have hadj : ⟪(collectiveAnnihilOf f ⟨ket l, hl⟩ : BosonFock), v⟫_ℂ =
      ⟪ket l, (collectiveCreateOf f ⟨v, hv'⟩ : BosonFock)⟫_ℂ :=
    isFormalAdjoint_collectiveAnnihilOf f ⟨ket l, hl⟩ ⟨v, hv'⟩
  rw [← inner_ket_left l, ← hadj, collectiveAnnihilOf_ket, sum_inner]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [annihilSite_ket, dite_eq_left (mem_primeFactorFinset_iff.mp hp), smul_smul,
    inner_smul_left, inner_ket_left, starRingEnd_apply, star_mul, star_star, Complex.star_def,
    Complex.conj_ofReal]; ring

/-- Coordinatewise prime-series formula for `collectiveAnnihilOf f` on `numberSqrtDomain`. -/
theorem hasSum_collectiveAnnihilOf_coord (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) {v : BosonFock}
    (hv : v ∈ numberSqrtDomain) (k : ℕ+) :
    HasSum (fun p : Nat.Primes ↦
      star (f p) * ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * v (k * (p : ℕ+)))
      (collectiveAnnihilOf f ⟨v, (collectiveAnnihilOf_domain f).symm ▸ hv⟩ k) := by
  have hk : ket k ∈ (collectiveCreateOf f).domain :=
    (collectiveCreateOf_domain f).symm ▸ ket_mem_numberSqrtDomain k
  have hv' : v ∈ (collectiveAnnihilOf f).domain := (collectiveAnnihilOf_domain f).symm ▸ hv
  have hadj : ⟪(collectiveCreateOf f ⟨ket k, hk⟩ : BosonFock), v⟫_ℂ =
      ⟪ket k, (collectiveAnnihilOf f ⟨v, hv'⟩ : BosonFock)⟫_ℂ :=
    isFormalAdjoint_collectiveCreateOf f ⟨ket k, hk⟩ ⟨v, hv'⟩
  have hsum := Complex.conjCLE.toContinuousLinearMap.hasSum
    ((hasSum_collectiveCreateOf_ket f k).mapL (innerSL ℂ v))
  have hsum' : HasSum (fun p : Nat.Primes ↦
      star (f p) * ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * v (k * (p : ℕ+)))
      ⟪collectiveCreateOf f ⟨ket k, hk⟩, v⟫_ℂ := by
    rw [← inner_conj_symm _ v]
    refine hsum.congr_fun fun p ↦ ?_
    symm; change star ⟪v, f p • createSite p ⟨ket k, ket_mem_siteDomain p k⟩⟫_ℂ = _
    rw [← starRingEnd_apply, inner_conj_symm, createSite_ket, smul_smul, inner_smul_left,
      inner_ket_left, starRingEnd_apply, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
  rwa [← inner_ket_left k, ← hadj]

/-! ### Unweighted ($C_s, C_s^\dagger$) and weighted ($C_{s,z}, C_{s,z}^\dagger$) definitions -/

private lemma star_prime_cpow_neg (p : Nat.Primes) (s : ℂ) :
    star ((p : ℂ) ^ (-s)) = (p : ℂ) ^ (-star s) := by
  have harg : ((p : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]; exact Real.pi_ne_zero.symm
  symm
  rw [Complex.star_def, ← Complex.ofReal_natCast, ← map_neg, Complex.cpow_conj _ _ harg,
    Complex.conj_ofReal]

/-- Conjugated prime-site amplitude $(p^{-s^*})_p \in \ell^2(\mathrm{Primes}, \mathbb{C})$
for $\mathrm{Re}(s) > 1/2$. -/
def ampConj (s : ℂ) (hs : 1 / 2 < s.re) : lp (fun _ : Nat.Primes ↦ ℂ) 2 :=
  primeAmpLp (star s) (by simpa using hs)

@[simp]
theorem ampConj_apply (s : ℂ) (hs : 1 / 2 < s.re) (p : Nat.Primes) :
    ampConj s hs p = (p : ℂ) ^ (-star s) := by
  rw [ampConj, primeAmpLp_apply]

theorem star_ampConj_apply (s : ℂ) (hs : 1 / 2 < s.re) (p : Nat.Primes) :
    star (ampConj s hs p) = (p : ℂ) ^ (-s) := by
  rw [ampConj_apply, star_prime_cpow_neg, star_star]

/-- Squared $\ell^2$-norm $\|p^{-s^*}\|_2^2 = P_1(2\mathrm{Re}(s))$. -/
theorem norm_sq_ampConj {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖ampConj s hs‖ ^ 2 = Real.primeZeta (2 * s.re) := by
  simpa [ampConj] using norm_sq_primeAmpLp (s := star s) (by simpa using hs)

/-- Norm $\|p^{-s^*}\|_2 = \sqrt{P_1(2\mathrm{Re}(s))}$. -/
theorem norm_ampConj {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖ampConj s hs‖ = Real.sqrt (Real.primeZeta (2 * s.re)) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_ampConj hs]

/-- Collective annihilation operator $C_s = \sum_p p^{-s}\hat{a}_p$
on `numberSqrtDomain`. -/
def collectiveAnnihil (s : ℂ) (hs : 1 / 2 < s.re) : BosonFock →ₗ.[ℂ] BosonFock :=
  collectiveAnnihilOf (ampConj s hs)

/-- Collective creation operator $C_s^\dagger = \sum_p p^{-s^*}\hat{a}_p^\dagger$ on
`numberSqrtDomain`. -/
def collectiveCreate (s : ℂ) (hs : 1 / 2 < s.re) : BosonFock →ₗ.[ℂ] BosonFock :=
  collectiveCreateOf (ampConj s hs)

theorem collectiveAnnihil_def (s : ℂ) (hs : 1 / 2 < s.re) :
    collectiveAnnihil s hs = collectiveAnnihilOf (ampConj s hs) := by rfl

theorem collectiveCreate_def (s : ℂ) (hs : 1 / 2 < s.re) :
    collectiveCreate s hs = collectiveCreateOf (ampConj s hs) := by rfl

@[simp]
theorem collectiveAnnihil_domain (s : ℂ) (hs : 1 / 2 < s.re) :
    (collectiveAnnihil s hs).domain = numberSqrtDomain := by rfl

@[simp]
theorem collectiveCreate_domain (s : ℂ) (hs : 1 / 2 < s.re) :
    (collectiveCreate s hs).domain = numberSqrtDomain := by rfl

@[simp]
theorem collectiveCreate_add_collectiveAnnihil_domain (s : ℂ) (hs : 1 / 2 < s.re) :
    (collectiveCreate s hs + collectiveAnnihil s hs).domain = numberSqrtDomain := by
  rw [LinearPMap.add_domain, collectiveCreate_domain, collectiveAnnihil_domain, inf_idem]

@[simp]
theorem collectiveCreate_sub_collectiveAnnihil_domain (s : ℂ) (hs : 1 / 2 < s.re) :
    (collectiveCreate s hs - collectiveAnnihil s hs).domain = numberSqrtDomain := by
  rw [LinearPMap.sub_domain, collectiveCreate_domain, collectiveAnnihil_domain, inf_idem]

theorem unitaryConj_collectiveAnnihil (s : ℂ) (hs : 1 / 2 < s.re) :
    LinearPMap.unitaryConj bosonFockSymFockEquiv (collectiveAnnihil s hs) =
      SymmetricFock.annihilOp (ampConj s hs) :=
  unitaryConj_collectiveAnnihilOf (ampConj s hs)

theorem unitaryConj_collectiveCreate (s : ℂ) (hs : 1 / 2 < s.re) :
    LinearPMap.unitaryConj bosonFockSymFockEquiv (collectiveCreate s hs) =
      SymmetricFock.createOp (ampConj s hs) :=
  unitaryConj_collectiveCreateOf (ampConj s hs)

theorem unitaryConj_collectiveCreate_add_collectiveAnnihil (s : ℂ) (hs : 1 / 2 < s.re) :
    LinearPMap.unitaryConj bosonFockSymFockEquiv (collectiveCreate s hs + collectiveAnnihil s hs) =
      SymmetricFock.fieldOp (ampConj s hs) :=
  unitaryConj_collectiveCreateOf_add_collectiveAnnihilOf (ampConj s hs)

theorem unitaryConj_collectiveCreate_sub_collectiveAnnihil (s : ℂ) (hs : 1 / 2 < s.re) :
    LinearPMap.unitaryConj bosonFockSymFockEquiv (collectiveCreate s hs - collectiveAnnihil s hs) =
      SymmetricFock.antiFieldOp (ampConj s hs) :=
  unitaryConj_collectiveCreateOf_sub_collectiveAnnihilOf (ampConj s hs)

/-- Prime-sum action of $C_s^\dagger$ on a basis ket $|k\rangle$. -/
theorem hasSum_collectiveCreate_ket {s : ℂ} (hs : 1 / 2 < s.re) (k : ℕ+) :
    HasSum (fun p : Nat.Primes ↦
      (p : ℂ) ^ (-star s) • createSite p ⟨ket k, ket_mem_siteDomain p k⟩)
      (collectiveCreate s hs
        ⟨ket k, (collectiveCreate_domain s hs).symm ▸ ket_mem_numberSqrtDomain k⟩) := by
  change HasSum _ (collectiveCreateOf (ampConj s hs)
    ⟨ket k, (collectiveCreateOf_domain _).symm ▸ ket_mem_numberSqrtDomain k⟩)
  simpa only [ampConj_apply] using hasSum_collectiveCreateOf_ket (ampConj s hs) k

/-- Finite prime-factor action of $C_s$ on a basis ket $|k\rangle$. -/
theorem collectiveAnnihil_ket {s : ℂ} (hs : 1 / 2 < s.re) (k : ℕ+) :
    collectiveAnnihil s hs
        ⟨ket k, (collectiveAnnihil_domain s hs).symm ▸ ket_mem_numberSqrtDomain k⟩ =
      ∑ p ∈ primeFactorFinset k,
        (p : ℂ) ^ (-s) • annihilSite p ⟨ket k, ket_mem_siteDomain p k⟩ := by
  change collectiveAnnihilOf (ampConj s hs)
      ⟨ket k, (collectiveAnnihilOf_domain _).symm ▸ ket_mem_numberSqrtDomain k⟩ = _
  rw [collectiveAnnihilOf_ket]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [star_ampConj_apply]

/-- Explicit coordinate formula `\label{Av}` for $C_s^\dagger v$ on `numberSqrtDomain`. -/
theorem collectiveCreate_coord {s : ℂ} (hs : 1 / 2 < s.re) {v : BosonFock}
    (hv : v ∈ numberSqrtDomain) (l : ℕ+) :
    collectiveCreate s hs ⟨v, (collectiveCreate_domain s hs).symm ▸ hv⟩ l =
      ∑ p ∈ primeFactorFinset l,
        (p : ℂ) ^ (-star s) * ((Real.sqrt (primeExp p l : ℝ) : ℝ) : ℂ) *
          v (PNat.divExact l p) := by
  change collectiveCreateOf (ampConj s hs) ⟨v, (collectiveCreateOf_domain _).symm ▸ hv⟩ l = _
  simpa only [ampConj_apply] using collectiveCreateOf_coord (ampConj s hs) hv l

end Papers.arxiv_2412_05991

end
