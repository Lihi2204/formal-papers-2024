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

public import Papers.arxiv_2412_05991.CollectiveOperators

/-!
# Weighted Collective Operators and Sector Bounds

Formalizes the weighted collective operators $C_{s, z}, C_{s, z}^\dagger$ and Theorem 2 of
`arXiv:2412.05991v1` (Section 3, lines 383–517 and Subsection 6.3, lines 994–1010) under standard
Lean axioms:

* Weighted prime-site amplitude `weightedPrimeAmpLp` and operators `weightedCollectiveAnnihil`,
  `weightedCollectiveCreate`.
* Bounded sector restrictions `collectiveCreateOfSector`, `collectiveAnnihilOfSector`,
  `collectiveCreateSector`, `collectiveAnnihilSector`, `weightedCollectiveCreateSector`, and
  `weightedCollectiveAnnihilSector`.
* Exact sector norms $\sqrt{n + 1}\,\|f\|$, $P_2(\sigma)$ upper bounds for $\mathrm{Re}(s) > 1$,
  mutual sector adjointness, and closability.
-/

public section

noncomputable section

open Complex Filter Finset PaperLib Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2412_05991

private lemma star_prime_cpow_neg' (p : Nat.Primes) (s : ℂ) :
    star ((p : ℂ) ^ (-s)) = (p : ℂ) ^ (-star s) := by
  have harg : ((p : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]; exact Real.pi_ne_zero.symm
  symm
  rw [Complex.star_def, ← Complex.ofReal_natCast, ← map_neg, Complex.cpow_conj _ _ harg,
    Complex.conj_ofReal]

/-- Weighted prime-site amplitude $(p^{-s^*} z_p^*)_p \in \ell^2(\mathrm{Primes}, \mathbb{C})$. -/
def weightedPrimeAmpLp (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) :
    lp (fun _ : Nat.Primes ↦ ℂ) 2 :=
  ⟨fun p : Nat.Primes ↦ (p : ℂ) ^ (-star s) * star (z p), memℓp_gen <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine hz.congr fun p ↦ ?_
    have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    rw [norm_mul, norm_star, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp,
      Complex.neg_re, Complex.star_def, Complex.conj_re, mul_pow,
      ← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul hp.le]; ring_nf⟩

@[simp]
theorem weightedPrimeAmpLp_apply (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2))
    (p : Nat.Primes) :
    weightedPrimeAmpLp s z hz p = (p : ℂ) ^ (-star s) * star (z p) := by rfl

theorem star_weightedPrimeAmpLp_apply (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2))
    (p : Nat.Primes) :
    star (weightedPrimeAmpLp s z hz p) = (p : ℂ) ^ (-s) * z p := by
  rw [weightedPrimeAmpLp_apply, star_mul, star_prime_cpow_neg', star_star, star_star, mul_comm]

theorem norm_sq_weightedPrimeAmpLp (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) :
    ‖weightedPrimeAmpLp s z hz‖ ^ 2 = ∑' p : Nat.Primes, (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (weightedPrimeAmpLp s z hz)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h; rw [h]; refine tsum_congr fun p ↦ ?_
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
  rw [weightedPrimeAmpLp_apply, norm_mul, norm_star, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re, Complex.star_def, Complex.conj_re,
    mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul hp.le]; ring_nf

theorem weightedPrimeAmpLp_const_one {s : ℂ} (hs : 1 / 2 < s.re)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖(1 : ℂ)‖ ^ 2)) :
    weightedPrimeAmpLp s (fun _ ↦ 1) hz = ampConj s hs := by ext p; simp

/-- Weighted collective annihilation operator $C_{s, z} = \sum_p p^{-s} z_p \hat{a}_p$. -/
def weightedCollectiveAnnihil (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) :
    BosonFock →ₗ.[ℂ] BosonFock :=
  collectiveAnnihilOf (weightedPrimeAmpLp s z hz)

/-- Weighted collective creation operator
$C_{s, z}^\dagger = \sum_p p^{-s^*} z_p^* \hat{a}_p^\dagger$. -/
def weightedCollectiveCreate (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) :
    BosonFock →ₗ.[ℂ] BosonFock :=
  collectiveCreateOf (weightedPrimeAmpLp s z hz)

theorem weightedCollectiveAnnihil_def (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) :
    weightedCollectiveAnnihil s z hz = collectiveAnnihilOf (weightedPrimeAmpLp s z hz) := by rfl

theorem weightedCollectiveCreate_def (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) :
    weightedCollectiveCreate s z hz = collectiveCreateOf (weightedPrimeAmpLp s z hz) := by rfl

@[simp]
theorem weightedCollectiveAnnihil_domain (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) :
    (weightedCollectiveAnnihil s z hz).domain = numberSqrtDomain := by
  rw [weightedCollectiveAnnihil_def, collectiveAnnihilOf_domain]

@[simp]
theorem weightedCollectiveCreate_domain (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) :
    (weightedCollectiveCreate s z hz).domain = numberSqrtDomain := by
  rw [weightedCollectiveCreate_def, collectiveCreateOf_domain]

theorem weightedCollectiveAnnihil_const_one {s : ℂ} (hs : 1 / 2 < s.re)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖(1 : ℂ)‖ ^ 2)) :
    weightedCollectiveAnnihil s (fun _ ↦ 1) hz = collectiveAnnihil s hs := by
  rw [weightedCollectiveAnnihil_def, weightedPrimeAmpLp_const_one hs hz, ← collectiveAnnihil_def]

theorem weightedCollectiveCreate_const_one {s : ℂ} (hs : 1 / 2 < s.re)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖(1 : ℂ)‖ ^ 2)) :
    weightedCollectiveCreate s (fun _ ↦ 1) hz = collectiveCreate s hs := by
  rw [weightedCollectiveCreate_def, weightedPrimeAmpLp_const_one hs hz, ← collectiveCreate_def]

theorem unitaryConj_weightedCollectiveAnnihil (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) :
    LinearPMap.unitaryConj bosonFockSymFockEquiv (weightedCollectiveAnnihil s z hz) =
      SymmetricFock.annihilOp (weightedPrimeAmpLp s z hz) :=
  unitaryConj_collectiveAnnihilOf (weightedPrimeAmpLp s z hz)

theorem unitaryConj_weightedCollectiveCreate (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) :
    LinearPMap.unitaryConj bosonFockSymFockEquiv (weightedCollectiveCreate s z hz) =
      SymmetricFock.createOp (weightedPrimeAmpLp s z hz) :=
  unitaryConj_collectiveCreateOf (weightedPrimeAmpLp s z hz)

theorem unitaryConj_weightedCollectiveCreate_sub_weightedCollectiveAnnihil (s : ℂ)
    (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) :
    LinearPMap.unitaryConj bosonFockSymFockEquiv
        (weightedCollectiveCreate s z hz - weightedCollectiveAnnihil s z hz) =
      SymmetricFock.antiFieldOp (weightedPrimeAmpLp s z hz) :=
  unitaryConj_collectiveCreateOf_sub_collectiveAnnihilOf (weightedPrimeAmpLp s z hz)

/-! ### Theorem 2: sector operators, norms, adjointness, closability -/

/-- Bounded sector restriction $C_f^\dagger(n) : \mathbb{H}^{\odot n} \to_L \mathbb{H}^{\odot n+1}$.
-/
def collectiveCreateOfSector (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (n : ℕ) :
    particleSector n →L[ℂ] particleSector (n + 1) :=
  ((particleSectorEquivSymSector (n + 1)).symm.toLinearIsometry.toContinuousLinearMap.comp
    (SymmetricFock.createSector n f)).comp
    (particleSectorEquivSymSector n).toLinearIsometry.toContinuousLinearMap

/-- Bounded sector restriction $C_f(n) : \mathbb{H}^{\odot n+1} \to_L \mathbb{H}^{\odot n}$. -/
def collectiveAnnihilOfSector (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (n : ℕ) :
    particleSector (n + 1) →L[ℂ] particleSector n :=
  ((particleSectorEquivSymSector n).symm.toLinearIsometry.toContinuousLinearMap.comp
    (SymmetricFock.annihilSector n f)).comp
    (particleSectorEquivSymSector (n + 1)).toLinearIsometry.toContinuousLinearMap

theorem coe_collectiveCreateOfSector (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (n : ℕ)
    (v : particleSector n) :
    (collectiveCreateOfSector f n v : BosonFock) = collectiveCreateOf f
      ⟨(v : BosonFock),
        (collectiveCreateOf_domain f).symm ▸ particleSector_le_numberSqrtDomain n v.2⟩ := by
  apply bosonFockSymFockEquiv.injective
  rw [collectiveCreateOf_apply, bosonFockSymFockEquiv.apply_symm_apply]
  change bosonFockSymFockEquiv ((particleSectorEquivSymSector (n + 1)).symm
    (SymmetricFock.createSector n f (particleSectorEquivSymSector n v))) = _
  rw [coe_particleSectorEquivSymSector_symm, bosonFockSymFockEquiv.apply_symm_apply]
  ext m; cases m with
  | zero => erw [SymmetricFock.createOp_apply_zero]
  | succ k =>
    erw [SymmetricFock.createOp_apply_succ]; by_cases hkn : k = n
    · subst hkn; rw [SymmetricFock.sectorIncl_apply_same, particleSectorEquivSymSector_apply]
    · rw [SymmetricFock.sectorIncl_apply_of_ne (Nat.succ_ne_succ_iff.mpr hkn),
        bosonFockSymFockEquiv_apply_eq_zero_of_mem hkn v.2, map_zero]

theorem coe_collectiveAnnihilOfSector (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (n : ℕ)
    (u : particleSector (n + 1)) :
    (collectiveAnnihilOfSector f n u : BosonFock) = collectiveAnnihilOf f
      ⟨(u : BosonFock),
        (collectiveAnnihilOf_domain f).symm ▸ particleSector_le_numberSqrtDomain (n + 1) u.2⟩ := by
  apply bosonFockSymFockEquiv.injective
  rw [collectiveAnnihilOf_apply, bosonFockSymFockEquiv.apply_symm_apply]
  change bosonFockSymFockEquiv ((particleSectorEquivSymSector n).symm
    (SymmetricFock.annihilSector n f (particleSectorEquivSymSector (n + 1) u))) = _
  rw [coe_particleSectorEquivSymSector_symm, bosonFockSymFockEquiv.apply_symm_apply]
  ext m; erw [SymmetricFock.annihilOp_apply]; by_cases hmn : m = n
  · subst hmn; rw [SymmetricFock.sectorIncl_apply_same, particleSectorEquivSymSector_apply]
  · rw [SymmetricFock.sectorIncl_apply_of_ne hmn,
      bosonFockSymFockEquiv_apply_eq_zero_of_mem (Nat.succ_ne_succ_iff.mpr hmn) u.2, map_zero]

/-- `collectiveAnnihilOf f` vanishes identically on the $0$-particle sector. -/
theorem collectiveAnnihilOf_zero_sector (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) {v : BosonFock}
    (hv : v ∈ particleSector 0) :
    collectiveAnnihilOf f
      ⟨v, (collectiveAnnihilOf_domain f).symm ▸ particleSector_le_numberSqrtDomain 0 hv⟩ = 0 := by
  apply bosonFockSymFockEquiv.injective
  rw [collectiveAnnihilOf_apply, bosonFockSymFockEquiv.apply_symm_apply, map_zero]
  ext n; erw [SymmetricFock.annihilOp_apply]
  rw [bosonFockSymFockEquiv_apply_eq_zero_of_mem (Nat.succ_ne_zero n) hv, map_zero]; rfl

/-- Exact operator norm $\|C_f^\dagger(n)\| = \sqrt{n + 1}\,\|f\|$ on $\mathbb{H}^{\odot n}$. -/
theorem norm_collectiveCreateOfSector (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (n : ℕ) :
    ‖collectiveCreateOfSector f n‖ = Real.sqrt (n + 1 : ℝ) * ‖f‖ := by
  have hnorm : ‖collectiveCreateOfSector f n‖ = ‖SymmetricFock.createSector n f‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _
        (norm_nonneg (SymmetricFock.createSector n f)) fun v ↦ ?_
      change ‖((particleSectorEquivSymSector (n + 1)).symm
        (SymmetricFock.createSector n f (particleSectorEquivSymSector n v)))‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      exact ((SymmetricFock.createSector n f).le_opNorm _).trans_eq
        (by rw [LinearIsometryEquiv.norm_map])
    · refine ContinuousLinearMap.opNorm_le_bound _
        (norm_nonneg (collectiveCreateOfSector f n)) fun ψ ↦ ?_
      have hv := (collectiveCreateOfSector f n).le_opNorm ((particleSectorEquivSymSector n).symm ψ)
      change ‖((particleSectorEquivSymSector (n + 1)).symm
        (SymmetricFock.createSector n f (particleSectorEquivSymSector n
          ((particleSectorEquivSymSector n).symm ψ))))‖ ≤ _ at hv
      rwa [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.apply_symm_apply,
        LinearIsometryEquiv.norm_map] at hv
  rw [hnorm]; refine le_antisymm (SymmetricFock.norm_createSector_le n f) ?_
  by_cases hf : f = 0
  · simp [hf]
  · have hψ_pos : 0 < ‖SymmetricFock.symPow n f‖ := by
      rw [SymmetricFock.norm_symPow]; exact pow_pos (norm_pos_iff.mpr hf) n
    have hle := (SymmetricFock.createSector n f).le_opNorm (SymmetricFock.symPow n f)
    rw [SymmetricFock.createSector_symPow_self, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), SymmetricFock.norm_symPow,
      SymmetricFock.norm_symPow, pow_succ', ← mul_assoc] at hle
    rw [SymmetricFock.norm_symPow] at hψ_pos
    exact le_of_mul_le_mul_right hle hψ_pos

/-- Sector adjointness on $\mathbb{H}^{\odot n+1} \times \mathbb{H}^{\odot n}$. -/
theorem inner_collectiveCreateOfSector (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (n : ℕ)
    (u : particleSector (n + 1)) (v : particleSector n) :
    ⟪(u : BosonFock), (collectiveCreateOfSector f n v : BosonFock)⟫_ℂ =
      ⟪(collectiveAnnihilOfSector f n u : BosonFock), (v : BosonFock)⟫_ℂ := by
  rw [coe_collectiveCreateOfSector, coe_collectiveAnnihilOfSector]
  exact (isFormalAdjoint_collectiveAnnihilOf f ⟨u.1, _⟩ ⟨v.1, _⟩).symm

/-- Exact Hilbert-space adjoint identity $(C_f^\dagger(n))^\dagger = C_f(n)$. -/
theorem collectiveCreateOfSector_adjoint (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (n : ℕ) :
    (collectiveCreateOfSector f n).adjoint = collectiveAnnihilOfSector f n := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (collectiveAnnihilOfSector f n)
    (collectiveCreateOfSector f n)).mpr fun u v ↦ ?_).symm
  change ⟪(collectiveAnnihilOfSector f n u : BosonFock), (v : BosonFock)⟫_ℂ =
    ⟪(u : BosonFock), (collectiveCreateOfSector f n v : BosonFock)⟫_ℂ
  exact (inner_collectiveCreateOfSector f n u v).symm

/-- Exact Hilbert-space adjoint identity $(C_f(n))^\dagger = C_f^\dagger(n)$. -/
theorem collectiveAnnihilOfSector_adjoint (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (n : ℕ) :
    (collectiveAnnihilOfSector f n).adjoint = collectiveCreateOfSector f n := by
  rw [← collectiveCreateOfSector_adjoint, ContinuousLinearMap.adjoint_adjoint]

/-- Exact operator norm $\|C_f(n)\| = \|C_f^\dagger(n)\|$. -/
theorem norm_collectiveAnnihilOfSector (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (n : ℕ) :
    ‖collectiveAnnihilOfSector f n‖ = ‖collectiveCreateOfSector f n‖ := by
  rw [← collectiveCreateOfSector_adjoint, ContinuousLinearMap.adjoint.norm_map]

/-- Bounded sector creation operator $C_s^\dagger(n) : \mathbb{H}^{\odot n} \to_L
\mathbb{H}^{\odot n+1}$. -/
def collectiveCreateSector (s : ℂ) (hs : 1 / 2 < s.re) (n : ℕ) :
    particleSector n →L[ℂ] particleSector (n + 1) :=
  collectiveCreateOfSector (ampConj s hs) n

/-- Bounded sector annihilation operator $C_s(n) : \mathbb{H}^{\odot n+1} \to_L
\mathbb{H}^{\odot n}$. -/
def collectiveAnnihilSector (s : ℂ) (hs : 1 / 2 < s.re) (n : ℕ) :
    particleSector (n + 1) →L[ℂ] particleSector n :=
  collectiveAnnihilOfSector (ampConj s hs) n

theorem collectiveCreateSector_def (s : ℂ) (hs : 1 / 2 < s.re) (n : ℕ) :
    collectiveCreateSector s hs n = collectiveCreateOfSector (ampConj s hs) n := by rfl

theorem collectiveAnnihilSector_def (s : ℂ) (hs : 1 / 2 < s.re) (n : ℕ) :
    collectiveAnnihilSector s hs n = collectiveAnnihilOfSector (ampConj s hs) n := by rfl

private lemma pmap_apply_congr {T₁ T₂ : BosonFock →ₗ.[ℂ] BosonFock} (hT : T₁ = T₂)
    {v : BosonFock} (h₁ : v ∈ T₁.domain) (h₂ : v ∈ T₂.domain) :
    T₁ ⟨v, h₁⟩ = T₂ ⟨v, h₂⟩ := by subst hT; rfl

theorem coe_collectiveCreateSector {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ) (v : particleSector n) :
    (collectiveCreateSector s hs n v : BosonFock) = collectiveCreate s hs
      ⟨(v : BosonFock),
        (collectiveCreate_domain s hs).symm ▸ particleSector_le_numberSqrtDomain n v.2⟩ := by
  rw [collectiveCreateSector_def, coe_collectiveCreateOfSector]
  exact pmap_apply_congr (collectiveCreate_def s hs).symm _ _

theorem coe_collectiveAnnihilSector {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ)
    (u : particleSector (n + 1)) :
    (collectiveAnnihilSector s hs n u : BosonFock) = collectiveAnnihil s hs
      ⟨(u : BosonFock),
        (collectiveAnnihil_domain s hs).symm ▸ particleSector_le_numberSqrtDomain (n + 1) u.2⟩ := by
  rw [collectiveAnnihilSector_def, coe_collectiveAnnihilOfSector]
  exact pmap_apply_congr (collectiveAnnihil_def s hs).symm _ _

/-- Vanishing of $C_s$ on the vacuum sector $\mathbb{H}^{\odot 0}$. -/
theorem collectiveAnnihil_zero_sector {s : ℂ} (hs : 1 / 2 < s.re) {v : BosonFock}
    (hv : v ∈ particleSector 0) :
    collectiveAnnihil s hs
      ⟨v, (collectiveAnnihil_domain s hs).symm ▸ particleSector_le_numberSqrtDomain 0 hv⟩ = 0 :=
  (pmap_apply_congr (collectiveAnnihil_def s hs) _ _).trans
    (collectiveAnnihilOf_zero_sector (ampConj s hs) hv)

/-- Exact sector norm $\|C_s^\dagger(n)\| = \sqrt{n + 1}\,\sqrt{P_1(2\sigma)}$ for all $n \in
\mathbb{N}$ and $\sigma = \mathrm{Re}(s) > 1/2$. -/
theorem norm_collectiveCreateSector {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ) :
    ‖collectiveCreateSector s hs n‖ =
      Real.sqrt (n + 1 : ℝ) * Real.sqrt (Real.primeZeta (2 * s.re)) := by
  rw [collectiveCreateSector_def, norm_collectiveCreateOfSector, norm_ampConj hs]

theorem norm_collectiveCreateSector_zero {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖collectiveCreateSector s hs 0‖ = Real.sqrt (Real.primeZeta (2 * s.re)) := by
  simp [norm_collectiveCreateSector hs 0]

theorem norm_collectiveCreateSector_one {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖collectiveCreateSector s hs 1‖ = Real.sqrt 2 * Real.sqrt (Real.primeZeta (2 * s.re)) := by
  have h := norm_collectiveCreateSector hs 1; norm_num at h; exact h

/-- Tight $P_2(\sigma)$ upper bound $\|C_s^\dagger(n)\| \le \sqrt{n P_2(\sigma) + P_1(2\sigma)}$
for $\mathrm{Re}(s) > 1$. -/
theorem norm_collectiveCreateSector_le_of_one_lt {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    ‖collectiveCreateSector s (lt_trans (by norm_num) hs) n‖ ≤
      Real.sqrt ((n : ℝ) * realGenPrimeZeta 2 s.re + Real.primeZeta (2 * s.re)) := by
  rw [norm_collectiveCreateSector, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have hlt := realPrimeZeta_two_mul_lt_genPrimeZeta_two hs
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Strict inequality $\sqrt{n P_2(\sigma) + P_1(2\sigma)} < \sqrt{n+1}\sqrt{P_2(\sigma)}$ for
$\mathrm{Re}(s) > 1$. -/
theorem sqrt_genPrimeZeta_two_lt {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    Real.sqrt ((n : ℝ) * realGenPrimeZeta 2 s.re + Real.primeZeta (2 * s.re)) <
      Real.sqrt (n + 1 : ℝ) * Real.sqrt (realGenPrimeZeta 2 s.re) := by
  rw [← Real.sqrt_mul (by positivity)]
  have h1 : 0 ≤ Real.primeZeta (2 * s.re) := Real.primeZeta_nonneg (2 * s.re)
  have h2 : 0 ≤ realGenPrimeZeta 2 s.re :=
    h1.trans (realPrimeZeta_two_mul_lt_genPrimeZeta_two hs).le
  refine Real.sqrt_lt_sqrt (add_nonneg (mul_nonneg (Nat.cast_nonneg n) h2) h1) ?_
  linarith [realPrimeZeta_two_mul_lt_genPrimeZeta_two hs]

/-- Sector adjointness $\langle u, C_s^\dagger(n) v\rangle = \langle C_s(n) u, v\rangle$. -/
theorem inner_collectiveCreateSector {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ)
    (u : particleSector (n + 1)) (v : particleSector n) :
    ⟪(u : BosonFock), (collectiveCreateSector s hs n v : BosonFock)⟫_ℂ =
      ⟪(collectiveAnnihilSector s hs n u : BosonFock), (v : BosonFock)⟫_ℂ :=
  inner_collectiveCreateOfSector (ampConj s hs) n u v

theorem collectiveCreateSector_adjoint {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ) :
    (collectiveCreateSector s hs n).adjoint = collectiveAnnihilSector s hs n :=
  collectiveCreateOfSector_adjoint (ampConj s hs) n

theorem collectiveAnnihilSector_adjoint {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ) :
    (collectiveAnnihilSector s hs n).adjoint = collectiveCreateSector s hs n :=
  collectiveAnnihilOfSector_adjoint (ampConj s hs) n

/-- Sector norm equality $\|C_s(n)\| = \|C_s^\dagger(n)\|$. -/
theorem norm_collectiveAnnihilSector {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ) :
    ‖collectiveAnnihilSector s hs n‖ = ‖collectiveCreateSector s hs n‖ :=
  norm_collectiveAnnihilOfSector (ampConj s hs) n

/-- Weighted sector creation operator $C_{s, z}^\dagger(n) : \mathbb{H}^{\odot n} \to_L
\mathbb{H}^{\odot n+1}$. -/
def weightedCollectiveCreateSector (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) (n : ℕ) :
    particleSector n →L[ℂ] particleSector (n + 1) :=
  collectiveCreateOfSector (weightedPrimeAmpLp s z hz) n

/-- Weighted sector annihilation operator $C_{s, z}(n) : \mathbb{H}^{\odot n+1} \to_L
\mathbb{H}^{\odot n}$. -/
def weightedCollectiveAnnihilSector (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) (n : ℕ) :
    particleSector (n + 1) →L[ℂ] particleSector n :=
  collectiveAnnihilOfSector (weightedPrimeAmpLp s z hz) n

theorem weightedCollectiveCreateSector_def (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) (n : ℕ) :
    weightedCollectiveCreateSector s z hz n =
      collectiveCreateOfSector (weightedPrimeAmpLp s z hz) n := by rfl

theorem weightedCollectiveAnnihilSector_def (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) (n : ℕ) :
    weightedCollectiveAnnihilSector s z hz n =
      collectiveAnnihilOfSector (weightedPrimeAmpLp s z hz) n := by rfl

/-- Exact weighted sector norm
$\|C_{s, z}^\dagger(n)\| = \sqrt{n + 1}\,\sqrt{\sum_p p^{-2\sigma} |z_p|^2}$. -/
theorem norm_weightedCollectiveCreateSector (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) (n : ℕ) :
    ‖weightedCollectiveCreateSector s z hz n‖ =
      Real.sqrt (n + 1 : ℝ) * Real.sqrt (∑' p : Nat.Primes, (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2) := by
  rw [weightedCollectiveCreateSector_def, norm_collectiveCreateOfSector,
    ← Real.sqrt_sq (norm_nonneg _), norm_sq_weightedPrimeAmpLp s z hz]

theorem weightedCollectiveCreateSector_adjoint (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) (n : ℕ) :
    (weightedCollectiveCreateSector s z hz n).adjoint = weightedCollectiveAnnihilSector s z hz n :=
  collectiveCreateOfSector_adjoint (weightedPrimeAmpLp s z hz) n

theorem norm_weightedCollectiveAnnihilSector (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) (n : ℕ) :
    ‖weightedCollectiveAnnihilSector s z hz n‖ = ‖weightedCollectiveCreateSector s z hz n‖ :=
  norm_collectiveAnnihilOfSector (weightedPrimeAmpLp s z hz) n

/-! #### Closability (Theorem 2 part 3) -/

theorem isClosable_collectiveAnnihilOf (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    (collectiveAnnihilOf f).IsClosable :=
  (isFormalAdjoint_collectiveAnnihilOf f).isClosable
    (by rw [collectiveCreateOf_domain]; exact dense_numberSqrtDomain)

theorem isClosable_collectiveCreateOf (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    (collectiveCreateOf f).IsClosable :=
  (isFormalAdjoint_collectiveCreateOf f).isClosable
    (by rw [collectiveAnnihilOf_domain]; exact dense_numberSqrtDomain)

theorem isClosable_collectiveCreateOf_add_collectiveAnnihilOf
    (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    (collectiveCreateOf f + collectiveAnnihilOf f).IsClosable := by
  have hsym : (collectiveCreateOf f + collectiveAnnihilOf f).IsFormalAdjoint
      (collectiveCreateOf f + collectiveAnnihilOf f) := by
    intro u v
    change ⟪collectiveCreateOf f ⟨u.1, u.2.1⟩ + collectiveAnnihilOf f ⟨u.1, u.2.2⟩, v.1⟫_ℂ =
      ⟪u.1, collectiveCreateOf f ⟨v.1, v.2.1⟩ + collectiveAnnihilOf f ⟨v.1, v.2.2⟩⟫_ℂ
    rw [inner_add_left, inner_add_right,
      isFormalAdjoint_collectiveCreateOf f ⟨u.1, u.2.1⟩ ⟨v.1, v.2.2⟩,
      isFormalAdjoint_collectiveAnnihilOf f ⟨u.1, u.2.2⟩ ⟨v.1, v.2.1⟩, add_comm]
  exact hsym.isClosable (by simpa [LinearPMap.add_domain] using dense_numberSqrtDomain)

theorem isClosable_collectiveCreateOf_sub_collectiveAnnihilOf
    (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    (collectiveCreateOf f - collectiveAnnihilOf f).IsClosable := by
  have hskew : (collectiveCreateOf f - collectiveAnnihilOf f).IsFormalAdjoint
      (-(collectiveCreateOf f - collectiveAnnihilOf f)) := by
    intro u v
    change ⟪collectiveCreateOf f ⟨u.1, u.2.1⟩ - collectiveAnnihilOf f ⟨u.1, u.2.2⟩, v.1⟫_ℂ =
      ⟪u.1, -(collectiveCreateOf f ⟨v.1, v.2.1⟩ - collectiveAnnihilOf f ⟨v.1, v.2.2⟩)⟫_ℂ
    rw [inner_sub_left, inner_neg_right, inner_sub_right,
      isFormalAdjoint_collectiveCreateOf f ⟨u.1, u.2.1⟩ ⟨v.1, v.2.2⟩,
      isFormalAdjoint_collectiveAnnihilOf f ⟨u.1, u.2.2⟩ ⟨v.1, v.2.1⟩]; ring
  exact hskew.isClosable (by simpa [LinearPMap.sub_domain] using dense_numberSqrtDomain)

theorem isClosable_collectiveAnnihil {s : ℂ} (hs : 1 / 2 < s.re) :
    (collectiveAnnihil s hs).IsClosable := by
  rw [collectiveAnnihil_def]; exact isClosable_collectiveAnnihilOf (ampConj s hs)

theorem isClosable_collectiveCreate {s : ℂ} (hs : 1 / 2 < s.re) :
    (collectiveCreate s hs).IsClosable := by
  rw [collectiveCreate_def]; exact isClosable_collectiveCreateOf (ampConj s hs)

theorem isClosable_collectiveCreate_add_collectiveAnnihil {s : ℂ} (hs : 1 / 2 < s.re) :
    (collectiveCreate s hs + collectiveAnnihil s hs).IsClosable := by
  rw [collectiveCreate_def, collectiveAnnihil_def]
  exact isClosable_collectiveCreateOf_add_collectiveAnnihilOf (ampConj s hs)

theorem isClosable_collectiveCreate_sub_collectiveAnnihil {s : ℂ} (hs : 1 / 2 < s.re) :
    (collectiveCreate s hs - collectiveAnnihil s hs).IsClosable := by
  rw [collectiveCreate_def, collectiveAnnihil_def]
  exact isClosable_collectiveCreateOf_sub_collectiveAnnihilOf (ampConj s hs)

theorem isClosable_weightedCollectiveAnnihil (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) :
    (weightedCollectiveAnnihil s z hz).IsClosable := by
  rw [weightedCollectiveAnnihil_def]
  exact isClosable_collectiveAnnihilOf (weightedPrimeAmpLp s z hz)

theorem isClosable_weightedCollectiveCreate (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) :
    (weightedCollectiveCreate s z hz).IsClosable := by
  rw [weightedCollectiveCreate_def]
  exact isClosable_collectiveCreateOf (weightedPrimeAmpLp s z hz)

theorem isClosable_weightedCollectiveCreate_add_weightedCollectiveAnnihil (s : ℂ)
    (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) :
    (weightedCollectiveCreate s z hz + weightedCollectiveAnnihil s z hz).IsClosable := by
  rw [weightedCollectiveCreate_def, weightedCollectiveAnnihil_def]
  exact isClosable_collectiveCreateOf_add_collectiveAnnihilOf (weightedPrimeAmpLp s z hz)

theorem isClosable_weightedCollectiveCreate_sub_weightedCollectiveAnnihil (s : ℂ)
    (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) :
    (weightedCollectiveCreate s z hz - weightedCollectiveAnnihil s z hz).IsClosable := by
  rw [weightedCollectiveCreate_def, weightedCollectiveAnnihil_def]
  exact isClosable_collectiveCreateOf_sub_collectiveAnnihilOf (weightedPrimeAmpLp s z hz)

end Papers.arxiv_2412_05991

end
