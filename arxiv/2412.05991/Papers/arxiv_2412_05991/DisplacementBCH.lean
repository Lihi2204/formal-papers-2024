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


public import Papers.arxiv_2412_05991.DisplacementOperators

/-!
# Sector Iteration and Normal-Ordered BCH Expansion of Displacement Operators

Formalizes the iterated sector creation operators, vacuum exponential series,
$\exp(-C_s)|1\rangle = |1\rangle$, and the normal-ordered Baker–Campbell–Hausdorff expansion on
coherent vectors `bosonExpVec g` under standard Lean axioms (`arXiv:2412.05991v1`, Section 3,
lines 590–615).

## Source correspondence

Corresponds to `arXiv:2412.05991v1`, Section 3 (`\label{D_s_prime}`, lines
590–611).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Finset PaperLib Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2412_05991

private lemma real_inv_fac_mul_sqrt_bch (m : ℕ) :
    (m.factorial : ℝ)⁻¹ * Real.sqrt (m.factorial : ℝ) = (Real.sqrt (m.factorial : ℝ))⁻¹ := by
  have hne : Real.sqrt (m.factorial : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr m.factorial_pos)).ne'
  calc (m.factorial : ℝ)⁻¹ * Real.sqrt (m.factorial : ℝ)
      = (Real.sqrt (m.factorial : ℝ) * Real.sqrt (m.factorial : ℝ))⁻¹ *
          Real.sqrt (m.factorial : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
    _ = (Real.sqrt (m.factorial : ℝ))⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]

private lemma complex_inv_fac_mul_sqrt_bch (m : ℕ) :
    (m.factorial : ℂ)⁻¹ * ((Real.sqrt (m.factorial : ℝ) : ℝ) : ℂ) =
      (((Real.sqrt (m.factorial : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    real_inv_fac_mul_sqrt_bch]

private lemma summable_pow_div_sqrt_factorial_bch {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun m : ℕ ↦ r ^ m / Real.sqrt (m.factorial : ℝ)) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  rw [eventually_atTop]; refine ⟨Nat.ceil (4 * r ^ 2) + 1, fun m hm ↦ ?_⟩
  have hm1 : 4 * r ^ 2 < (m + 1 : ℝ) := by
    have hc : 4 * r ^ 2 ≤ (Nat.ceil (4 * r ^ 2) : ℝ) := Nat.le_ceil _
    have hm' : (Nat.ceil (4 * r ^ 2) + 1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hsqrt_le : r ≤ (1 / 2 : ℝ) * Real.sqrt (m + 1 : ℝ) := by
    rw [← sq_le_sq₀ hr (by positivity), mul_pow, Real.sq_sqrt (by positivity)]; linarith
  have hpos_s : 0 < Real.sqrt (m + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ',
    Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  push_cast
  rw [show (r * r ^ m) / (Real.sqrt (m + 1 : ℝ) * Real.sqrt (m.factorial : ℝ)) =
      (r / Real.sqrt (m + 1 : ℝ)) * (r ^ m / Real.sqrt (m.factorial : ℝ)) by ring]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos_s).mpr (by linarith)) (by positivity)

/-! ### Sector iteration and normal-ordered BCH -/

section BCH

/-- Iterated collective sector creation operator
$C_f^\dagger(m - 1) \cdots C_f^\dagger(0) : \mathbb{H}^{\odot 0} \to_L \mathbb{H}^{\odot m}$. -/
def iterCreateOf (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    (m : ℕ) → particleSector 0 →L[ℂ] particleSector m
  | 0 => ContinuousLinearMap.id ℂ (particleSector 0)
  | m + 1 => (collectiveCreateOfSector f m).comp (iterCreateOf f m)

/-- Unweighted iterated sector creation operator
$C_s^\dagger(m - 1) \cdots C_s^\dagger(0) : \mathbb{H}^{\odot 0} \to_L \mathbb{H}^{\odot m}$. -/
def iterCreate (s : ℂ) (hs : 1 / 2 < s.re) (m : ℕ) :
    particleSector 0 →L[ℂ] particleSector m :=
  iterCreateOf (ampConj s hs) m

theorem iterCreate_def (s : ℂ) (hs : 1 / 2 < s.re) (m : ℕ) :
    iterCreate s hs m = iterCreateOf (ampConj s hs) m := by rfl

private lemma iterCreateOf_ket_one_eq (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (m : ℕ) :
    particleSectorEquivSymSector m
        (iterCreateOf f m ⟨ket 1, (ket_mem_particleSector_iff 1 0).mpr primeOmega_one⟩) =
      ((Real.sqrt (m.factorial : ℝ) : ℝ) : ℂ) • SymmetricFock.symPow m f := by
  induction m with
  | zero =>
    rw [iterCreateOf, ContinuousLinearMap.id_apply, particleSectorEquivSymSector_apply,
      bosonFockSymFockEquiv_ket_one, SymmetricFock.vacuum_zero, Nat.factorial_zero, Nat.cast_one,
      Real.sqrt_one, Complex.ofReal_one, one_smul]
    exact SymmetricFock.symPow_zero_eq_const (0 : lp (fun _ : Nat.Primes ↦ ℂ) 2) f
  | succ m ih =>
    change particleSectorEquivSymSector (m + 1)
      (collectiveCreateOfSector f m (iterCreateOf f m _)) = _
    have hcomm : ∀ ψ : particleSector m,
        particleSectorEquivSymSector (m + 1) (collectiveCreateOfSector f m ψ) =
          SymmetricFock.createSector m f (particleSectorEquivSymSector m ψ) := fun ψ ↦ by
      rw [particleSectorEquivSymSector_apply, coe_collectiveCreateOfSector,
        collectiveCreateOf_apply, bosonFockSymFockEquiv.apply_symm_apply]
      erw [SymmetricFock.createOp_apply_succ]; rw [particleSectorEquivSymSector_apply]
    rw [hcomm, ih, map_smul, SymmetricFock.createSector_symPow_self, smul_smul,
      Nat.factorial_succ]
    congr 1; push_cast; rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    congr 2; ring

/-- Exponential series $\sum_{m=0}^\infty \frac{1}{m!} (C_f^\dagger)^m |1\rangle =
\mathrm{bosonExpVec}(f)$. -/
theorem hasSum_exp_collectiveCreateOf_ket_one (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹) •
        (iterCreateOf f m ⟨ket 1, (ket_mem_particleSector_iff 1 0).mpr primeOmega_one⟩ :
          BosonFock))
      (bosonExpVec f) := by
  have hsum := (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) (SymmetricFock.expVec f)).mapL
    bosonFockSymFockEquiv.symm.toLinearIsometry.toContinuousLinearMap
  have hmap : ∀ x, bosonFockSymFockEquiv.symm.toLinearIsometry.toContinuousLinearMap x =
      bosonFockSymFockEquiv.symm x := fun _ ↦ rfl
  simp_rw [hmap] at hsum
  have heq_t : bosonFockSymFockEquiv.symm (SymmetricFock.expVec f) = bosonExpVec f := by
    rw [← bosonFockSymFockEquiv_bosonExpVec f, bosonFockSymFockEquiv.symm_apply_apply]
  rw [heq_t] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  have hsing : lp.single 2 m (SymmetricFock.expVec f m) =
      SymmetricFock.sectorIncl m (SymmetricFock.expVec f m) := by
    refine lp.ext (funext fun n ↦ ?_)
    change lp.single 2 m (SymmetricFock.expVec f m) n =
      SymmetricFock.sectorIncl m (SymmetricFock.expVec f m) n
    by_cases hmn : n = m
    · subst hmn; rw [lp.single_apply_self, SymmetricFock.sectorIncl_apply_same]
    · rw [lp.single_apply_ne 2 m _ hmn, SymmetricFock.sectorIncl_apply_of_ne hmn]
  have hproj : ∀ {k : ℕ} {v : BosonFock}, v ∈ particleSector k →
      bosonFockSymFockEquiv v = SymmetricFock.sectorIncl k ((bosonFockSymFockEquiv v) k) := by
    intro k v hv; refine lp.ext (funext fun n ↦ ?_)
    change (bosonFockSymFockEquiv v) n =
      SymmetricFock.sectorIncl k ((bosonFockSymFockEquiv v) k) n
    by_cases hnk : n = k
    · subst hnk; rw [SymmetricFock.sectorIncl_apply_same]
    · rw [SymmetricFock.sectorIncl_apply_of_ne hnk,
        bosonFockSymFockEquiv_apply_eq_zero_of_mem hnk hv]
  rw [hsing]; apply bosonFockSymFockEquiv.injective
  rw [bosonFockSymFockEquiv.apply_symm_apply, map_smul, hproj (iterCreateOf f m _).2,
    SymmetricFock.expVec_apply, ← particleSectorEquivSymSector_apply, iterCreateOf_ket_one_eq,
    ← map_smul, smul_smul, complex_inv_fac_mul_sqrt_bch, Complex.ofReal_inv]

/-- Exponential series $\exp(C_s^\dagger) |1\rangle = \sum_{m=0}^\infty \frac{1}{m!}
(C_s^\dagger)^m |1\rangle = \sum_k \frac{k^{-s^*}}{x_k} |k\rangle$ (`\label{Ds_of1}`, line 604).
-/
theorem hasSum_exp_collectiveCreate_ket_one {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹) •
        (iterCreate s hs m ⟨ket 1, (ket_mem_particleSector_iff 1 0).mpr primeOmega_one⟩ :
          BosonFock))
      (ncsUnnorm (star s)) := by
  have hs' : 1 / 2 < (star s).re := by simpa using hs
  have hamp : ampConj s hs = primeAmpLp (star s) hs' := by ext p; simp
  rw [ncsUnnorm_eq_bosonExpVec hs', ← hamp]
  exact (hasSum_exp_collectiveCreateOf_ket_one (ampConj s hs)).congr_fun fun m ↦ by
    rw [iterCreate_def]

/-- $C_f$ annihilates the Fock vacuum $|1\rangle$. -/
theorem collectiveAnnihilOf_ket_one (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    collectiveAnnihilOf f
        ⟨ket 1, (collectiveAnnihilOf_domain f).symm ▸ ket_mem_numberSqrtDomain 1⟩ = 0 :=
  collectiveAnnihilOf_zero_sector f ((ket_mem_particleSector_iff 1 0).mpr primeOmega_one)

/-- $C_s$ annihilates the Fock vacuum $|1\rangle$. -/
theorem collectiveAnnihil_ket_one {s : ℂ} (hs : 1 / 2 < s.re) :
    collectiveAnnihil s hs
        ⟨ket 1, (collectiveAnnihil_domain s hs).symm ▸ ket_mem_numberSqrtDomain 1⟩ = 0 :=
  collectiveAnnihil_zero_sector hs ((ket_mem_particleSector_iff 1 0).mpr primeOmega_one)

/-- Recursive $m$-th term $\frac{(-1)^m}{m!} C_f^m |1\rangle$ of $\exp(-C_f)|1\rangle$. -/
def iterNegAnnihilVacTerm (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) : ℕ → particleSector 0
  | 0 => ⟨ket 1, (ket_mem_particleSector_iff 1 0).mpr primeOmega_one⟩
  | m + 1 =>
    ⟨(-(m + 1 : ℂ)⁻¹) • collectiveAnnihilOf f
        ⟨(iterNegAnnihilVacTerm f m : BosonFock),
          (collectiveAnnihilOf_domain f).symm ▸
            particleSector_le_numberSqrtDomain 0 (iterNegAnnihilVacTerm f m).2⟩,
      (particleSector 0).smul_mem _ <| by
        rw [collectiveAnnihilOf_zero_sector f (iterNegAnnihilVacTerm f m).2]
        exact (particleSector 0).zero_mem⟩

theorem iterNegAnnihilVacTerm_succ (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (m : ℕ) :
    (iterNegAnnihilVacTerm f (m + 1) : BosonFock) = 0 := by
  change (-(m + 1 : ℂ)⁻¹) • collectiveAnnihilOf f _ = 0
  rw [collectiveAnnihilOf_zero_sector f (iterNegAnnihilVacTerm f m).2, smul_zero]

/-- $\exp(-C_s)|1\rangle = |1\rangle$ (line 606 of `arXiv:2412.05991v1`). -/
theorem exp_neg_collectiveAnnihil_ket_one {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (fun m : ℕ ↦ (iterNegAnnihilVacTerm (ampConj s hs) m : BosonFock)) (ket 1) := by
  have hterm : ∀ m : ℕ, (iterNegAnnihilVacTerm (ampConj s hs) m : BosonFock) =
      if m = 0 then ket 1 else 0 := fun m ↦ by
    cases m with | zero => rfl | succ k => exact iterNegAnnihilVacTerm_succ (ampConj s hs) k
  simp_rw [hterm]; exact hasSum_ite_eq 0 (ket 1)

/-- Normal-ordered Baker–Campbell–Hausdorff identity on $|1\rangle$:
$D_s |1\rangle = e^{-P_1(2\sigma)/2} \exp(C_s^\dagger) \exp(-C_s) |1\rangle$. -/
theorem displacementOp_eq_bch_ket_one {s : ℂ} (hs : 1 / 2 < s.re) :
    displacementOp s hs (ket 1) =
      (Real.exp (-Real.primeZeta (2 * s.re) / 2) : ℂ) •
        ∑' m : ℕ, ((m.factorial : ℂ)⁻¹) •
          (iterCreate s hs m ⟨ket 1, (ket_mem_particleSector_iff 1 0).mpr primeOmega_one⟩ :
            BosonFock) := by
  rw [(hasSum_exp_collectiveCreate_ket_one hs).tsum_eq, displacementOp_ket_one hs, ncs_def]; simp

theorem bosonExpVec_mem_numberSqrtDomain (g : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    bosonExpVec g ∈ numberSqrtDomain := by
  rw [mem_numberSqrtDomain_iff_symFock, bosonFockSymFockEquiv_bosonExpVec]
  exact SymmetricFock.expVec_mem_numberOpSqrt_domain g

/-- Eigenvalue relation
$C_f\,\mathrm{bosonExpVec}(g) = \langle f, g\rangle\,\mathrm{bosonExpVec}(g)$
on coherent vectors. -/
theorem collectiveAnnihilOf_bosonExpVec (f g : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    collectiveAnnihilOf f
        ⟨bosonExpVec g, (collectiveAnnihilOf_domain f).symm ▸
          bosonExpVec_mem_numberSqrtDomain g⟩ =
      ⟪f, g⟫_ℂ • bosonExpVec g := by
  rw [collectiveAnnihilOf_apply]
  have heq : (⟨bosonFockSymFockEquiv (bosonExpVec g),
        (SymmetricFock.annihilOp_domain f).symm ▸
          (mem_numberSqrtDomain_iff_symFock (bosonExpVec g)).mp
            (bosonExpVec_mem_numberSqrtDomain g)⟩ :
        (SymmetricFock.annihilOp f).domain) =
      ⟨SymmetricFock.expVec g,
        (SymmetricFock.annihilOp_domain f).symm ▸
          SymmetricFock.expVec_mem_numberOpSqrt_domain g⟩ :=
    Subtype.ext (bosonFockSymFockEquiv_bosonExpVec g)
  erw [heq, SymmetricFock.annihilOp_expVec]
  rw [map_smul, ← bosonFockSymFockEquiv_bosonExpVec g, bosonFockSymFockEquiv.symm_apply_apply]

section SymExpSeries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def iterCreateSector (f : H) :
    (m k : ℕ) → SymmetricFock.SymSector H k →L[ℂ] SymmetricFock.SymSector H (k + m)
  | 0, k => ContinuousLinearMap.id ℂ (SymmetricFock.SymSector H k)
  | m + 1, k => (SymmetricFock.createSector (k + m) f).comp (iterCreateSector f m k)

private lemma sqrt_succ_mul_sqrt_factorial (n : ℕ) :
    Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n.factorial : ℝ) =
      Real.sqrt ((n + 1).factorial : ℝ) := by
  rw [← Real.sqrt_mul (by positivity), Nat.factorial_succ]; congr 1; push_cast; ring

private lemma iterCreateSector_adjoint_symPow (f u : H) (m k : ℕ)
    (ψ : SymmetricFock.SymSector H k) :
    ⟪iterCreateSector f m k ψ, SymmetricFock.symPow (k + m) u⟫_ℂ =
      (((Real.sqrt ((k + m).factorial : ℝ) / Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) *
        ⟪f, u⟫_ℂ ^ m) * ⟪ψ, SymmetricFock.symPow k u⟫_ℂ := by
  induction m with
  | zero =>
    have h0 : Real.sqrt ((k + 0).factorial : ℝ) / Real.sqrt (k.factorial : ℝ) = 1 := by
      rw [Nat.add_zero, div_self (Real.sqrt_pos.mpr (Nat.cast_pos.mpr k.factorial_pos)).ne']
    rw [iterCreateSector, ContinuousLinearMap.id_apply, h0, pow_zero, mul_one,
      Complex.ofReal_one, one_mul]; rfl
  | succ m ih =>
    change ⟪SymmetricFock.createSector (k + m) f (iterCreateSector f m k ψ),
        SymmetricFock.symPow ((k + m) + 1) u⟫_ℂ = _
    rw [SymmetricFock.inner_createSector_left, SymmetricFock.annihilSector_symPow,
      inner_smul_right, ih]
    have hmul : Real.sqrt ((k + m : ℕ) + 1 : ℝ) * Real.sqrt ((k + m).factorial : ℝ) =
        Real.sqrt ((k + (m + 1)).factorial : ℝ) := by
      simpa [Nat.cast_add, Nat.add_assoc] using sqrt_succ_mul_sqrt_factorial (k + m)
    rw [← hmul]; push_cast; ring

private lemma norm_iterCreateSector_le (f : H) (m k : ℕ) :
    ‖iterCreateSector f m k‖ ≤
      (Real.sqrt ((k + m).factorial : ℝ) / Real.sqrt (k.factorial : ℝ)) * ‖f‖ ^ m := by
  induction m with
  | zero =>
    have h0 : Real.sqrt ((k + 0).factorial : ℝ) / Real.sqrt (k.factorial : ℝ) = 1 := by
      rw [Nat.add_zero, div_self (Real.sqrt_pos.mpr (Nat.cast_pos.mpr k.factorial_pos)).ne']
    rw [h0, pow_zero, mul_one]; exact ContinuousLinearMap.norm_id_le
  | succ m ih =>
    have hnorm := (ContinuousLinearMap.opNorm_comp_le (SymmetricFock.createSector (k + m) f)
      (iterCreateSector f m k)).trans (mul_le_mul (SymmetricFock.norm_createSector_le (k + m) f)
      ih (norm_nonneg _) (by positivity))
    refine hnorm.trans_eq ?_
    have hmul : Real.sqrt ((k + m : ℕ) + 1 : ℝ) * Real.sqrt ((k + m).factorial : ℝ) =
        Real.sqrt ((k + (m + 1)).factorial : ℝ) := by
      simpa [Nat.cast_add, Nat.add_assoc] using sqrt_succ_mul_sqrt_factorial (k + m)
    rw [← hmul, pow_succ']; ring

private lemma pow_sq_eq_sq_pow (x : ℝ) (n : ℕ) : (x ^ n) ^ 2 = (x ^ 2) ^ n := by
  rw [← pow_mul, mul_comm, pow_mul]

private lemma norm_sq_iterCreateSector_expVec_le (f g : H) (m k : ℕ) :
    ‖iterCreateSector f m k (SymmetricFock.expVec g k)‖ ^ 2 ≤
      ((m.factorial : ℝ) * (2 * ‖f‖ ^ 2) ^ m) * ((2 * ‖g‖ ^ 2) ^ k / (k.factorial : ℝ)) := by
  have hnorm := ((iterCreateSector f m k).le_opNorm (SymmetricFock.expVec g k)).trans
    (mul_le_mul_of_nonneg_right (norm_iterCreateSector_le f m k) (norm_nonneg _))
  rw [SymmetricFock.expVec_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), SymmetricFock.norm_symPow] at hnorm
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hfact_k : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  have hch : (Nat.choose (k + m) m : ℝ) ≤ 2 ^ (k + m) := by
    exact_mod_cast (Finset.single_le_sum (f := fun i ↦ (k + m).choose i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))).trans_eq (Nat.sum_range_choose (k + m))
  have hfac_eq : ((k + m).factorial : ℝ) =
      (m.factorial : ℝ) * (k.factorial : ℝ) * (Nat.choose (k + m) m : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m k)
    rw [Nat.add_sub_cancel] at h; exact_mod_cast h.symm.trans (by ring)
  have hle_rhs : ((Real.sqrt ((k + m).factorial : ℝ) / Real.sqrt (k.factorial : ℝ) *
      ‖f‖ ^ m) * ((Real.sqrt (k.factorial : ℝ))⁻¹ * ‖g‖ ^ k)) ^ 2 =
      (m.factorial : ℝ) * ((Nat.choose (k + m) m : ℝ) * (‖f‖ ^ 2) ^ m *
        ((‖g‖ ^ 2) ^ k / (k.factorial : ℝ))) := by
    rw [mul_pow, mul_pow, mul_pow, div_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt hfact_k.le, pow_sq_eq_sq_pow, pow_sq_eq_sq_pow, hfac_eq]
    field_simp [hfact_k.ne']
  refine hsq.trans (hle_rhs ▸ ?_)
  calc (m.factorial : ℝ) * ((Nat.choose (k + m) m : ℝ) * (‖f‖ ^ 2) ^ m *
        ((‖g‖ ^ 2) ^ k / (k.factorial : ℝ)))
      ≤ (m.factorial : ℝ) * (2 ^ (k + m) * (‖f‖ ^ 2) ^ m * ((‖g‖ ^ 2) ^ k / (k.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hch (by positivity)) (by positivity)) (Nat.cast_nonneg _)
    _ = ((m.factorial : ℝ) * (2 * ‖f‖ ^ 2) ^ m) * ((2 * ‖g‖ ^ 2) ^ k / (k.factorial : ℝ)) := by
        rw [mul_pow, mul_pow, pow_add]; ring

private def castSymSector {a b : ℕ} (h : a = b) (ψ : SymmetricFock.SymSector H a) :
    SymmetricFock.SymSector H b := h ▸ ψ

private lemma norm_castSymSector {a b : ℕ} (h : a = b) (ψ : SymmetricFock.SymSector H a) :
    ‖castSymSector h ψ‖ = ‖ψ‖ := by subst h; rfl

private lemma createSector_castSymSector {a b : ℕ} (h : a = b) (f : H)
    (ψ : SymmetricFock.SymSector H a) :
    SymmetricFock.createSector b f (castSymSector h ψ) =
      castSymSector (congrArg (· + 1) h) (SymmetricFock.createSector a f ψ) := by
  subst h; rfl

private def iterCreateSeq (f g : H) (m n : ℕ) : SymmetricFock.SymSector H n :=
  if h : m ≤ n then
    castSymSector (Nat.sub_add_cancel h)
      (iterCreateSector f m (n - m) (SymmetricFock.expVec g (n - m)))
  else 0

private lemma norm_iterCreateSeq_add (f g : H) (m k : ℕ) :
    ‖iterCreateSeq f g m (k + m)‖ = ‖iterCreateSector f m k (SymmetricFock.expVec g k)‖ := by
  dsimp only [iterCreateSeq]; rw [dite_eq_left (Nat.le_add_left m k), norm_castSymSector]
  have hk : k + m - m = k := Nat.add_sub_cancel k m
  generalize k + m - m = j at *; subst hk; rfl

private lemma summable_exp_term (r : ℝ) : Summable (fun k : ℕ ↦ r ^ k / (k.factorial : ℝ)) :=
  (NormedSpace.expSeries_div_hasSum_exp r).summable

private lemma summable_nat_mul_rpow_div_factorial (r : ℝ) :
    Summable (fun k : ℕ ↦ (k : ℝ) * r ^ k / (k.factorial : ℝ)) := by
  have h1 := (summable_exp_term r).mul_left r
  rw [← summable_nat_add_iff 1]
  refine h1.congr fun k ↦ ?_
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ, pow_succ']; push_cast; field_simp [hk1]

private lemma iterCreateSeq_memℓp (f g : H) (m : ℕ) :
    Memℓp (iterCreateSeq f g m) 2 ∧
      Summable (fun n : ℕ ↦ (n : ℝ) * ‖iterCreateSeq f g m n‖ ^ 2) := by
  have hbd := norm_sq_iterCreateSector_expVec_le f g m
  have hsum_sec : Summable (fun k : ℕ ↦
      ‖iterCreateSector f m k (SymmetricFock.expVec g k)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbd
      ((summable_exp_term (2 * ‖g‖ ^ 2)).mul_left ((m.factorial : ℝ) * (2 * ‖f‖ ^ 2) ^ m))
  have hsum1 : Summable (fun n : ℕ ↦ ‖iterCreateSeq f g m n‖ ^ 2) :=
    (summable_nat_add_iff m).mp (hsum_sec.congr fun k ↦ (by rw [norm_iterCreateSeq_add]))
  have hbd2 : ∀ k : ℕ,
      ((k + m : ℕ) : ℝ) * ‖iterCreateSector f m k (SymmetricFock.expVec g k)‖ ^ 2 ≤
        ((m.factorial : ℝ) * (2 * ‖f‖ ^ 2) ^ m) *
          ((k : ℝ) * (2 * ‖g‖ ^ 2) ^ k / (k.factorial : ℝ) +
            (m : ℝ) * ((2 * ‖g‖ ^ 2) ^ k / (k.factorial : ℝ))) := fun k ↦
    (mul_le_mul_of_nonneg_left (hbd k) (Nat.cast_nonneg (k + m))).trans_eq (by push_cast; ring)
  have hmaj2 : Summable (fun k : ℕ ↦
      ((m.factorial : ℝ) * (2 * ‖f‖ ^ 2) ^ m) *
        ((k : ℝ) * (2 * ‖g‖ ^ 2) ^ k / (k.factorial : ℝ) +
          (m : ℝ) * ((2 * ‖g‖ ^ 2) ^ k / (k.factorial : ℝ)))) :=
    ((summable_nat_mul_rpow_div_factorial (2 * ‖g‖ ^ 2)).add
      ((summable_exp_term (2 * ‖g‖ ^ 2)).mul_left (m : ℝ))).mul_left _
  have hsec2 : Summable (fun k : ℕ ↦
      ((k + m : ℕ) : ℝ) * ‖iterCreateSector f m k (SymmetricFock.expVec g k)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbd2 hmaj2
  exact ⟨memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum1),
    (summable_nat_add_iff m).mp (hsec2.congr fun k ↦ (by rw [norm_iterCreateSeq_add]))⟩

private def iterCreateOpOnExpVec (f g : H) (m : ℕ) : SymmetricFock.SymFock H :=
  ⟨iterCreateSeq f g m, (iterCreateSeq_memℓp f g m).1⟩

private lemma iterCreateOpOnExpVec_apply (f g : H) (m n : ℕ) :
    iterCreateOpOnExpVec f g m n = iterCreateSeq f g m n := rfl

private lemma iterCreateOpOnExpVec_apply_of_le (f g : H) {m n : ℕ} (h : m ≤ n) :
    iterCreateOpOnExpVec f g m n =
      castSymSector (Nat.sub_add_cancel h)
        (iterCreateSector f m (n - m) (SymmetricFock.expVec g (n - m))) := by
  rw [iterCreateOpOnExpVec_apply]; dsimp only [iterCreateSeq]; rw [dite_eq_left h]

private lemma iterCreateOpOnExpVec_apply_of_lt (f g : H) {m n : ℕ} (h : n < m) :
    iterCreateOpOnExpVec f g m n = 0 := by
  rw [iterCreateOpOnExpVec_apply]; dsimp only [iterCreateSeq]; rw [dite_eq_right (not_le_of_gt h)]

private lemma iterCreateOpOnExpVec_zero (f g : H) :
    iterCreateOpOnExpVec f g 0 = SymmetricFock.expVec g := by
  refine lp.ext (funext fun n ↦ ?_)
  change iterCreateOpOnExpVec f g 0 n = SymmetricFock.expVec g n
  rw [iterCreateOpOnExpVec_apply_of_le f g (Nat.zero_le n)]
  have hid : ∀ k (h : k + 0 = n), k = n →
      castSymSector h (iterCreateSector f 0 k (SymmetricFock.expVec g k)) =
        SymmetricFock.expVec g n := fun k h hk ↦ by subst hk; rfl
  exact hid (n - 0) (Nat.sub_add_cancel (Nat.zero_le n)) (Nat.sub_zero n)

private lemma iterCreateOpOnExpVec_mem_numberOpSqrt_domain (f g : H) (m : ℕ) :
    iterCreateOpOnExpVec f g m ∈ (SymmetricFock.numberOpSqrt (H := H)).domain := by
  rw [SymmetricFock.mem_numberOpSqrt_domain_iff]; exact (iterCreateSeq_memℓp f g m).2

private lemma createOp_iterCreateOpOnExpVec (f g : H) (m : ℕ) :
    SymmetricFock.createOp f ⟨iterCreateOpOnExpVec f g m,
        (SymmetricFock.createOp_domain f).symm ▸
          iterCreateOpOnExpVec_mem_numberOpSqrt_domain f g m⟩ =
      iterCreateOpOnExpVec f g (m + 1) := by
  refine lp.ext (funext fun n ↦ ?_)
  have hdom : (⟨iterCreateOpOnExpVec f g m,
        (SymmetricFock.createOp_domain f).symm ▸
          iterCreateOpOnExpVec_mem_numberOpSqrt_domain f g m⟩ :
        (SymmetricFock.createOp f).domain) =
      ⟨iterCreateOpOnExpVec f g m, iterCreateOpOnExpVec_mem_numberOpSqrt_domain f g m⟩ :=
    Subtype.ext rfl
  change SymmetricFock.createOp f ⟨iterCreateOpOnExpVec f g m, _⟩ n =
    iterCreateOpOnExpVec f g (m + 1) n
  rw [hdom]
  cases n with
  | zero => erw [SymmetricFock.createOp_apply_zero]
  | succ r =>
    erw [SymmetricFock.createOp_apply_succ]
    by_cases hm : m ≤ r
    · have hm1 : m + 1 ≤ r + 1 := Nat.succ_le_succ hm
      rw [iterCreateOpOnExpVec_apply_of_le f g hm, iterCreateOpOnExpVec_apply_of_le f g hm1,
        createSector_castSymSector]
      have hsub : r + 1 - (m + 1) = r - m := Nat.succ_sub_succ r m
      have hid : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (h1 : k₁ + m + 1 = r + 1)
          (h2 : k₂ + (m + 1) = r + 1),
          castSymSector h1 (SymmetricFock.createSector (k₁ + m) f
            (iterCreateSector f m k₁ (SymmetricFock.expVec g k₁))) =
          castSymSector h2 (iterCreateSector f (m + 1) k₂ (SymmetricFock.expVec g k₂)) := by
        rintro k _ rfl _ _; rfl
      exact hid (r - m) (r + 1 - (m + 1)) hsub.symm _ _
    · have hlt : r < m := lt_of_not_ge hm
      rw [iterCreateOpOnExpVec_apply_of_lt f g hlt, map_zero,
        iterCreateOpOnExpVec_apply_of_lt f g (Nat.succ_lt_succ hlt)]

private lemma symFock_norm_sq_eq_tsum (Ψ : SymmetricFock.SymFock H) :
    ‖Ψ‖ ^ 2 = ∑' n : ℕ, ‖Ψ n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) Ψ
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma norm_sq_iterCreateOpOnExpVec_inv_fac_le (f g : H) (m : ℕ) :
    ‖((m.factorial : ℂ)⁻¹) • iterCreateOpOnExpVec f g m‖ ^ 2 ≤
      ((2 * ‖f‖ ^ 2) ^ m / (m.factorial : ℝ)) * Real.exp (2 * ‖g‖ ^ 2) := by
  have hfact_m : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr m.factorial_pos
  have hterm : ∀ n : ℕ, ‖(((m.factorial : ℂ)⁻¹) • iterCreateOpOnExpVec f g m) n‖ ^ 2 =
      (m.factorial : ℝ)⁻¹ ^ 2 * ‖iterCreateSeq f g m n‖ ^ 2 := fun n ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_natCast, mul_pow,
      iterCreateOpOnExpVec_apply]
  have hs_all : Summable (fun n : ℕ ↦ (m.factorial : ℝ)⁻¹ ^ 2 * ‖iterCreateSeq f g m n‖ ^ 2) := by
    have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp
      (iterCreateSeq_memℓp f g m).1
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h.mul_left _
  rw [symFock_norm_sq_eq_tsum, tsum_congr hterm, ← hs_all.sum_add_tsum_nat_add m]
  have hfin0 : ∑ n ∈ Finset.range m, (m.factorial : ℝ)⁻¹ ^ 2 * ‖iterCreateSeq f g m n‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [← iterCreateOpOnExpVec_apply,
        iterCreateOpOnExpVec_apply_of_lt f g (Finset.mem_range.mp hn), norm_zero,
        zero_pow two_ne_zero, mul_zero]
  rw [hfin0, zero_add]
  have hbd_k : ∀ k : ℕ, (m.factorial : ℝ)⁻¹ ^ 2 * ‖iterCreateSeq f g m (k + m)‖ ^ 2 ≤
      ((2 * ‖f‖ ^ 2) ^ m / (m.factorial : ℝ)) * ((2 * ‖g‖ ^ 2) ^ k / (k.factorial : ℝ)) := by
    intro k; rw [norm_iterCreateSeq_add]
    calc (m.factorial : ℝ)⁻¹ ^ 2 * ‖iterCreateSector f m k (SymmetricFock.expVec g k)‖ ^ 2
        ≤ (m.factorial : ℝ)⁻¹ ^ 2 *
            (((m.factorial : ℝ) * (2 * ‖f‖ ^ 2) ^ m) * ((2 * ‖g‖ ^ 2) ^ k / (k.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left (norm_sq_iterCreateSector_expVec_le f g m k) (sq_nonneg _)
      _ = ((2 * ‖f‖ ^ 2) ^ m / (m.factorial : ℝ)) * ((2 * ‖g‖ ^ 2) ^ k / (k.factorial : ℝ)) := by
          field_simp [hfact_m.ne']
  have hsum_g : HasSum (fun k : ℕ ↦ (2 * ‖g‖ ^ 2) ^ k / (k.factorial : ℝ))
      (Real.exp (2 * ‖g‖ ^ 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (2 * ‖g‖ ^ 2)
  have hsm : HasSum (fun k : ℕ ↦ ((2 * ‖f‖ ^ 2) ^ m / (m.factorial : ℝ)) *
      ((2 * ‖g‖ ^ 2) ^ k / (k.factorial : ℝ)))
      (((2 * ‖f‖ ^ 2) ^ m / (m.factorial : ℝ)) * Real.exp (2 * ‖g‖ ^ 2)) :=
    hsum_g.mul_left ((2 * ‖f‖ ^ 2) ^ m / (m.factorial : ℝ))
  have hs_shift : Summable (fun k : ℕ ↦
      (m.factorial : ℝ)⁻¹ ^ 2 * ‖iterCreateSeq f g m (k + m)‖ ^ 2) :=
    (summable_nat_add_iff m).mpr hs_all
  exact (Summable.tsum_le_tsum hbd_k hs_shift hsm.summable).trans_eq hsm.tsum_eq

private lemma hasSum_exp_createOp_expVec (f g : H) :
    HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹) • iterCreateOpOnExpVec f g m)
      (SymmetricFock.expVec (g + f)) := by
  have hnorm_sum : Summable (fun m : ℕ ↦ ‖((m.factorial : ℂ)⁻¹) • iterCreateOpOnExpVec f g m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      refine (Real.sqrt_le_sqrt (norm_sq_iterCreateOpOnExpVec_inv_fac_le f g m)).trans_eq ?_
      have hnum : (2 * ‖f‖ ^ 2) ^ m = ((Real.sqrt 2 * ‖f‖) ^ m) ^ 2 := by
        calc (2 * ‖f‖ ^ 2) ^ m = ((Real.sqrt 2) ^ 2 * ‖f‖ ^ 2) ^ m := by
              rw [Real.sq_sqrt (by norm_num)]
          _ = ((Real.sqrt 2 * ‖f‖) ^ 2) ^ m := by rw [← mul_pow]
          _ = ((Real.sqrt 2 * ‖f‖) ^ m) ^ 2 := (pow_sq_eq_sq_pow _ _).symm
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), hnum,
        Real.sqrt_sq (by positivity)])
      ((summable_pow_div_sqrt_factorial_bch (by positivity : 0 ≤ Real.sqrt 2 * ‖f‖)).mul_right
        (Real.sqrt (Real.exp (2 * ‖g‖ ^ 2))))
  obtain ⟨L, hL⟩ := hnorm_sum.of_norm
  have hL_eq : L = SymmetricFock.expVec (g + f) := by
    refine lp.ext (funext fun N ↦ ?_)
    have hL_N := (hL.mapL (lp.evalCLM ℂ (SymmetricFock.SymSector H) 2 N)).unique
      (hasSum_sum_of_ne_finset_zero (s := Finset.range (N + 1)) fun m hm ↦ by
        rw [Finset.mem_range, not_lt] at hm
        change (((m.factorial : ℂ)⁻¹) • iterCreateOpOnExpVec f g m) N = 0
        rw [lp.coeFn_smul, Pi.smul_apply, iterCreateOpOnExpVec_apply_of_lt f g hm, smul_zero])
    change (lp.evalCLM ℂ (SymmetricFock.SymSector H) 2 N) L = SymmetricFock.expVec (g + f) N
    rw [hL_N]
    refine SymmetricFock.eq_of_inner_symPow_right fun u ↦ ?_
    rw [sum_inner, SymmetricFock.expVec_apply, inner_smul_left, Complex.conj_ofReal,
      SymmetricFock.inner_symPow, inner_add_left]
    have hterm_inner : ∀ m ∈ Finset.range (N + 1),
        ⟪(lp.evalCLM ℂ (SymmetricFock.SymSector H) 2 N)
            (((m.factorial : ℂ)⁻¹) • iterCreateOpOnExpVec f g m),
          SymmetricFock.symPow N u⟫_ℂ =
          (((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
            ((Nat.choose N m : ℂ) * ⟪f, u⟫_ℂ ^ m * ⟪g, u⟫_ℂ ^ (N - m)) := fun m hm ↦ by
      have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [map_smul, inner_smul_left, map_inv₀, Complex.conj_natCast]
      change ((m.factorial : ℂ)⁻¹) *
        ⟪iterCreateOpOnExpVec f g m N, SymmetricFock.symPow N u⟫_ℂ = _
      have hcast_in : ∀ (k : ℕ) (hk : k + m = N) (ψ : SymmetricFock.SymSector H (k + m)),
          ⟪castSymSector hk ψ, SymmetricFock.symPow N u⟫_ℂ =
            ⟪ψ, SymmetricFock.symPow (k + m) u⟫_ℂ := fun k hk ψ ↦ by subst hk; rfl
      rw [iterCreateOpOnExpVec_apply_of_le f g hmN, hcast_in (N - m) (Nat.sub_add_cancel hmN),
        iterCreateSector_adjoint_symPow, SymmetricFock.expVec_apply, inner_smul_left,
        Complex.conj_ofReal, SymmetricFock.inner_symPow]
      have hfac_eq : (N.factorial : ℝ) =
          (m.factorial : ℝ) * ((N - m).factorial : ℝ) * (Nat.choose N m : ℝ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hmN).symm.trans (by ring)
      have hsqrt_rel : (m.factorial : ℝ)⁻¹ *
          (Real.sqrt (N.factorial : ℝ) / Real.sqrt ((N - m).factorial : ℝ)) *
          (Real.sqrt ((N - m).factorial : ℝ))⁻¹ =
          (Real.sqrt (N.factorial : ℝ))⁻¹ * (Nat.choose N m : ℝ) := by
        have h1 : (0 : ℝ) < (N - m).factorial := Nat.cast_pos.mpr (N - m).factorial_pos
        have h2 : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr m.factorial_pos
        have h3 : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr N.factorial_pos
        have hs3 : Real.sqrt (N.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.mpr h3).ne'
        refine mul_right_cancel₀ hs3 ?_
        calc ((m.factorial : ℝ)⁻¹ *
              (Real.sqrt (N.factorial : ℝ) / Real.sqrt ((N - m).factorial : ℝ)) *
              (Real.sqrt ((N - m).factorial : ℝ))⁻¹) * Real.sqrt (N.factorial : ℝ)
            = (m.factorial : ℝ)⁻¹ *
                (Real.sqrt (N.factorial : ℝ) * Real.sqrt (N.factorial : ℝ)) *
                (Real.sqrt ((N - m).factorial : ℝ) *
                  Real.sqrt ((N - m).factorial : ℝ))⁻¹ := by
                rw [mul_inv]; ring
          _ = (m.factorial : ℝ)⁻¹ * (N.factorial : ℝ) * ((N - m).factorial : ℝ)⁻¹ := by
                rw [Real.mul_self_sqrt h3.le, Real.mul_self_sqrt h1.le]
          _ = (Nat.choose N m : ℝ) := by rw [hfac_eq]; field_simp [h1.ne', h2.ne']
          _ = ((Real.sqrt (N.factorial : ℝ))⁻¹ * (Nat.choose N m : ℝ)) *
                Real.sqrt (N.factorial : ℝ) := by
                rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hs3, one_mul]
      rw [Nat.sub_add_cancel hmN]
      have hcoeff_r : (m.factorial : ℝ)⁻¹ *
          ((Real.sqrt (N.factorial : ℝ) / Real.sqrt ((N - m).factorial : ℝ)) *
            (Real.sqrt ((N - m).factorial : ℝ))⁻¹) =
          (Real.sqrt (N.factorial : ℝ))⁻¹ * (Nat.choose N m : ℝ) := by
        simpa only [mul_assoc] using hsqrt_rel
      have hcoeff : ((m.factorial : ℂ)⁻¹) *
          (((Real.sqrt (N.factorial : ℝ) / Real.sqrt ((N - m).factorial : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt ((N - m).factorial : ℝ))⁻¹ : ℝ)) =
          (((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ) : ℂ) * (Nat.choose N m : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, hcoeff_r, Complex.ofReal_mul, Complex.ofReal_natCast]
      calc ((m.factorial : ℂ)⁻¹) *
            (((Real.sqrt (N.factorial : ℝ) / Real.sqrt ((N - m).factorial : ℝ) : ℝ) : ℂ) *
              ⟪f, u⟫_ℂ ^ m *
              (((Real.sqrt ((N - m).factorial : ℝ))⁻¹ : ℝ) * ⟪g, u⟫_ℂ ^ (N - m)))
          = (((m.factorial : ℂ)⁻¹) *
              (((Real.sqrt (N.factorial : ℝ) / Real.sqrt ((N - m).factorial : ℝ) : ℝ) : ℂ) *
                ((Real.sqrt ((N - m).factorial : ℝ))⁻¹ : ℝ))) *
              (⟪f, u⟫_ℂ ^ m * ⟪g, u⟫_ℂ ^ (N - m)) := by ring
        _ = (((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
              ((Nat.choose N m : ℂ) * ⟪f, u⟫_ℂ ^ m * ⟪g, u⟫_ℂ ^ (N - m)) := by
            rw [hcoeff]; ring
    rw [Finset.sum_congr rfl hterm_inner, ← Finset.mul_sum]
    congr 1; rw [add_comm ⟪g, u⟫_ℂ ⟪f, u⟫_ℂ, add_pow]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rwa [hL_eq] at hL

end SymExpSeries

/-- Iterated collective creation $(C_f^\dagger)^m$ applied to `bosonExpVec g`. -/
def iterCreateOfOnBosonExpVec (f g : lp (fun _ : Nat.Primes ↦ ℂ) 2) (m : ℕ) : BosonFock :=
  bosonFockSymFockEquiv.symm (iterCreateOpOnExpVec f g m)

private lemma iterCreateOfOnBosonExpVec_def (f g : lp (fun _ : Nat.Primes ↦ ℂ) 2) (m : ℕ) :
    iterCreateOfOnBosonExpVec f g m =
      bosonFockSymFockEquiv.symm (iterCreateOpOnExpVec f g m) := rfl

theorem iterCreateOfOnBosonExpVec_zero (f g : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    iterCreateOfOnBosonExpVec f g 0 = bosonExpVec g := by
  rw [iterCreateOfOnBosonExpVec_def, iterCreateOpOnExpVec_zero,
    ← bosonFockSymFockEquiv_bosonExpVec g, bosonFockSymFockEquiv.symm_apply_apply]

theorem iterCreateOfOnBosonExpVec_mem_numberSqrtDomain (f g : lp (fun _ : Nat.Primes ↦ ℂ) 2)
    (m : ℕ) : iterCreateOfOnBosonExpVec f g m ∈ numberSqrtDomain := by
  rw [iterCreateOfOnBosonExpVec_def, mem_numberSqrtDomain_iff_symFock,
    bosonFockSymFockEquiv.apply_symm_apply]
  exact iterCreateOpOnExpVec_mem_numberOpSqrt_domain f g m

theorem collectiveCreateOf_iterCreateOfOnBosonExpVec (f g : lp (fun _ : Nat.Primes ↦ ℂ) 2)
    (m : ℕ) :
    collectiveCreateOf f ⟨iterCreateOfOnBosonExpVec f g m,
        (collectiveCreateOf_domain f).symm ▸
          iterCreateOfOnBosonExpVec_mem_numberSqrtDomain f g m⟩ =
      iterCreateOfOnBosonExpVec f g (m + 1) := by
  rw [collectiveCreateOf_apply]
  have hdom : (⟨bosonFockSymFockEquiv (iterCreateOfOnBosonExpVec f g m),
        (SymmetricFock.createOp_domain f).symm ▸
          (mem_numberSqrtDomain_iff_symFock _).mp
            (iterCreateOfOnBosonExpVec_mem_numberSqrtDomain f g m)⟩ :
        (SymmetricFock.createOp f).domain) =
      ⟨iterCreateOpOnExpVec f g m,
        (SymmetricFock.createOp_domain f).symm ▸
          iterCreateOpOnExpVec_mem_numberOpSqrt_domain f g m⟩ := by
    apply Subtype.ext; dsimp only
    rw [iterCreateOfOnBosonExpVec_def, bosonFockSymFockEquiv.apply_symm_apply]
  erw [hdom]
  rw [createOp_iterCreateOpOnExpVec f g m, iterCreateOfOnBosonExpVec_def]

theorem hasSum_exp_collectiveCreateOf_bosonExpVec (f g : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹) • iterCreateOfOnBosonExpVec f g m)
      (bosonExpVec (g + f)) := by
  have h := (hasSum_exp_createOp_expVec f g).mapL
    bosonFockSymFockEquiv.symm.toLinearIsometry.toContinuousLinearMap
  have hmap : ∀ x, bosonFockSymFockEquiv.symm.toLinearIsometry.toContinuousLinearMap x =
      bosonFockSymFockEquiv.symm x := fun _ ↦ rfl
  simp_rw [hmap] at h
  rw [← bosonFockSymFockEquiv_bosonExpVec (g + f), bosonFockSymFockEquiv.symm_apply_apply] at h
  exact h.congr_fun fun m ↦ by rw [map_smul, iterCreateOfOnBosonExpVec_def]

theorem hasSum_exp_neg_collectiveAnnihilOf_bosonExpVec (f g : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹) • ((-⟪f, g⟫_ℂ) ^ m • bosonExpVec g))
      (Complex.exp (-⟪f, g⟫_ℂ) • bosonExpVec g) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (-⟪f, g⟫_ℂ)).smul_const (bosonExpVec g)
  rw [← Complex.exp_eq_exp_ℂ] at h
  exact h.congr_fun fun m ↦ by rw [div_eq_inv_mul, smul_smul]

/-- Normal-ordered BCH identity on coherent vectors `bosonExpVec g`:
$D_f\,\mathrm{bosonExpVec}(g) = e^{-\|f\|^2 / 2} \exp(C_f^\dagger) \exp(-C_f)\,
\mathrm{bosonExpVec}(g)$. -/
theorem displacementOpOf_eq_bch_bosonExpVec (f g : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    displacementOpOf f (bosonExpVec g) =
      (Real.exp (-‖f‖ ^ 2 / 2) : ℂ) • (Complex.exp (-⟪f, g⟫_ℂ) •
        ∑' m : ℕ, ((m.factorial : ℂ)⁻¹) • iterCreateOfOnBosonExpVec f g m) := by
  rw [(hasSum_exp_collectiveCreateOf_bosonExpVec f g).tsum_eq,
    displacementOpOf_bosonExpVec, smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; congr 1; push_cast; ring

/-- Normal-ordered Baker–Campbell–Hausdorff expansion for $D_s$ on any
coherent vector `bosonExpVec g`:
$D_s\,\mathrm{bosonExpVec}(g) = e^{-P_1(2\sigma)/2} \exp(C_s^\dagger) \exp(-C_s)\,
\mathrm{bosonExpVec}(g)$. -/
theorem displacementOp_eq_bch_bosonExpVec {s : ℂ} (hs : 1 / 2 < s.re)
    (g : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    displacementOp s hs (bosonExpVec g) =
      (Real.exp (-Real.primeZeta (2 * s.re) / 2) : ℂ) •
        (Complex.exp (-⟪ampConj s hs, g⟫_ℂ) •
          ∑' m : ℕ, ((m.factorial : ℂ)⁻¹) • iterCreateOfOnBosonExpVec (ampConj s hs) g m) := by
  rw [displacementOp_apply, displacementOpOf_eq_bch_bosonExpVec, norm_sq_ampConj hs]

end BCH

end Papers.arxiv_2412_05991

end
