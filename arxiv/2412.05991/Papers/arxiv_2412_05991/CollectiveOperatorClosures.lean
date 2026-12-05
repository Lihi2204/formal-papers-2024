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

public import Papers.arxiv_2412_05991.CollectiveOperatorSectors

/-!
# Maximal Closed Extensions and Mutual Adjointness of Collective Operators

Formalizes Corollary 1 (`\label{cor_C_closed}`, first assertion) and the remark counterexample
in Section 3 of `arXiv:2412.05991v1` (lines 527–564) under standard Lean axioms:

* Maximal Fock-space domains and extensions `createMax`, `annihilMax` on `SymmetricFock.SymFock`,
  with `(annihilOp f)† = createMax f = (createOp f).closure` and `(createOp f)† = annihilMax f =
  (annihilOp f).closure`.
* Explicit closure domain characterizations and mutual adjointness
  `(C_f^\dagger)^{\mathrm{cl}\,\dagger} = C_f^{\mathrm{cl}}` for general `f`, unweighted $C_s,
  C_s^\dagger$ ($\mathrm{Re}(s) > 1/2$), and weighted $C_{s, z}, C_{s, z}^\dagger$.
* Prime-power ket expansion $C_s^\dagger |p^n\rangle$ and `remark_ideal_gas_creation_counterexample`
  disproving the $\sqrt{n+1}$ factor claimed in the ideal-gas remark on $|q p^n\rangle$ ($q \ne p$).

## Formalization Notes

- In Section 3 (Remark, lines 557–561 of `arXiv:2412.05991v1`), the remark states that the
  standard symmetric-Fock creation operator $a^*(f)$ at $f_q = q^{-s^*}$ satisfies
  $a^*(f)|p^n\rangle = \sqrt{n+1}\sum_q q^{-s^*}|qp^n\rangle$ and therefore differs from
  $C_s^\dagger |p^n\rangle$. Under `bosonFockSymFockEquiv`,
  `SymmetricFock.createOp (ampConj s hs)` coincides identically with `collectiveCreate s hs`
  (`unitaryConj_collectiveCreate`), so for $q \ne p$ the $|qp^n\rangle$ coefficient is
  $q^{-s^*}$ rather than $\sqrt{n+1}\,q^{-s^*}$ (`remark_ideal_gas_creation_counterexample`).
-/

public section

noncomputable section

open Complex Filter Finset PaperLib Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2412_05991

/-! ### Maximal closed extensions and mutual adjointness -/

private lemma symFock_dense_numberOpSqrt_domain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    Dense ((SymmetricFock.numberOpSqrt (H := H)).domain : Set (SymmetricFock.SymFock H)) :=
  SymmetricFock.dense_finiteParticleSubmodule.mono fun _ hΨ ↦
    (SymmetricFock.mem_numberOpSqrt_domain_iff _).mpr <|
      summable_of_ne_finset_zero
        (s := (SymmetricFock.mem_finiteParticleSubmodule_iff.mp hΨ).toFinset) fun n hn ↦ by
          have hn' := mt (SymmetricFock.mem_finiteParticleSubmodule_iff.mp hΨ).mem_toFinset.mpr hn
          simp only [Set.mem_ofPred_eq, not_not] at hn'; simp [hn']

private lemma sectorIncl_mem_numberOpSqrt_domain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (n : ℕ) (ψ : SymmetricFock.SymSector H n) :
    SymmetricFock.sectorIncl n ψ ∈ (SymmetricFock.numberOpSqrt (H := H)).domain := by
  rw [SymmetricFock.mem_numberOpSqrt_domain_iff]
  refine summable_of_ne_finset_zero (s := {n}) fun m hm ↦ ?_
  rw [Finset.mem_singleton] at hm
  rw [SymmetricFock.sectorIncl_apply_of_ne hm, norm_zero, zero_pow two_ne_zero, mul_zero]

private lemma annihilOp_sectorIncl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : H) (n : ℕ) (ψ : SymmetricFock.SymSector H (n + 1)) :
    SymmetricFock.annihilOp f
        ⟨SymmetricFock.sectorIncl (n + 1) ψ, sectorIncl_mem_numberOpSqrt_domain (n + 1) ψ⟩ =
      SymmetricFock.sectorIncl n (SymmetricFock.annihilSector n f ψ) := by
  ext m; erw [SymmetricFock.annihilOp_apply]; by_cases hmn : m = n
  · subst hmn; rw [SymmetricFock.sectorIncl_apply_same, SymmetricFock.sectorIncl_apply_same]
  · rw [SymmetricFock.sectorIncl_apply_of_ne hmn,
      SymmetricFock.sectorIncl_apply_of_ne (Nat.succ_ne_succ_iff.mpr hmn), map_zero]

private lemma createOp_sectorIncl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : H) (n : ℕ) (ψ : SymmetricFock.SymSector H n) :
    SymmetricFock.createOp f
        ⟨SymmetricFock.sectorIncl n ψ, sectorIncl_mem_numberOpSqrt_domain n ψ⟩ =
      SymmetricFock.sectorIncl (n + 1) (SymmetricFock.createSector n f ψ) := by
  ext m; cases m with
  | zero => erw [SymmetricFock.createOp_apply_zero]
  | succ k =>
    erw [SymmetricFock.createOp_apply_succ]; by_cases hkn : k = n
    · subst hkn; rw [SymmetricFock.sectorIncl_apply_same, SymmetricFock.sectorIncl_apply_same]
    · rw [SymmetricFock.sectorIncl_apply_of_ne (Nat.succ_ne_succ_iff.mpr hkn),
        SymmetricFock.sectorIncl_apply_of_ne hkn, map_zero]

private def createMaxDomain {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : H) : Submodule ℂ (SymmetricFock.SymFock H) where
  carrier := { Ψ | Summable (fun k : ℕ ↦ ‖SymmetricFock.createSector k f (Ψ k)‖ ^ 2) }
  zero_mem' := by simp
  add_mem' {Ψ Φ} hΨ hΦ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((hΨ.mul_left 2).add (hΦ.mul_left 2))
    rw [lp.coeFn_add, Pi.add_apply, map_add]
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (SymmetricFock.createSector k f (Ψ k))
        (SymmetricFock.createSector k f (Φ k))) 2
    nlinarith [sq_nonneg (‖SymmetricFock.createSector k f (Ψ k)‖ -
      ‖SymmetricFock.createSector k f (Φ k)‖)]
  smul_mem' c {Ψ} hΨ := (hΨ.mul_left (‖c‖ ^ 2)).congr fun k ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, map_smul, norm_smul, mul_pow]

private def createMax {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f : H) :
    SymmetricFock.SymFock H →ₗ.[ℂ] SymmetricFock.SymFock H where
  domain := createMaxDomain f
  toFun :=
    { toFun := fun Ψ ↦ SymmetricFock.mkFockVec (SymmetricFock.createSeq f (Ψ : _)) <| by
        rw [← summable_nat_add_iff 1]; exact Ψ.2
      map_add' := fun Ψ Φ ↦ lp.ext (funext fun n ↦ by
        cases n with
        | zero => exact (add_zero 0).symm
        | succ m => exact map_add (SymmetricFock.createSector m f) (Ψ.1 m) (Φ.1 m))
      map_smul' := fun c Ψ ↦ lp.ext (funext fun n ↦ by
        cases n with
        | zero => exact (smul_zero c).symm
        | succ m => exact map_smul (SymmetricFock.createSector m f) c (Ψ.1 m)) }

private def annihilMaxDomain {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : H) : Submodule ℂ (SymmetricFock.SymFock H) where
  carrier := { Φ | Summable (fun k : ℕ ↦ ‖SymmetricFock.annihilSector k f (Φ (k + 1))‖ ^ 2) }
  zero_mem' := by simp
  add_mem' {Ψ Φ} hΨ hΦ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((hΨ.mul_left 2).add (hΦ.mul_left 2))
    rw [lp.coeFn_add, Pi.add_apply, map_add]
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (SymmetricFock.annihilSector k f (Ψ (k + 1)))
        (SymmetricFock.annihilSector k f (Φ (k + 1)))) 2
    nlinarith [sq_nonneg (‖SymmetricFock.annihilSector k f (Ψ (k + 1))‖ -
      ‖SymmetricFock.annihilSector k f (Φ (k + 1))‖)]
  smul_mem' c {Φ} hΦ := (hΦ.mul_left (‖c‖ ^ 2)).congr fun k ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, map_smul, norm_smul, mul_pow]

private def annihilMax {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f : H) :
    SymmetricFock.SymFock H →ₗ.[ℂ] SymmetricFock.SymFock H where
  domain := annihilMaxDomain f
  toFun :=
    { toFun := fun Φ ↦
        SymmetricFock.mkFockVec (fun k : ℕ ↦ SymmetricFock.annihilSector k f (Φ.1 (k + 1))) Φ.2
      map_add' := fun Ψ Φ ↦ lp.ext (funext fun k ↦
        map_add (SymmetricFock.annihilSector k f) (Ψ.1 (k + 1)) (Φ.1 (k + 1)))
      map_smul' := fun c Φ ↦ lp.ext (funext fun k ↦
        map_smul (SymmetricFock.annihilSector k f) c (Φ.1 (k + 1))) }

private lemma adjoint_annihilOp_eq_createMax {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (f : H) :
    (SymmetricFock.annihilOp f)† = createMax f := by
  have hd : Dense ((SymmetricFock.annihilOp f).domain : Set (SymmetricFock.SymFock H)) :=
    symFock_dense_numberOpSqrt_domain
  refine le_antisymm ?_ ?_
  · refine LinearPMap.le_of_eqLocus_ge fun Ψ hΨ ↦ ?_
    set Χ : SymmetricFock.SymFock H := (SymmetricFock.annihilOp f)† ⟨Ψ, hΨ⟩
    have hfa := LinearPMap.adjoint_isFormalAdjoint hd ⟨Ψ, hΨ⟩
    have h0 : Χ 0 = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), ← SymmetricFock.inner_sectorIncl_right 0 (Χ 0) Χ,
        hfa ⟨SymmetricFock.sectorIncl 0 (Χ 0), sectorIncl_mem_numberOpSqrt_domain 0 _⟩]
      have ha0 : SymmetricFock.annihilOp f ⟨SymmetricFock.sectorIncl 0 (Χ 0),
          sectorIncl_mem_numberOpSqrt_domain 0 _⟩ = 0 := by
        ext m; erw [SymmetricFock.annihilOp_apply]
        rw [SymmetricFock.sectorIncl_apply_of_ne (Nat.succ_ne_zero m), map_zero]; rfl
      rw [ha0, inner_zero_right]
    have hsucc : ∀ k : ℕ, Χ (k + 1) = SymmetricFock.createSector k f (Ψ k) := fun k ↦ by
      rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
      set d := Χ (k + 1) - SymmetricFock.createSector k f (Ψ k)
      have h1 := hfa
        ⟨SymmetricFock.sectorIncl (k + 1) d, sectorIncl_mem_numberOpSqrt_domain (k + 1) d⟩
      rw [SymmetricFock.inner_sectorIncl_right, annihilOp_sectorIncl,
        SymmetricFock.inner_sectorIncl_right, ← SymmetricFock.inner_createSector_left] at h1
      rw [inner_sub_left, h1, sub_self]
    have hΨ_mem : Ψ ∈ (createMax f).domain := by
      have hs := (summable_nat_add_iff 1).mpr
        ((lp.memℓp Χ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
      exact hs.congr fun k ↦ by rw [hsucc k]
    refine ⟨hΨ, hΨ_mem, lp.ext (funext fun n ↦ ?_)⟩
    cases n with
    | zero => exact h0
    | succ k => exact hsucc k
  · refine LinearPMap.IsFormalAdjoint.le_adjoint hd ?_
    intro Ψ Φ
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
      (lp.summable_inner (𝕜 := ℂ) Ψ.1 (createMax f Φ)).tsum_eq_zero_add]
    have h0 : (createMax f Φ) 0 = 0 := rfl
    rw [h0, inner_zero_right, zero_add]
    refine tsum_congr fun k ↦ ?_
    erw [SymmetricFock.annihilOp_apply]
    exact (SymmetricFock.inner_createSector_right k f (Ψ.1 (k + 1)) (Φ.1 k)).symm

private lemma adjoint_createOp_eq_annihilMax {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (f : H) :
    (SymmetricFock.createOp f)† = annihilMax f := by
  have hd : Dense ((SymmetricFock.createOp f).domain : Set (SymmetricFock.SymFock H)) :=
    symFock_dense_numberOpSqrt_domain
  refine le_antisymm ?_ ?_
  · refine LinearPMap.le_of_eqLocus_ge fun Φ hΦ ↦ ?_
    set Χ : SymmetricFock.SymFock H := (SymmetricFock.createOp f)† ⟨Φ, hΦ⟩
    have hfa := LinearPMap.adjoint_isFormalAdjoint hd ⟨Φ, hΦ⟩
    have hcoord : ∀ k : ℕ, Χ k = SymmetricFock.annihilSector k f (Φ (k + 1)) := fun k ↦ by
      rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
      set d := Χ k - SymmetricFock.annihilSector k f (Φ (k + 1))
      have h1 := hfa ⟨SymmetricFock.sectorIncl k d, sectorIncl_mem_numberOpSqrt_domain k d⟩
      rw [SymmetricFock.inner_sectorIncl_right, createOp_sectorIncl,
        SymmetricFock.inner_sectorIncl_right, SymmetricFock.inner_createSector_right] at h1
      rw [inner_sub_left, h1, sub_self]
    have hΦ_mem : Φ ∈ (annihilMax f).domain := by
      have hs := (lp.memℓp Χ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
      exact hs.congr fun k ↦ by rw [hcoord k]
    exact ⟨hΦ, hΦ_mem, lp.ext (funext hcoord)⟩
  · refine LinearPMap.IsFormalAdjoint.le_adjoint hd ?_
    intro Ψ Φ
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
      (lp.summable_inner (𝕜 := ℂ) (SymmetricFock.createOp f Ψ) Φ.1).tsum_eq_zero_add]
    have h0 : (SymmetricFock.createOp f Ψ) 0 = 0 := by erw [SymmetricFock.createOp_apply_zero]
    rw [h0, inner_zero_left, zero_add]
    refine tsum_congr fun k ↦ ?_
    erw [SymmetricFock.createOp_apply_succ]
    exact SymmetricFock.inner_createSector_left k f (Ψ.1 k) (Φ.1 (k + 1))

private lemma closure_createOp_eq_createMax {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (f : H) :
    (SymmetricFock.createOp f).closure = createMax f := by
  have hle : SymmetricFock.createOp f ≤ createMax f :=
    ⟨fun Ψ hΨ ↦ by
      have hs := (lp.memℓp (SymmetricFock.createOp f ⟨Ψ, hΨ⟩)).summable
        (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
      exact ((summable_nat_add_iff 1).mpr hs).congr fun k ↦ by
        erw [SymmetricFock.createOp_apply_succ], fun _ _ h ↦ lp.ext (funext fun n ↦ by
      cases n with
      | zero => erw [SymmetricFock.createOp_apply_zero]
      | succ k =>
        erw [SymmetricFock.createOp_apply_succ]
        exact congrArg (fun Ψ : SymmetricFock.SymFock H ↦ SymmetricFock.createSector k f (Ψ k)) h)⟩
  have hcl_max : (createMax f).IsClosed := by
    rw [← adjoint_annihilOp_eq_createMax]
    exact LinearPMap.adjoint_isClosed symFock_dense_numberOpSqrt_domain
  refine le_antisymm (by simpa only [hcl_max.closure_eq] using hcl_max.isClosable.closure_mono hle)
    (LinearPMap.le_of_eqLocus_ge fun Ψ hΨ ↦ ?_)
  have hcr : (SymmetricFock.createOp f).IsClosable :=
    (SymmetricFock.createOp_isFormalAdjoint_annihilOp f).isClosable
      symFock_dense_numberOpSqrt_domain
  have hgraph : (Ψ, createMax f ⟨Ψ, hΨ⟩) ∈
      ((SymmetricFock.createOp f).closure.graph :
        Set (SymmetricFock.SymFock H × SymmetricFock.SymFock H)) := by
    rw [← hcr.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
    let u : ℕ → SymmetricFock.SymFock H := fun N ↦
      ∑ k ∈ Finset.range N, SymmetricFock.sectorIncl k (Ψ k)
    have hu_mem : ∀ N, u N ∈ (SymmetricFock.createOp f).domain := fun N ↦
      Submodule.sum_mem _ fun k _ ↦ sectorIncl_mem_numberOpSqrt_domain k (Ψ k)
    have hu_lim : Tendsto u atTop (𝓝 Ψ) :=
      (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) Ψ).tendsto_sum_nat
    have hcu_lim : Tendsto (fun N ↦ SymmetricFock.createOp f ⟨u N, hu_mem N⟩)
        atTop (𝓝 (createMax f ⟨Ψ, hΨ⟩)) := by
      have hhas := (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞)
        (createMax f ⟨Ψ, hΨ⟩)).tendsto_sum_nat
      have h0 : lp.single 2 0 (createMax f ⟨Ψ, hΨ⟩ 0) = 0 := by
        rw [show createMax f ⟨Ψ, hΨ⟩ 0 = 0 from rfl, lp.single_zero]
      have hshift : Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
          SymmetricFock.sectorIncl (k + 1) (SymmetricFock.createSector k f (Ψ k)))
          atTop (𝓝 (createMax f ⟨Ψ, hΨ⟩)) := by
        refine Tendsto.congr (fun N ↦ ?_) ((tendsto_add_atTop_iff_nat 1).mpr hhas)
        rw [Finset.sum_range_succ', h0, add_zero]; rfl
      have hcu : ∀ M : ℕ, ∀ hM : (∑ k ∈ Finset.range M, SymmetricFock.sectorIncl k (Ψ k)) ∈
          (SymmetricFock.createOp f).domain,
          SymmetricFock.createOp f ⟨∑ k ∈ Finset.range M, SymmetricFock.sectorIncl k (Ψ k), hM⟩ =
            ∑ k ∈ Finset.range M,
              SymmetricFock.sectorIncl (k + 1) (SymmetricFock.createSector k f (Ψ k)) := by
        intro M; induction M with
        | zero =>
          intro h0'
          have hz : (⟨∑ k ∈ Finset.range 0, SymmetricFock.sectorIncl k (Ψ k), h0'⟩ :
              (SymmetricFock.createOp f).domain) = 0 := Subtype.ext (by simp)
          change (SymmetricFock.createOp f).toFun _ = _
          rw [hz, map_zero]; simp
        | succ m ih =>
          intro hm
          have hmem_m : (∑ k ∈ Finset.range m, SymmetricFock.sectorIncl k (Ψ k)) ∈
              (SymmetricFock.createOp f).domain :=
            Submodule.sum_mem _ fun k _ ↦ sectorIncl_mem_numberOpSqrt_domain k (Ψ k)
          have hsplit : (⟨∑ k ∈ Finset.range (m + 1), SymmetricFock.sectorIncl k (Ψ k), hm⟩ :
              (SymmetricFock.createOp f).domain) =
              ⟨∑ k ∈ Finset.range m, SymmetricFock.sectorIncl k (Ψ k), hmem_m⟩ +
                ⟨SymmetricFock.sectorIncl m (Ψ m), sectorIncl_mem_numberOpSqrt_domain m (Ψ m)⟩ :=
            Subtype.ext (Finset.sum_range_succ _ m)
          change (SymmetricFock.createOp f).toFun _ = _
          rw [hsplit, map_add]
          change (SymmetricFock.createOp f ⟨_, hmem_m⟩ : SymmetricFock.SymFock H) +
            SymmetricFock.createOp f ⟨SymmetricFock.sectorIncl m (Ψ m),
              sectorIncl_mem_numberOpSqrt_domain m (Ψ m)⟩ = _
          rw [ih hmem_m, createOp_sectorIncl, Finset.sum_range_succ]
      refine hshift.congr fun N ↦ (hcu N (hu_mem N)).symm
    exact mem_closure_of_tendsto (hu_lim.prodMk_nhds hcu_lim)
      (Eventually.of_forall fun N ↦ (SymmetricFock.createOp f).mem_graph ⟨u N, hu_mem N⟩)
  obtain ⟨⟨y, hy⟩, hy_eq, hfy⟩ := ((SymmetricFock.createOp f).closure.mem_graph_iff).mp hgraph
  dsimp only at hy_eq hfy
  subst hy_eq
  exact ⟨hΨ, hy, hfy.symm⟩

private lemma closure_annihilOp_eq_annihilMax {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (f : H) :
    (SymmetricFock.annihilOp f).closure = annihilMax f := by
  have hcr : (SymmetricFock.createOp f).IsClosable :=
    (SymmetricFock.createOp_isFormalAdjoint_annihilOp f).isClosable
      symFock_dense_numberOpSqrt_domain
  have han : (SymmetricFock.annihilOp f).IsClosable :=
    (SymmetricFock.annihilOp_isFormalAdjoint_createOp f).isClosable
      symFock_dense_numberOpSqrt_domain
  rw [← han.adjoint_adjoint symFock_dense_numberOpSqrt_domain, adjoint_annihilOp_eq_createMax,
    ← closure_createOp_eq_createMax, hcr.adjoint_closure symFock_dense_numberOpSqrt_domain,
    adjoint_createOp_eq_annihilMax]

private lemma adjoint_unitaryConj {𝕜 H H' : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (U : H ≃ₗᵢ[𝕜] H') {T : H →ₗ.[𝕜] H} (hT : Dense (T.domain : Set H)) :
    (LinearPMap.unitaryConj U T)† = LinearPMap.unitaryConj U T† := by
  have hUT : Dense ((LinearPMap.unitaryConj U T).domain : Set H') :=
    (LinearPMap.dense_unitaryConj_domain_iff U T).mpr hT
  refine le_antisymm ?_
    ((LinearPMap.adjoint_isFormalAdjoint hT).unitaryConj (U := U) |>.symm.le_adjoint hUT)
  refine LinearPMap.le_of_eqLocus_ge fun y hy ↦ ?_
  set x₀ : H' := (LinearPMap.unitaryConj U T)† ⟨y, hy⟩
  have hfa := LinearPMap.adjoint_isFormalAdjoint hUT ⟨y, hy⟩
  have hwit : ∀ u : T.domain, ⟪U.symm x₀, (u : H)⟫_𝕜 = ⟪U.symm y, T u⟫_𝕜 := fun u ↦ by
    have h := hfa ⟨U (u : H), LinearPMap.map_mem_unitaryConj_domain U T u⟩
    rw [LinearPMap.unitaryConj_apply_map] at h
    rw [← U.inner_map_map (U.symm x₀) (u : H), U.apply_symm_apply, h,
      ← U.inner_map_map (U.symm y) (T u), U.apply_symm_apply]
  have hy_mem : U.symm y ∈ T†.domain := LinearPMap.mem_adjoint_domain_of_exists _ ⟨U.symm x₀, hwit⟩
  have hconj_mem : y ∈ (LinearPMap.unitaryConj U T†).domain :=
    (LinearPMap.mem_unitaryConj_domain_iff (U := U) (A := T†)).mpr hy_mem
  refine ⟨hy, hconj_mem, ?_⟩
  rw [LinearPMap.unitaryConj_apply, LinearPMap.adjoint_apply_eq hT
    ⟨U.symm y, (LinearPMap.mem_unitaryConj_domain_iff (U := U) (A := T†)).mp hconj_mem⟩ hwit,
    U.apply_symm_apply]

/-- Explicit closure domain characterization for `collectiveAnnihilOf f`. -/
theorem mem_closure_collectiveAnnihilOf_domain_iff (f : lp (fun _ : Nat.Primes ↦ ℂ) 2)
    (u : BosonFock) :
    u ∈ (collectiveAnnihilOf f).closure.domain ↔
      Summable (fun k : ℕ ↦ ‖collectiveAnnihilOfSector f k
        ⟨sectorProj (k + 1) u, sectorProj_mem_particleSector (k + 1) u⟩‖ ^ 2) := by
  have heq : LinearPMap.unitaryConj bosonFockSymFockEquiv (collectiveAnnihilOf f).closure =
      annihilMax f := by
    rw [← LinearPMap.closure_unitaryConj, unitaryConj_collectiveAnnihilOf,
      closure_annihilOp_eq_annihilMax]
  nth_rw 1 [← bosonFockSymFockEquiv.symm_apply_apply u]
  rw [← LinearPMap.mem_unitaryConj_domain_iff (U := bosonFockSymFockEquiv)
    (A := (collectiveAnnihilOf f).closure) (x := bosonFockSymFockEquiv u), heq]
  refine summable_congr fun k ↦ ?_
  have hs0 : (collectiveAnnihilOfSector f k
      ⟨sectorProj (k + 1) u, sectorProj_mem_particleSector (k + 1) u⟩ : BosonFock) =
      bosonFockSymFockEquiv.symm (SymmetricFock.sectorIncl k
        (SymmetricFock.annihilSector k f ((bosonFockSymFockEquiv u) (k + 1)))) := by
    rw [coe_collectiveAnnihilOfSector, collectiveAnnihilOf_apply]
    have hdom : (⟨bosonFockSymFockEquiv (sectorProj (k + 1) u),
        (mem_numberSqrtDomain_iff_symFock _).mp
          (collectiveAnnihilOf_domain f ▸
            particleSector_le_numberSqrtDomain (k + 1) (sectorProj_mem_particleSector (k + 1) u))⟩ :
          (SymmetricFock.annihilOp f).domain) =
        ⟨SymmetricFock.sectorIncl (k + 1) ((bosonFockSymFockEquiv u) (k + 1)),
          sectorIncl_mem_numberOpSqrt_domain (k + 1) _⟩ :=
      Subtype.ext (bosonFockSymFockEquiv_sectorProj u (k + 1))
    erw [hdom, annihilOp_sectorIncl]
  have hnorm : ‖collectiveAnnihilOfSector f k
      ⟨sectorProj (k + 1) u, sectorProj_mem_particleSector (k + 1) u⟩‖ =
      ‖SymmetricFock.annihilSector k f ((bosonFockSymFockEquiv u) (k + 1))‖ := by
    rw [← Submodule.norm_coe, hs0, LinearIsometryEquiv.norm_map, SymmetricFock.norm_sectorIncl]
  change ‖SymmetricFock.annihilSector k f ((bosonFockSymFockEquiv u) (k + 1))‖ ^ 2 = _
  rw [hnorm]

/-- Explicit closure domain characterization for `collectiveCreateOf f`. -/
theorem mem_closure_collectiveCreateOf_domain_iff (f : lp (fun _ : Nat.Primes ↦ ℂ) 2)
    (u : BosonFock) :
    u ∈ (collectiveCreateOf f).closure.domain ↔
      Summable (fun k : ℕ ↦ ‖collectiveCreateOfSector f k
        ⟨sectorProj k u, sectorProj_mem_particleSector k u⟩‖ ^ 2) := by
  have heq : LinearPMap.unitaryConj bosonFockSymFockEquiv (collectiveCreateOf f).closure =
      createMax f := by
    rw [← LinearPMap.closure_unitaryConj, unitaryConj_collectiveCreateOf,
      closure_createOp_eq_createMax]
  nth_rw 1 [← bosonFockSymFockEquiv.symm_apply_apply u]
  rw [← LinearPMap.mem_unitaryConj_domain_iff (U := bosonFockSymFockEquiv)
    (A := (collectiveCreateOf f).closure) (x := bosonFockSymFockEquiv u), heq]
  refine summable_congr fun k ↦ ?_
  have hs0 : (collectiveCreateOfSector f k
      ⟨sectorProj k u, sectorProj_mem_particleSector k u⟩ : BosonFock) =
      bosonFockSymFockEquiv.symm (SymmetricFock.sectorIncl (k + 1)
        (SymmetricFock.createSector k f ((bosonFockSymFockEquiv u) k))) := by
    rw [coe_collectiveCreateOfSector, collectiveCreateOf_apply]
    have hdom : (⟨bosonFockSymFockEquiv (sectorProj k u),
        (mem_numberSqrtDomain_iff_symFock _).mp
          (collectiveCreateOf_domain f ▸
            particleSector_le_numberSqrtDomain k (sectorProj_mem_particleSector k u))⟩ :
          (SymmetricFock.createOp f).domain) =
        ⟨SymmetricFock.sectorIncl k ((bosonFockSymFockEquiv u) k),
          sectorIncl_mem_numberOpSqrt_domain k _⟩ :=
      Subtype.ext (bosonFockSymFockEquiv_sectorProj u k)
    erw [hdom, createOp_sectorIncl]
  have hnorm : ‖collectiveCreateOfSector f k
      ⟨sectorProj k u, sectorProj_mem_particleSector k u⟩‖ =
      ‖SymmetricFock.createSector k f ((bosonFockSymFockEquiv u) k)‖ := by
    rw [← Submodule.norm_coe, hs0, LinearIsometryEquiv.norm_map, SymmetricFock.norm_sectorIncl]
  change ‖SymmetricFock.createSector k f ((bosonFockSymFockEquiv u) k)‖ ^ 2 = _
  rw [hnorm]

theorem numberSqrtDomain_le_closure_collectiveAnnihilOf (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    numberSqrtDomain ≤ (collectiveAnnihilOf f).closure.domain := by
  rw [← collectiveAnnihilOf_domain f]; exact (collectiveAnnihilOf f).le_closure.1

theorem numberSqrtDomain_le_closure_collectiveCreateOf (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    numberSqrtDomain ≤ (collectiveCreateOf f).closure.domain := by
  rw [← collectiveCreateOf_domain f]; exact (collectiveCreateOf f).le_closure.1

/-- Mutual adjointness `((collectiveCreateOf f).closure)† = (collectiveAnnihilOf f).closure`. -/
theorem adjoint_closure_collectiveCreateOf (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    ((collectiveCreateOf f).closure)† = (collectiveAnnihilOf f).closure := by
  have hd : Dense ((collectiveCreateOf f).domain : Set BosonFock) := by
    rw [collectiveCreateOf_domain]; exact dense_numberSqrtDomain
  rw [(isClosable_collectiveCreateOf f).adjoint_closure hd]
  have heq : LinearPMap.unitaryConj bosonFockSymFockEquiv (collectiveCreateOf f)† =
      LinearPMap.unitaryConj bosonFockSymFockEquiv (collectiveAnnihilOf f).closure := by
    rw [← adjoint_unitaryConj bosonFockSymFockEquiv hd,
      ← LinearPMap.closure_unitaryConj, unitaryConj_collectiveCreateOf,
      unitaryConj_collectiveAnnihilOf, adjoint_createOp_eq_annihilMax,
      closure_annihilOp_eq_annihilMax]
  simpa only [LinearPMap.unitaryConj_symm_unitaryConj] using
    congrArg (LinearPMap.unitaryConj bosonFockSymFockEquiv.symm) heq

/-- Mutual adjointness `((collectiveAnnihilOf f).closure)† = (collectiveCreateOf f).closure`. -/
theorem adjoint_closure_collectiveAnnihilOf (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    ((collectiveAnnihilOf f).closure)† = (collectiveCreateOf f).closure := by
  have hd : Dense ((collectiveAnnihilOf f).domain : Set BosonFock) := by
    rw [collectiveAnnihilOf_domain]; exact dense_numberSqrtDomain
  rw [(isClosable_collectiveAnnihilOf f).adjoint_closure hd]
  have heq : LinearPMap.unitaryConj bosonFockSymFockEquiv (collectiveAnnihilOf f)† =
      LinearPMap.unitaryConj bosonFockSymFockEquiv (collectiveCreateOf f).closure := by
    rw [← adjoint_unitaryConj bosonFockSymFockEquiv hd,
      ← LinearPMap.closure_unitaryConj, unitaryConj_collectiveAnnihilOf,
      unitaryConj_collectiveCreateOf, adjoint_annihilOp_eq_createMax,
      closure_createOp_eq_createMax]
  simpa only [LinearPMap.unitaryConj_symm_unitaryConj] using
    congrArg (LinearPMap.unitaryConj bosonFockSymFockEquiv.symm) heq

/-- Closure domain of $C_s$ (`\label{cor_C_closed}`, line 522). -/
theorem mem_closure_collectiveAnnihil_domain_iff {s : ℂ} (hs : 1 / 2 < s.re) (u : BosonFock) :
    u ∈ (collectiveAnnihil s hs).closure.domain ↔
      Summable (fun k : ℕ ↦ ‖collectiveAnnihilSector s hs k
        ⟨sectorProj (k + 1) u, sectorProj_mem_particleSector (k + 1) u⟩‖ ^ 2) := by
  rw [collectiveAnnihil_def]
  simp_rw [collectiveAnnihilSector_def]
  exact mem_closure_collectiveAnnihilOf_domain_iff (ampConj s hs) u

/-- Closure domain of $C_s^\dagger$ (`\label{cor_C_closed}`, line 522). -/
theorem mem_closure_collectiveCreate_domain_iff {s : ℂ} (hs : 1 / 2 < s.re) (u : BosonFock) :
    u ∈ (collectiveCreate s hs).closure.domain ↔
      Summable (fun k : ℕ ↦ ‖collectiveCreateSector s hs k
        ⟨sectorProj k u, sectorProj_mem_particleSector k u⟩‖ ^ 2) := by
  rw [collectiveCreate_def]
  simp_rw [collectiveCreateSector_def]
  exact mem_closure_collectiveCreateOf_domain_iff (ampConj s hs) u

theorem numberSqrtDomain_le_closure_collectiveAnnihil {s : ℂ} (hs : 1 / 2 < s.re) :
    numberSqrtDomain ≤ (collectiveAnnihil s hs).closure.domain := by
  rw [collectiveAnnihil_def]; exact numberSqrtDomain_le_closure_collectiveAnnihilOf (ampConj s hs)

theorem numberSqrtDomain_le_closure_collectiveCreate {s : ℂ} (hs : 1 / 2 < s.re) :
    numberSqrtDomain ≤ (collectiveCreate s hs).closure.domain := by
  rw [collectiveCreate_def]; exact numberSqrtDomain_le_closure_collectiveCreateOf (ampConj s hs)

/-- Corollary 1: $(C_s^\dagger)^{\mathrm{cl}\,\dagger} = C_s^{\mathrm{cl}}$
for all $\mathrm{Re}(s) > 1/2$. -/
theorem adjoint_closure_collectiveCreate {s : ℂ} (hs : 1 / 2 < s.re) :
    ((collectiveCreate s hs).closure)† = (collectiveAnnihil s hs).closure := by
  rw [collectiveCreate_def, collectiveAnnihil_def]
  exact adjoint_closure_collectiveCreateOf (ampConj s hs)

/-- Corollary 1:
$(C_s^{\mathrm{cl}})^\dagger = (C_s^\dagger)^{\mathrm{cl}}$ for all $\mathrm{Re}(s) > 1/2$. -/
theorem adjoint_closure_collectiveAnnihil {s : ℂ} (hs : 1 / 2 < s.re) :
    ((collectiveAnnihil s hs).closure)† = (collectiveCreate s hs).closure := by
  rw [collectiveAnnihil_def, collectiveCreate_def]
  exact adjoint_closure_collectiveAnnihilOf (ampConj s hs)

theorem mem_closure_weightedCollectiveAnnihil_domain_iff (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) (u : BosonFock) :
    u ∈ (weightedCollectiveAnnihil s z hz).closure.domain ↔
      Summable (fun k : ℕ ↦ ‖weightedCollectiveAnnihilSector s z hz k
        ⟨sectorProj (k + 1) u, sectorProj_mem_particleSector (k + 1) u⟩‖ ^ 2) := by
  rw [weightedCollectiveAnnihil_def]
  simp_rw [weightedCollectiveAnnihilSector_def]
  exact mem_closure_collectiveAnnihilOf_domain_iff (weightedPrimeAmpLp s z hz) u

theorem mem_closure_weightedCollectiveCreate_domain_iff (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) (u : BosonFock) :
    u ∈ (weightedCollectiveCreate s z hz).closure.domain ↔
      Summable (fun k : ℕ ↦ ‖weightedCollectiveCreateSector s z hz k
        ⟨sectorProj k u, sectorProj_mem_particleSector k u⟩‖ ^ 2) := by
  rw [weightedCollectiveCreate_def]
  simp_rw [weightedCollectiveCreateSector_def]
  exact mem_closure_collectiveCreateOf_domain_iff (weightedPrimeAmpLp s z hz) u

theorem adjoint_closure_weightedCollectiveCreate (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) :
    ((weightedCollectiveCreate s z hz).closure)† = (weightedCollectiveAnnihil s z hz).closure := by
  rw [weightedCollectiveCreate_def, weightedCollectiveAnnihil_def]
  exact adjoint_closure_collectiveCreateOf (weightedPrimeAmpLp s z hz)

theorem adjoint_closure_weightedCollectiveAnnihil (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2)) :
    ((weightedCollectiveAnnihil s z hz).closure)† = (weightedCollectiveCreate s z hz).closure := by
  rw [weightedCollectiveAnnihil_def, weightedCollectiveCreate_def]
  exact adjoint_closure_collectiveAnnihilOf (weightedPrimeAmpLp s z hz)

/-! ### Remark on ideal boson gas $a^*(f)$ and counterexample -/

/-- Exact action of $C_s^\dagger$ on a prime-power ket $|p^n\rangle$:
$C_s^\dagger |p^n\rangle = \sqrt{n+1}\,p^{-s^*}|p^{n+1}\rangle +
\sum_{q \ne p} q^{-s^*}|qp^n\rangle$. -/
theorem hasSum_collectiveCreate_ket_prime_pow {s : ℂ} (hs : 1 / 2 < s.re)
    (p : Nat.Primes) (n : ℕ) :
    HasSum (fun q : Nat.Primes ↦
      if q = p then
        (((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ (-star s)) • ket ((p : ℕ+) ^ (n + 1))
      else (q : ℂ) ^ (-star s) • ket ((q : ℕ+) * (p : ℕ+) ^ n))
      (collectiveCreate s hs
        ⟨ket ((p : ℕ+) ^ n),
          (collectiveCreate_domain s hs).symm ▸ ket_mem_numberSqrtDomain _⟩) := by
  refine (hasSum_collectiveCreate_ket hs ((p : ℕ+) ^ n)).congr_fun fun q ↦ ?_
  rw [createSite_ket, smul_smul, primeExp_prime_pow]; by_cases hqp : q = p
  · subst hqp
    simp only [ite_true, mul_comm ((q : ℕ+) ^ n) (q : ℕ+), ← pow_succ',
      mul_comm ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ), Nat.cast_add, Nat.cast_one]
  · simp [hqp, mul_comm ((p : ℕ+) ^ n) (q : ℕ+)]

theorem collectiveCreate_ket_prime_pow_diag {s : ℂ} (hs : 1 / 2 < s.re)
    (p : Nat.Primes) (n : ℕ) :
    collectiveCreate s hs
        ⟨ket ((p : ℕ+) ^ n), (collectiveCreate_domain s hs).symm ▸ ket_mem_numberSqrtDomain _⟩
        ((p : ℕ+) ^ (n + 1)) =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ (-star s) := by
  have hsum := (hasSum_collectiveCreate_ket_prime_pow hs p n).mapL
    (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 ((p : ℕ+) ^ (n + 1)))
  have hterm : ∀ q : Nat.Primes,
      (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 ((p : ℕ+) ^ (n + 1)))
        (if q = p then
          (((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ (-star s)) • ket ((p : ℕ+) ^ (n + 1))
        else (q : ℂ) ^ (-star s) • ket ((q : ℕ+) * (p : ℕ+) ^ n)) =
      if q = p then ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ (-star s) else 0 := by
    intro q; by_cases hqp : q = p
    · subst hqp; simp only [ite_true]
      change (((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * (q : ℂ) ^ (-star s)) *
        ket ((q : ℕ+) ^ (n + 1)) ((q : ℕ+) ^ (n + 1)) = _
      rw [ket_apply, ite_eq_left rfl, mul_one]
    · have hne : (p : ℕ+) ^ (n + 1) ≠ (q : ℕ+) * (p : ℕ+) ^ n := by
        intro heq; have hpe := congrArg (primeExp q) heq
        rw [primeExp_prime_pow, ite_eq_right hqp, primeExp_mul, primeExp_prime,
          ite_eq_left rfl, primeExp_prime_pow, ite_eq_right hqp] at hpe
        omega
      simp only [ite_eq_right hqp]
      change (q : ℂ) ^ (-star s) * ket ((q : ℕ+) * (p : ℕ+) ^ n) ((p : ℕ+) ^ (n + 1)) = 0
      rw [ket_apply, ite_eq_right hne, mul_zero]
  exact hsum.unique ((hasSum_ite_eq p _).congr_fun hterm)

theorem collectiveCreate_ket_prime_pow_offDiag {s : ℂ} (hs : 1 / 2 < s.re)
    {p q : Nat.Primes} (hqp : q ≠ p) (n : ℕ) :
    collectiveCreate s hs
        ⟨ket ((p : ℕ+) ^ n), (collectiveCreate_domain s hs).symm ▸ ket_mem_numberSqrtDomain _⟩
        ((q : ℕ+) * (p : ℕ+) ^ n) = (q : ℂ) ^ (-star s) := by
  have hsum := (hasSum_collectiveCreate_ket_prime_pow hs p n).mapL
    (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 ((q : ℕ+) * (p : ℕ+) ^ n))
  have hterm : ∀ r : Nat.Primes,
      (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 ((q : ℕ+) * (p : ℕ+) ^ n))
        (if r = p then
          (((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ (-star s)) • ket ((p : ℕ+) ^ (n + 1))
        else (r : ℂ) ^ (-star s) • ket ((r : ℕ+) * (p : ℕ+) ^ n)) =
      if r = q then (q : ℂ) ^ (-star s) else 0 := by
    intro r; by_cases hrp : r = p <;> by_cases hrq : r = q
    · subst hrp hrq; exact False.elim (hqp rfl)
    · have hne : (q : ℕ+) * (p : ℕ+) ^ n ≠ (p : ℕ+) ^ (n + 1) := by
        intro heq; have hpe := congrArg (primeExp q) heq
        rw [primeExp_mul, primeExp_prime, ite_eq_left rfl, primeExp_prime_pow,
          ite_eq_right hqp, primeExp_prime_pow, ite_eq_right hqp] at hpe
        omega
      simp only [ite_eq_left hrp, ite_eq_right hrq]
      change (((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ (-star s)) *
        ket ((p : ℕ+) ^ (n + 1)) ((q : ℕ+) * (p : ℕ+) ^ n) = 0
      rw [ket_apply, ite_eq_right hne, mul_zero]
    · subst hrq; simp only [ite_eq_right hrp, ite_true]
      change (r : ℂ) ^ (-star s) * ket ((r : ℕ+) * (p : ℕ+) ^ n) ((r : ℕ+) * (p : ℕ+) ^ n) = _
      rw [ket_apply, ite_eq_left rfl, mul_one]
    · have hne : (q : ℕ+) * (p : ℕ+) ^ n ≠ (r : ℕ+) * (p : ℕ+) ^ n := fun heq ↦ by
        have hqr : (q : ℕ) = (r : ℕ) :=
          Nat.eq_of_mul_eq_mul_right (pow_pos p.prop.pos n) (congrArg PNat.val heq)
        exact hrq (Subtype.ext hqr.symm)
      simp only [ite_eq_right hrp, ite_eq_right hrq]
      change (r : ℂ) ^ (-star s) * ket ((r : ℕ+) * (p : ℕ+) ^ n) ((q : ℕ+) * (p : ℕ+) ^ n) = 0
      rw [ket_apply, ite_eq_right hne, mul_zero]
  exact hsum.unique ((hasSum_ite_eq q _).congr_fun hterm)

private lemma sym_pmap_apply_congr
    {T₁ T₂ : SymmetricFock.SymFock (lp (fun _ : Nat.Primes ↦ ℂ) 2) →ₗ.[ℂ]
      SymmetricFock.SymFock (lp (fun _ : Nat.Primes ↦ ℂ) 2)}
    (hT : T₁ = T₂) {v : SymmetricFock.SymFock (lp (fun _ : Nat.Primes ↦ ℂ) 2)}
    (h₁ : v ∈ T₁.domain) (h₂ : v ∈ T₂.domain) : T₁ ⟨v, h₁⟩ = T₂ ⟨v, h₂⟩ := by
  subst hT; rfl

/-- Counterexample to the remark comparing $C_s^\dagger |p^n\rangle$ with $a^*(f) |p^n\rangle$:
under `bosonFockSymFockEquiv`, `SymmetricFock.createOp (ampConj 2 hs)` on $|2\rangle$ has
$|6\rangle$ coordinate $3^{-2} \ne \sqrt{2}\,3^{-2}$. -/
theorem remark_ideal_gas_creation_counterexample :
    let hs : 1 / 2 < (2 : ℂ).re := by norm_num
    let Ψ := SymmetricFock.createOp (ampConj 2 hs)
      ⟨bosonFockSymFockEquiv (ket 2),
        (mem_numberSqrtDomain_iff_symFock (ket 2)).mp (ket_mem_numberSqrtDomain 2)⟩
    bosonFockSymFockEquiv.symm Ψ 6 = (3 : ℂ) ^ (-2 : ℤ) ∧
      bosonFockSymFockEquiv.symm Ψ 6 ≠ ((Real.sqrt 2 : ℝ) : ℂ) * (3 : ℂ) ^ (-2 : ℤ) := by
  intro hs Ψ
  have hcol : bosonFockSymFockEquiv.symm Ψ =
      collectiveCreate 2 hs
        ⟨ket 2, (collectiveCreate_domain 2 hs).symm ▸ ket_mem_numberSqrtDomain 2⟩ := by
    apply bosonFockSymFockEquiv.injective
    rw [bosonFockSymFockEquiv.apply_symm_apply]
    dsimp only [Ψ]
    rw [← LinearPMap.unitaryConj_apply_map bosonFockSymFockEquiv (collectiveCreate 2 hs)
      ⟨ket 2, (collectiveCreate_domain 2 hs).symm ▸ ket_mem_numberSqrtDomain 2⟩]
    exact sym_pmap_apply_congr (unitaryConj_collectiveCreate 2 hs).symm _ _
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
  have hp23 : p3 ≠ p2 := fun h ↦ by have := congrArg Subtype.val h; norm_num [p2, p3] at this
  have hval := collectiveCreate_ket_prime_pow_offDiag hs hp23 1
  have h2_eq : ((p2 : ℕ+) ^ 1) = (2 : ℕ+) :=
    PNat.coe_injective (by change (2 : ℕ) ^ 1 = 2; norm_num)
  have h6_eq : ((p3 : ℕ+) * (p2 : ℕ+) ^ 1) = (6 : ℕ+) :=
    PNat.coe_injective (by change (3 : ℕ) * (2 : ℕ) ^ 1 = 6; norm_num)
  have h3pow : ((p3 : ℂ) ^ (-star (2 : ℂ))) = (3 : ℂ) ^ (-2 : ℤ) := by
    rw [show star (2 : ℂ) = 2 by simp, show (p3 : ℂ) = (3 : ℂ) by norm_num [p3],
      ← Complex.cpow_intCast]; norm_num
  have hcoord : bosonFockSymFockEquiv.symm Ψ 6 = (3 : ℂ) ^ (-2 : ℤ) := by
    rw [hcol, ← h6_eq]
    have hket : (⟨ket 2, (collectiveCreate_domain 2 hs).symm ▸ ket_mem_numberSqrtDomain 2⟩ :
        (collectiveCreate 2 hs).domain) =
        ⟨ket ((p2 : ℕ+) ^ 1), (collectiveCreate_domain 2 hs).symm ▸ ket_mem_numberSqrtDomain _⟩ :=
      Subtype.ext (congrArg ket h2_eq.symm)
    rw [hket]; exact hval.trans h3pow
  refine ⟨hcoord, ?_⟩; rw [hcoord]; intro heq
  have h1 : (1 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) :=
    mul_right_cancel₀ (zpow_ne_zero (-2) (by norm_num : (3 : ℂ) ≠ 0))
      (by rw [one_mul]; exact heq)
  have hre : (1 : ℝ) = Real.sqrt 2 := by simpa using congrArg Complex.re h1
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hre
  rw [one_pow, Real.sq_sqrt zero_le_two] at hsq; norm_num at hsq

end Papers.arxiv_2412_05991

end
