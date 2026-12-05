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

public import Papers.arxiv_2412_05991.GeneralizedDisplacement

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed


/-!
# Generalized Bosonic Displacement Operators, Collective CCR, and Theorem 3

Formalizes the unitary displacement groups and operators $D_s = \exp(C_s^\dagger - C_s)$,
$D_{s, \vec{z}}$ (Subsection 6.3), Stone uniqueness, Theorem 3 $D_s |1\rangle = |s^*\rangle$ and
its weighted generalization $D_{s, \vec{z}} |1\rangle = |s^*, \vec{z}^*\rangle$, the collective
canonical commutation relation $[C_s^\dagger, -C_s] = P_1(2\sigma)$ on $D(\hat{N})$, and iterated
site creation powers under standard Lean axioms (`arXiv:2412.05991v1`, Section 3, lines 568–601;
Subsection 6.3, lines 1011–1016). The normal-ordered Baker–Campbell–Hausdorff expansion appears in
`DisplacementBCH`.

## Source correspondence

Corresponds to `arXiv:2412.05991v1`, Section 3 (`\label{D_s}`, lines 568–601) and Subsection 6.3
(lines 1011–1016).

## Formalization Notes

- Section 3 (line 571) refers to "Theorem 2 pt. 4" for the skew-adjointness giving unitarity of
  $D_s$; Theorem 2 has parts 1–3 and the relevant statement is Corollary 1 (`\label{cor_C_closed}`,
  lines 527–529).
-/

public section

noncomputable section

open Complex Filter Finset PaperLib Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2412_05991

/-! ### One-parameter unitary displacement group and Stone uniqueness -/

section DisplacementGroup

/-- One-parameter strongly continuous unitary displacement group
$t \mapsto \exp(t (C_f^\dagger - C_f)^{\mathrm{cl}})$ on `BosonFock`. -/
def displacementGroupOf (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    TauCeti.Semigroups.StronglyContinuousGroup BosonFock where
  toFun t :=
    ((bosonFockSymFockEquiv.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).comp
      ((weylLineGroup f t).comp
        (bosonFockSymFockEquiv.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)))
  map_zero' := ContinuousLinearMap.ext fun v ↦ by
    change bosonFockSymFockEquiv.symm (weylLineGroup f 0 (bosonFockSymFockEquiv v)) = v
    rw [(weylLineGroup f).map_zero_apply, bosonFockSymFockEquiv.symm_apply_apply]
  map_add' s t := ContinuousLinearMap.ext fun v ↦ by
    change bosonFockSymFockEquiv.symm (weylLineGroup f (s + t) (bosonFockSymFockEquiv v)) =
      bosonFockSymFockEquiv.symm (weylLineGroup f s (bosonFockSymFockEquiv
        (bosonFockSymFockEquiv.symm (weylLineGroup f t (bosonFockSymFockEquiv v)))))
    rw [bosonFockSymFockEquiv.apply_symm_apply, (weylLineGroup f).map_add_apply]
  continuousAt_zero' v :=
    (bosonFockSymFockEquiv.symm.continuous.continuousAt).comp
      ((weylLineGroup f).continuousAt_zero' (bosonFockSymFockEquiv v))

theorem displacementGroupOf_def (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (t : ℝ) :
    displacementGroupOf f t =
      ((bosonFockSymFockEquiv.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars
          ℝ).comp
        ((weylLineGroup f t).comp
          (bosonFockSymFockEquiv.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ))) := by
  rfl

@[simp]
theorem displacementGroupOf_apply (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (t : ℝ) (v : BosonFock) :
    displacementGroupOf f t v =
      bosonFockSymFockEquiv.symm
        (SymmetricFock.weylOp ((t : ℂ) • f) (bosonFockSymFockEquiv v)) := by
  change bosonFockSymFockEquiv.symm (weylLineGroup f t (bosonFockSymFockEquiv v)) = _
  rw [weylLineGroup_apply]

/-- Unitarity of the one-parameter displacement group `displacementGroupOf f`. -/
theorem displacementGroupOf_isUnitary (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    (displacementGroupOf f).IsUnitary :=
  TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary.intro fun t u v ↦ by
    change ⟪bosonFockSymFockEquiv.symm (weylLineGroup f t (bosonFockSymFockEquiv u)),
        bosonFockSymFockEquiv.symm (weylLineGroup f t (bosonFockSymFockEquiv v))⟫_ℂ = ⟪u, v⟫_ℂ
    rw [bosonFockSymFockEquiv.symm.inner_map_map, weylLineGroup_apply, weylLineGroup_apply,
      (SymmetricFock.weylOp ((t : ℂ) • f)).inner_map_map, bosonFockSymFockEquiv.inner_map_map]

/-- Exact complex generator of `displacementGroupOf f` is
`(collectiveCreateOf f - collectiveAnnihilOf f).closure`. -/
theorem complexGenerator_displacementGroupOf (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    (displacementGroupOf f).complexGenerator (displacementGroupOf_isUnitary f) =
      (collectiveCreateOf f - collectiveAnnihilOf f).closure := by
  let Dc : @TauCeti.Semigroups.StronglyContinuousGroup BosonFock _ NormedSpace.complexToReal :=
    displacementGroupOf f
  let Wc : @TauCeti.Semigroups.StronglyContinuousGroup
      (SymmetricFock.SymFock (lp (fun _ : Nat.Primes ↦ ℂ) 2)) _ NormedSpace.complexToReal :=
    weylLineGroup f
  have hD : Dc.IsUnitary := displacementGroupOf_isUnitary f
  have hW : Wc.IsUnitary := weylLineGroup_isUnitary f
  let U := bosonFockSymFockEquiv
  have hdiff_eq : ∀ (t : ℝ) (Ψ : SymmetricFock.SymFock (lp (fun _ : Nat.Primes ↦ ℂ) 2)),
      (1 / t) • (Dc t (U.symm Ψ) - U.symm Ψ) = U.symm ((1 / t) • (Wc t Ψ - Ψ)) := fun t Ψ ↦ by
    have hD1 : Dc t (U.symm Ψ) = U.symm (Wc t Ψ) := by
      change U.symm (Wc t (U (U.symm Ψ))) = U.symm (Wc t Ψ); rw [U.apply_symm_apply]
    rw [hD1, ← map_sub]
    change (((1 / t : ℝ) : ℂ) • U.symm (Wc t Ψ - Ψ)) = U.symm (((1 / t : ℝ) : ℂ) • (Wc t Ψ - Ψ))
    rw [map_smul]
  have hconj_gen :
      LinearPMap.unitaryConj U (Dc.complexGenerator hD) = Wc.complexGenerator hW := by
    refine LinearPMap.ext ?_ fun Ψ h1 h2 ↦ ?_
    · ext Ψ
      rw [LinearPMap.mem_unitaryConj_domain_iff, Dc.complexGenerator_domain hD,
        Wc.complexGenerator_domain hW, Dc.mem_complexDomain_iff hD, Wc.mem_complexDomain_iff hW,
        Dc.mem_domain_iff_tendsto, Wc.mem_domain_iff_tendsto]
      refine ⟨fun ⟨y, hy⟩ ↦ ⟨U y, ((U.continuous.tendsto y).comp hy).congr fun t ↦ ?_⟩,
        fun ⟨z, hz⟩ ↦ ⟨U.symm z, ((U.symm.continuous.tendsto z).comp hz).congr fun t ↦ ?_⟩⟩
      · change U ((1 / t) • (Dc t (U.symm Ψ) - U.symm Ψ)) = (1 / t) • (Wc t Ψ - Ψ)
        rw [hdiff_eq t Ψ, U.apply_symm_apply]
      · change U.symm ((1 / t) • (Wc t Ψ - Ψ)) = (1 / t) • (Dc t (U.symm Ψ) - U.symm Ψ)
        rw [← hdiff_eq t Ψ]
    · have h1' : U.symm Ψ ∈ Dc.domain := by
        have hm := LinearPMap.mem_unitaryConj_domain_iff.mp h1
        rwa [Dc.complexGenerator_domain hD, Dc.mem_complexDomain_iff hD] at hm
      have h2' : Ψ ∈ Wc.domain := by
        rwa [Wc.complexGenerator_domain hW, Wc.mem_complexDomain_iff hW] at h2
      have hL_lim : Tendsto (fun t : ℝ ↦ (1 / t) • (Wc t Ψ - Ψ)) (𝓝[>] (0 : ℝ))
          (𝓝 (LinearPMap.unitaryConj U (Dc.complexGenerator hD) ⟨Ψ, h1⟩)) := by
        have htU := (U.continuous.tendsto _).comp (Dc.generator_tendsto ⟨U.symm Ψ, h1'⟩)
        have hval : U (Dc.generator ⟨U.symm Ψ, by rw [Dc.generator_domain]; exact h1'⟩) =
            LinearPMap.unitaryConj U (Dc.complexGenerator hD) ⟨Ψ, h1⟩ := by
          rw [LinearPMap.unitaryConj_apply, Dc.complexGenerator_apply hD]
        rw [hval] at htU; refine htU.congr fun t ↦ ?_
        change U ((1 / t) • (Dc t (U.symm Ψ) - U.symm Ψ)) = (1 / t) • (Wc t Ψ - Ψ)
        rw [hdiff_eq t Ψ, U.apply_symm_apply]
      have hR_lim : Tendsto (fun t : ℝ ↦ (1 / t) • (Wc t Ψ - Ψ)) (𝓝[>] (0 : ℝ))
          (𝓝 (Wc.complexGenerator hW ⟨Ψ, h2⟩)) := by
        rw [Wc.complexGenerator_apply hW]; exact Wc.generator_tendsto ⟨Ψ, h2'⟩
      exact tendsto_nhds_unique hL_lim hR_lim
  have hcl : LinearPMap.unitaryConj U (collectiveCreateOf f - collectiveAnnihilOf f).closure =
      Wc.complexGenerator hW := by
    rw [← LinearPMap.closure_unitaryConj, unitaryConj_collectiveCreateOf_sub_collectiveAnnihilOf,
      closure_antiFieldOp_eq_complexGenerator]
  simpa only [LinearPMap.unitaryConj_symm_unitaryConj] using
    congrArg (LinearPMap.unitaryConj U.symm) (hconj_gen.trans hcl.symm)

/-- Stone's uniqueness theorem for `displacementGroupOf f`: any unitary $C_0$-group whose complex
generator equals `(collectiveCreateOf f - collectiveAnnihilOf f).closure` equals
`displacementGroupOf f`. -/
theorem displacementGroupOf_unique (f : lp (fun _ : Nat.Primes ↦ ℂ) 2)
    (V : TauCeti.Semigroups.StronglyContinuousGroup BosonFock) (hV : V.IsUnitary)
    (hgen : V.complexGenerator hV = (collectiveCreateOf f - collectiveAnnihilOf f).closure) :
    V = displacementGroupOf f := by
  let A : BosonFock →ₗ.[ℂ] BosonFock :=
    (-Complex.I) • (collectiveCreateOf f - collectiveAnnihilOf f).closure
  have hA : IsSelfAdjoint A := LinearPMap.isSelfAdjoint_smul_of_adjoint_eq_neg (by simp)
    (neg_ne_zero.mpr Complex.I_ne_zero)
    (adjoint_closure_collectiveCreateOf_sub_collectiveAnnihilOf f)
  have hIA : Complex.I • A = (collectiveCreateOf f - collectiveAnnihilOf f).closure := by
    dsimp [A]; rw [smul_smul]; simp [Complex.I_mul_I]
  obtain ⟨U, _, huniq⟩ := hA.existsUnique_isUnitary_complexGenerator_eq_I_smul
  let Dc : @TauCeti.Semigroups.StronglyContinuousGroup BosonFock _ NormedSpace.complexToReal :=
    displacementGroupOf f
  let Vc : @TauCeti.Semigroups.StronglyContinuousGroup BosonFock _ NormedSpace.complexToReal := V
  exact (huniq Vc ⟨hV, hgen.trans hIA.symm⟩).trans
    (huniq Dc ⟨displacementGroupOf_isUnitary f,
      (complexGenerator_displacementGroupOf f).trans hIA.symm⟩).symm

end DisplacementGroup

/-! ### Unitary displacement operators `D_s` and `D_{s, \vec{z}}` -/

section DisplacementOperators

/-- General unitary displacement operator $D_f = \exp((C_f^\dagger - C_f)^{\mathrm{cl}})$ on
`BosonFock`, conjugated from `SymmetricFock.weylOp f`. -/
def displacementOpOf (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) : BosonFock ≃ₗᵢ[ℂ] BosonFock :=
  bosonFockSymFockEquiv.trans ((SymmetricFock.weylOp f).trans bosonFockSymFockEquiv.symm)

theorem displacementOpOf_def (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    displacementOpOf f =
      bosonFockSymFockEquiv.trans
        ((SymmetricFock.weylOp f).trans bosonFockSymFockEquiv.symm) := by
  rfl

@[simp]
theorem displacementOpOf_apply (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (v : BosonFock) :
    displacementOpOf f v =
      bosonFockSymFockEquiv.symm (SymmetricFock.weylOp f (bosonFockSymFockEquiv v)) := by
  rfl

theorem displacementOpOf_eq_displacementGroupOf_one (f : lp (fun _ : Nat.Primes ↦ ℂ) 2)
    (v : BosonFock) : displacementOpOf f v = displacementGroupOf f 1 v := by
  rw [displacementOpOf_apply, displacementGroupOf_apply, Complex.ofReal_one, one_smul]

@[simp]
theorem displacementOpOf_zero :
    displacementOpOf (0 : lp (fun _ : Nat.Primes ↦ ℂ) 2) =
      LinearIsometryEquiv.refl ℂ BosonFock := by
  refine LinearIsometryEquiv.ext fun v ↦ ?_
  rw [displacementOpOf_apply, SymmetricFock.weylOp_zero]
  exact bosonFockSymFockEquiv.symm_apply_apply v

@[simp]
theorem displacementOpOf_symm (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    (displacementOpOf f).symm = displacementOpOf (-f) := by
  refine LinearIsometryEquiv.ext fun v ↦ ?_
  rw [displacementOpOf_def, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.symm_symm, SymmetricFock.weylOp_symm]; rfl

theorem displacementOpOf_comp_apply (f g : lp (fun _ : Nat.Primes ↦ ℂ) 2) (v : BosonFock) :
    displacementOpOf f (displacementOpOf g v) =
      Complex.exp (-Complex.I * ((⟪f, g⟫_ℂ).im : ℂ)) • displacementOpOf (f + g) v := by
  rw [displacementOpOf_apply, displacementOpOf_apply, bosonFockSymFockEquiv.apply_symm_apply,
    SymmetricFock.weylOp_comp_apply, map_smul, displacementOpOf_apply]

theorem displacementOpOf_comp (f g : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    (displacementOpOf f).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (displacementOpOf g).toContinuousLinearEquiv.toContinuousLinearMap =
      Complex.exp (-Complex.I * ((⟪f, g⟫_ℂ).im : ℂ)) •
        (displacementOpOf (f + g)).toContinuousLinearEquiv.toContinuousLinearMap :=
  ContinuousLinearMap.ext (displacementOpOf_comp_apply f g)

theorem displacementOpOf_bosonExpVec (f g : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    displacementOpOf f (bosonExpVec g) =
      Complex.exp (-(((‖f‖ ^ 2 : ℝ) : ℂ) / 2) - ⟪f, g⟫_ℂ) • bosonExpVec (g + f) := by
  rw [displacementOpOf_apply, bosonFockSymFockEquiv_bosonExpVec, SymmetricFock.weylOp_expVec,
    map_smul, ← bosonFockSymFockEquiv_bosonExpVec (g + f),
    bosonFockSymFockEquiv.symm_apply_apply]

/-- Unitary generalized displacement operator $D_s = \exp(C_s^\dagger - C_s)$
on `BosonFock` for $\mathrm{Re}(s) > 1/2$. -/
def displacementOp (s : ℂ) (hs : 1 / 2 < s.re) : BosonFock ≃ₗᵢ[ℂ] BosonFock :=
  displacementOpOf (ampConj s hs)

theorem displacementOp_def (s : ℂ) (hs : 1 / 2 < s.re) :
    displacementOp s hs = displacementOpOf (ampConj s hs) := by rfl

@[simp]
theorem displacementOp_apply (s : ℂ) (hs : 1 / 2 < s.re) (v : BosonFock) :
    displacementOp s hs v = displacementOpOf (ampConj s hs) v := by rfl

@[simp]
theorem displacementOp_symm (s : ℂ) (hs : 1 / 2 < s.re) :
    (displacementOp s hs).symm = displacementOpOf (-ampConj s hs) :=
  displacementOpOf_symm (ampConj s hs)

theorem displacementOp_comp_apply {s₁ s₂ : ℂ} (hs₁ : 1 / 2 < s₁.re) (hs₂ : 1 / 2 < s₂.re)
    (v : BosonFock) :
    displacementOp s₁ hs₁ (displacementOp s₂ hs₂ v) =
      Complex.exp (-Complex.I * (((Complex.primeZeta (s₁ + star s₂)).im : ℝ) : ℂ)) •
        displacementOpOf (ampConj s₁ hs₁ + ampConj s₂ hs₂) v := by
  rw [displacementOp_apply, displacementOp_apply, displacementOpOf_comp_apply]
  have h1 : ampConj s₁ hs₁ = primeAmpLp (star s₁) (by simpa using hs₁) := by ext p; simp
  have h2 : ampConj s₂ hs₂ = primeAmpLp (star s₂) (by simpa using hs₂) := by ext p; simp
  rw [h1, h2, inner_primeAmpLp, star_star]

theorem displacementOp_comp {s₁ s₂ : ℂ} (hs₁ : 1 / 2 < s₁.re) (hs₂ : 1 / 2 < s₂.re) :
    (displacementOp s₁ hs₁).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (displacementOp s₂ hs₂).toContinuousLinearEquiv.toContinuousLinearMap =
      Complex.exp (-Complex.I * (((Complex.primeZeta (s₁ + star s₂)).im : ℝ) : ℂ)) •
        ((displacementOpOf
          (ampConj s₁ hs₁ + ampConj s₂ hs₂)).toContinuousLinearEquiv).toContinuousLinearMap :=
  ContinuousLinearMap.ext (displacementOp_comp_apply hs₁ hs₂)

/-- Weighted unitary displacement operator $D_{s, \vec{z}} = \exp(C_{s,\vec{z}}^\dagger -
C_{s,\vec{z}})$ on `BosonFock` (Subsection 6.3, line 1015). -/
def weightedDisplacementOp (s : ℂ) (z : Nat.Primes → ℂ) (hz : IsPrimeWeightedL2 s.re z) :
    BosonFock ≃ₗᵢ[ℂ] BosonFock :=
  displacementOpOf (weightedPrimeAmpLp s z ((isPrimeWeightedL2_iff s.re z).mp hz))

theorem weightedDisplacementOp_def (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : IsPrimeWeightedL2 s.re z) :
    weightedDisplacementOp s z hz =
      displacementOpOf (weightedPrimeAmpLp s z ((isPrimeWeightedL2_iff s.re z).mp hz)) := by rfl

@[simp]
theorem weightedDisplacementOp_apply (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : IsPrimeWeightedL2 s.re z) (v : BosonFock) :
    weightedDisplacementOp s z hz v =
      displacementOpOf (weightedPrimeAmpLp s z ((isPrimeWeightedL2_iff s.re z).mp hz)) v := by
  rfl

theorem weightedDisplacementOp_const_one {s : ℂ} (hs : 1 / 2 < s.re) :
    weightedDisplacementOp s 1 ((isPrimeWeightedL2_one_iff s.re).mpr hs) =
      displacementOp s hs := by
  rw [weightedDisplacementOp_def, displacementOp_def]
  congr 1; exact weightedPrimeAmpLp_const_one hs _

end DisplacementOperators

/-! ### Theorem 3 and Subsection 6.3 -/

section Theorem3

/-- General displacement action on the vacuum:
$D_f |1\rangle = e^{-\|f\|^2 / 2}\,\mathrm{bosonExpVec}(f)$. -/
theorem displacementOpOf_ket_one (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) :
    displacementOpOf f (ket 1) = (Real.exp (-‖f‖ ^ 2 / 2) : ℂ) • bosonExpVec f := by
  rw [displacementOpOf_apply, bosonFockSymFockEquiv_ket_one, SymmetricFock.weylOp_vacuum,
    map_smul, ← bosonFockSymFockEquiv_bosonExpVec f, bosonFockSymFockEquiv.symm_apply_apply]
  congr 1
  rw [show -(((‖f‖ ^ 2 : ℝ) : ℂ) / 2) = ((-‖f‖ ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]

/-- Theorem 3:
$D_s |1\rangle = |s^*\rangle$ for all $\mathrm{Re}(s) > 1/2$ (and in particular $\mathrm{Re}(s) >
1$). -/
theorem displacementOp_ket_one {s : ℂ} (hs : 1 / 2 < s.re) :
    displacementOp s hs (ket 1) = ncs (star s) := by
  have hs' : 1 / 2 < (star s).re := by simpa using hs
  have hamp : ampConj s hs = primeAmpLp (star s) hs' := by ext p; simp
  rw [displacementOp_apply, displacementOpOf_ket_one, norm_sq_ampConj hs, ncs_def,
    ncsUnnorm_eq_bosonExpVec hs', hamp]; simp

/-- Theorem 3 stated on $\mathrm{Re}(s) > 1$. -/
theorem displacementOp_ket_one_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    displacementOp s (lt_trans (by norm_num) hs) (ket 1) = ncs (star s) :=
  displacementOp_ket_one (lt_trans (by norm_num) hs)

/-- Weighted Theorem 3 (Subsection 6.3, line 1013):
$D_{s, \vec{z}} |1\rangle = |s^*, \vec{z}^*\rangle$. -/
theorem weightedDisplacementOp_ket_one (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : IsPrimeWeightedL2 s.re z) :
    weightedDisplacementOp s z hz (ket 1) = genNcs (star s) (fun p ↦ star (z p)) := by
  have hz' := (isPrimeWeightedL2_iff s.re z).mp hz
  have hz_star : IsPrimeWeightedL2 (star s).re (fun p ↦ star (z p)) := by
    rw [isPrimeWeightedL2_iff]; exact hz'.congr fun p ↦ by simp
  have hamp : weightedPrimeAmpLp s z hz' =
      genPrimeAmpLp (star s) (fun p ↦ star (z p)) hz_star := by ext p; simp
  have hnorm : ‖weightedPrimeAmpLp s z hz'‖ ^ 2 =
      primeWeightedNormSq (star s).re (fun p ↦ star (z p)) := by
    rw [norm_sq_weightedPrimeAmpLp, primeWeightedNormSq_def]
    exact tsum_congr fun p ↦ by simp
  rw [weightedDisplacementOp_apply, displacementOpOf_ket_one, hnorm, hamp, genNcs_def,
    genNcsUnnorm_eq_bosonExpVec hz_star]

end Theorem3

/-! ### Collective CCR on $D(\hat{N})$ and iterated site/sector exponentials -/

section CollectiveCCR

private lemma pmap_apply_congr {T₁ T₂ : BosonFock →ₗ.[ℂ] BosonFock} (hT : T₁ = T₂)
    {v : BosonFock} (h₁ : v ∈ T₁.domain) (h₂ : v ∈ T₂.domain) :
    T₁ ⟨v, h₁⟩ = T₂ ⟨v, h₂⟩ := by subst hT; rfl

/-- `collectiveCreateOf f` maps `totalNumberDomain` into `numberSqrtDomain`. -/
theorem collectiveCreateOf_mem_numberSqrtDomain (f : lp (fun _ : Nat.Primes ↦ ℂ) 2)
    {v : BosonFock} (hv : v ∈ totalNumberDomain) :
    collectiveCreateOf f
        ⟨v, (collectiveCreateOf_domain f).symm ▸ totalNumberDomain_le_numberSqrtDomain hv⟩ ∈
      numberSqrtDomain := by
  rw [collectiveCreateOf_apply, mem_numberSqrtDomain_iff_symFock,
    bosonFockSymFockEquiv.apply_symm_apply]
  exact SymmetricFock.createOp_mem_numberOpSqrt_domain f
    ((mem_totalNumberDomain_iff_symFock v).mp hv)

/-- `collectiveAnnihilOf f` maps `totalNumberDomain` into `numberSqrtDomain`. -/
theorem collectiveAnnihilOf_mem_numberSqrtDomain (f : lp (fun _ : Nat.Primes ↦ ℂ) 2)
    {v : BosonFock} (hv : v ∈ totalNumberDomain) :
    collectiveAnnihilOf f
        ⟨v, (collectiveAnnihilOf_domain f).symm ▸ totalNumberDomain_le_numberSqrtDomain hv⟩ ∈
      numberSqrtDomain := by
  rw [collectiveAnnihilOf_apply, mem_numberSqrtDomain_iff_symFock,
    bosonFockSymFockEquiv.apply_symm_apply]
  exact SymmetricFock.annihilOp_mem_numberOpSqrt_domain f
    ((mem_totalNumberDomain_iff_symFock v).mp hv)

/-- `collectiveCreate s hs` maps `totalNumberDomain` into `numberSqrtDomain`. -/
theorem collectiveCreate_mem_numberSqrtDomain {s : ℂ} (hs : 1 / 2 < s.re) {v : BosonFock}
    (hv : v ∈ totalNumberDomain) :
    collectiveCreate s hs
        ⟨v, (collectiveCreate_domain s hs).symm ▸ totalNumberDomain_le_numberSqrtDomain hv⟩ ∈
      numberSqrtDomain := by
  rw [pmap_apply_congr (collectiveCreate_def s hs) _
    ((collectiveCreateOf_domain _).symm ▸ totalNumberDomain_le_numberSqrtDomain hv)]
  exact collectiveCreateOf_mem_numberSqrtDomain (ampConj s hs) hv

/-- `collectiveAnnihil s hs` maps `totalNumberDomain` into `numberSqrtDomain`. -/
theorem collectiveAnnihil_mem_numberSqrtDomain {s : ℂ} (hs : 1 / 2 < s.re) {v : BosonFock}
    (hv : v ∈ totalNumberDomain) :
    collectiveAnnihil s hs
        ⟨v, (collectiveAnnihil_domain s hs).symm ▸ totalNumberDomain_le_numberSqrtDomain hv⟩ ∈
      numberSqrtDomain := by
  rw [pmap_apply_congr (collectiveAnnihil_def s hs) _
    ((collectiveAnnihilOf_domain _).symm ▸ totalNumberDomain_le_numberSqrtDomain hv)]
  exact collectiveAnnihilOf_mem_numberSqrtDomain (ampConj s hs) hv

/-- General collective canonical commutation relation $[C_f, C_g^\dagger] v = \langle f, g\rangle
v$ on `totalNumberDomain`. -/
theorem collectiveAnnihilOf_collectiveCreateOf_sub (f g : lp (fun _ : Nat.Primes ↦ ℂ) 2)
    {v : BosonFock} (hv : v ∈ totalNumberDomain) :
    collectiveAnnihilOf f
        ⟨collectiveCreateOf g
            ⟨v, (collectiveCreateOf_domain g).symm ▸ totalNumberDomain_le_numberSqrtDomain hv⟩,
          (collectiveAnnihilOf_domain f).symm ▸ collectiveCreateOf_mem_numberSqrtDomain g hv⟩ -
      collectiveCreateOf g
        ⟨collectiveAnnihilOf f
            ⟨v, (collectiveAnnihilOf_domain f).symm ▸ totalNumberDomain_le_numberSqrtDomain hv⟩,
          (collectiveCreateOf_domain g).symm ▸ collectiveAnnihilOf_mem_numberSqrtDomain f hv⟩ =
      ⟪f, g⟫_ℂ • v := by
  apply bosonFockSymFockEquiv.injective
  have hv' := totalNumberDomain_le_numberSqrtDomain hv
  have hv_sym := (mem_totalNumberDomain_iff_symFock v).mp hv
  have hca : bosonFockSymFockEquiv (collectiveAnnihilOf f
        ⟨collectiveCreateOf g ⟨v, (collectiveCreateOf_domain g).symm ▸ hv'⟩,
          (collectiveAnnihilOf_domain f).symm ▸ collectiveCreateOf_mem_numberSqrtDomain g hv⟩) =
      SymmetricFock.annihilOp f ⟨SymmetricFock.createOp g
        ⟨bosonFockSymFockEquiv v, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hv_sym⟩,
        SymmetricFock.createOp_mem_numberOpSqrt_domain g hv_sym⟩ := by
    rw [collectiveAnnihilOf_apply, bosonFockSymFockEquiv.apply_symm_apply]
    congr 1; apply Subtype.ext; dsimp only
    rw [collectiveCreateOf_apply, bosonFockSymFockEquiv.apply_symm_apply]
  have hac : bosonFockSymFockEquiv (collectiveCreateOf g
        ⟨collectiveAnnihilOf f ⟨v, (collectiveAnnihilOf_domain f).symm ▸ hv'⟩,
          (collectiveCreateOf_domain g).symm ▸ collectiveAnnihilOf_mem_numberSqrtDomain f hv⟩) =
      SymmetricFock.createOp g ⟨SymmetricFock.annihilOp f
        ⟨bosonFockSymFockEquiv v, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hv_sym⟩,
        SymmetricFock.annihilOp_mem_numberOpSqrt_domain f hv_sym⟩ := by
    rw [collectiveCreateOf_apply, bosonFockSymFockEquiv.apply_symm_apply]
    congr 1; apply Subtype.ext; dsimp only
    rw [collectiveAnnihilOf_apply, bosonFockSymFockEquiv.apply_symm_apply]
  rw [map_sub, map_smul, hca, hac]
  exact SymmetricFock.annihilOp_createOp_sub_createOp_annihilOp f g hv_sym

/-- Collective CCR $[C_f, C_f^\dagger] v = \|f\|^2 v$ on `totalNumberDomain`. -/
theorem comm_collectiveAnnihilOf_collectiveCreateOf (f : lp (fun _ : Nat.Primes ↦ ℂ) 2)
    {v : BosonFock} (hv : v ∈ totalNumberDomain) :
    collectiveAnnihilOf f
        ⟨collectiveCreateOf f
            ⟨v, (collectiveCreateOf_domain f).symm ▸ totalNumberDomain_le_numberSqrtDomain hv⟩,
          (collectiveAnnihilOf_domain f).symm ▸ collectiveCreateOf_mem_numberSqrtDomain f hv⟩ -
      collectiveCreateOf f
        ⟨collectiveAnnihilOf f
            ⟨v, (collectiveAnnihilOf_domain f).symm ▸ totalNumberDomain_le_numberSqrtDomain hv⟩,
          (collectiveCreateOf_domain f).symm ▸ collectiveAnnihilOf_mem_numberSqrtDomain f hv⟩ =
      ((‖f‖ ^ 2 : ℝ) : ℂ) • v := by
  have h := collectiveAnnihilOf_collectiveCreateOf_sub f f hv
  rw [inner_self_eq_norm_sq_to_K] at h; simpa [Complex.ofReal_pow] using h

/-- Collective CCR $[C_s^\dagger, -C_s] v = P_1(2\sigma)\,v$ on `totalNumberDomain`
(line 584 of `arXiv:2412.05991v1`). -/
theorem comm_collectiveCreate_neg_collectiveAnnihil {s : ℂ} (hs : 1 / 2 < s.re)
    {v : BosonFock} (hv : v ∈ totalNumberDomain) :
    collectiveCreate s hs
        ⟨-collectiveAnnihil s hs
            ⟨v, (collectiveAnnihil_domain s hs).symm ▸ totalNumberDomain_le_numberSqrtDomain hv⟩,
          (collectiveCreate_domain s hs).symm ▸
            numberSqrtDomain.neg_mem (collectiveAnnihil_mem_numberSqrtDomain hs hv)⟩ -
      (-collectiveAnnihil s hs
        ⟨collectiveCreate s hs
            ⟨v, (collectiveCreate_domain s hs).symm ▸ totalNumberDomain_le_numberSqrtDomain hv⟩,
          (collectiveAnnihil_domain s hs).symm ▸ collectiveCreate_mem_numberSqrtDomain hs hv⟩) =
      (Real.primeZeta (2 * s.re) : ℂ) • v := by
  have hv' := totalNumberDomain_le_numberSqrtDomain hv
  have hsub : (⟨-collectiveAnnihil s hs ⟨v, (collectiveAnnihil_domain s hs).symm ▸ hv'⟩,
        (collectiveCreate_domain s hs).symm ▸
          numberSqrtDomain.neg_mem (collectiveAnnihil_mem_numberSqrtDomain hs hv)⟩ :
        (collectiveCreate s hs).domain) =
      -⟨collectiveAnnihil s hs ⟨v, (collectiveAnnihil_domain s hs).symm ▸ hv'⟩,
        (collectiveCreate_domain s hs).symm ▸ collectiveAnnihil_mem_numberSqrtDomain hs hv⟩ :=
    Subtype.ext rfl
  rw [hsub, (collectiveCreate s hs).map_neg, sub_neg_eq_add, neg_add_eq_sub]
  have hcr : collectiveCreate s hs ⟨v, (collectiveCreate_domain s hs).symm ▸ hv'⟩ =
      collectiveCreateOf (ampConj s hs) ⟨v, (collectiveCreateOf_domain _).symm ▸ hv'⟩ :=
    pmap_apply_congr (collectiveCreate_def s hs) _ _
  have han : collectiveAnnihil s hs ⟨v, (collectiveAnnihil_domain s hs).symm ▸ hv'⟩ =
      collectiveAnnihilOf (ampConj s hs) ⟨v, (collectiveAnnihilOf_domain _).symm ▸ hv'⟩ :=
    pmap_apply_congr (collectiveAnnihil_def s hs) _ _
  have h1 : collectiveAnnihil s hs
        ⟨collectiveCreate s hs ⟨v, (collectiveCreate_domain s hs).symm ▸ hv'⟩,
          (collectiveAnnihil_domain s hs).symm ▸ collectiveCreate_mem_numberSqrtDomain hs hv⟩ =
      collectiveAnnihilOf (ampConj s hs)
        ⟨collectiveCreateOf (ampConj s hs) ⟨v, (collectiveCreateOf_domain _).symm ▸ hv'⟩,
          (collectiveAnnihilOf_domain _).symm ▸
            collectiveCreateOf_mem_numberSqrtDomain (ampConj s hs) hv⟩ := by
    rw [pmap_apply_congr (collectiveAnnihil_def s hs) _
      ((collectiveAnnihilOf_domain _).symm ▸ collectiveCreate_mem_numberSqrtDomain hs hv)]
    congr 1; exact Subtype.ext hcr
  have h2 : collectiveCreate s hs
        ⟨collectiveAnnihil s hs ⟨v, (collectiveAnnihil_domain s hs).symm ▸ hv'⟩,
          (collectiveCreate_domain s hs).symm ▸ collectiveAnnihil_mem_numberSqrtDomain hs hv⟩ =
      collectiveCreateOf (ampConj s hs)
        ⟨collectiveAnnihilOf (ampConj s hs) ⟨v, (collectiveAnnihilOf_domain _).symm ▸ hv'⟩,
          (collectiveCreateOf_domain _).symm ▸
            collectiveAnnihilOf_mem_numberSqrtDomain (ampConj s hs) hv⟩ := by
    rw [pmap_apply_congr (collectiveCreate_def s hs) _
      ((collectiveCreateOf_domain _).symm ▸ collectiveAnnihil_mem_numberSqrtDomain hs hv)]
    congr 1; exact Subtype.ext han
  rw [h1, h2]
  have hccr := comm_collectiveAnnihilOf_collectiveCreateOf (ampConj s hs) hv
  rwa [norm_sq_ampConj hs] at hccr

end CollectiveCCR

/-! ### Iterated site powers and finite-prime product formula -/

section SiteIteration

private lemma ite_refl {α β : Type*} [DecidableEq α] (a : α) (x y : β) :
    (if a = a then x else y) = x :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma real_inv_fac_mul_sqrt (m : ℕ) :
    (m.factorial : ℝ)⁻¹ * Real.sqrt (m.factorial : ℝ) = (Real.sqrt (m.factorial : ℝ))⁻¹ := by
  have hne : Real.sqrt (m.factorial : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr m.factorial_pos)).ne'
  calc (m.factorial : ℝ)⁻¹ * Real.sqrt (m.factorial : ℝ)
      = (Real.sqrt (m.factorial : ℝ) * Real.sqrt (m.factorial : ℝ))⁻¹ *
          Real.sqrt (m.factorial : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
    _ = (Real.sqrt (m.factorial : ℝ))⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]

private lemma complex_inv_fac_mul_sqrt (m : ℕ) :
    (m.factorial : ℂ)⁻¹ * ((Real.sqrt (m.factorial : ℝ) : ℝ) : ℂ) =
      (((Real.sqrt (m.factorial : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, real_inv_fac_mul_sqrt]

/-- Finite linear span of the basis kets `ket k` ($k \in \mathbb{N}_+$) in `BosonFock`. -/
def finiteKetSpan : Submodule ℂ BosonFock :=
  Submodule.span ℂ (Set.range (ket : ℕ+ → BosonFock))

theorem ket_mem_finiteKetSpan (k : ℕ+) : ket k ∈ finiteKetSpan :=
  Submodule.subset_span ⟨k, rfl⟩

private lemma finiteKetSpan_le_siteDomain (p : Nat.Primes) : finiteKetSpan ≤ siteDomain p := by
  rw [finiteKetSpan, Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact ket_mem_siteDomain p k

private lemma createSite_mem_finiteKetSpan (p : Nat.Primes) {v : BosonFock}
    (hv : v ∈ finiteKetSpan) :
    createSite p ⟨v, (createSite_domain p).symm ▸ finiteKetSpan_le_siteDomain p hv⟩ ∈
      finiteKetSpan := by
  refine Submodule.span_induction (p := fun y _ ↦ ∀ hy : y ∈ (createSite p).domain,
      createSite p ⟨y, hy⟩ ∈ finiteKetSpan) ?_ ?_ ?_ ?_ hv _
  · rintro _ ⟨k, rfl⟩ hk
    rw [show (⟨ket k, hk⟩ : (createSite p).domain) = ⟨ket k, ket_mem_siteDomain p k⟩ from
      Subtype.ext rfl, createSite_ket]
    exact finiteKetSpan.smul_mem _ (ket_mem_finiteKetSpan _)
  · intro h0; rw [show (⟨0, h0⟩ : (createSite p).domain) = 0 from Subtype.ext rfl,
      (createSite p).map_zero]; exact finiteKetSpan.zero_mem
  · intro x y hx hy hfx hfy hxy
    have hx' := finiteKetSpan_le_siteDomain p hx; have hy' := finiteKetSpan_le_siteDomain p hy
    rw [show (⟨x + y, hxy⟩ : (createSite p).domain) = ⟨x, hx'⟩ + ⟨y, hy'⟩ from Subtype.ext rfl,
      (createSite p).map_add]; exact finiteKetSpan.add_mem (hfx hx') (hfy hy')
  · intro c x hx hfx hcx
    have hx' := finiteKetSpan_le_siteDomain p hx
    rw [show (⟨c • x, hcx⟩ : (createSite p).domain) = c • ⟨x, hx'⟩ from Subtype.ext rfl,
      (createSite p).map_smul]; exact finiteKetSpan.smul_mem c (hfx hx')

private def createSiteFinEnd (p : Nat.Primes) : Module.End ℂ finiteKetSpan where
  toFun v := ⟨createSite p ⟨v.1, (createSite_domain p).symm ▸ finiteKetSpan_le_siteDomain p v.2⟩,
    createSite_mem_finiteKetSpan p v.2⟩
  map_add' u v := Subtype.ext (by
    change createSite p ⟨(u + v).1, _⟩ = createSite p ⟨u.1, _⟩ + createSite p ⟨v.1, _⟩
    rw [show (⟨(u + v).1, _⟩ : (createSite p).domain) = ⟨u.1, _⟩ + ⟨v.1, _⟩ from Subtype.ext rfl,
      (createSite p).map_add])
  map_smul' c v := Subtype.ext (by
    change createSite p ⟨(c • v).1, _⟩ = c • createSite p ⟨v.1, _⟩
    rw [show (⟨(c • v).1, _⟩ : (createSite p).domain) = c • ⟨v.1, _⟩ from Subtype.ext rfl,
      (createSite p).map_smul])

/-- $n$-fold iteration of `createSite p` on the dense finite-particle span `finiteKetSpan`. -/
def iterCreateSite (p : Nat.Primes) (n : ℕ) (v : finiteKetSpan) : BosonFock :=
  ((createSiteFinEnd p ^ n) v : BosonFock)

/-- Iterated site creation on the vacuum:
$(\hat{a}_p^\dagger)^n |1\rangle = \sqrt{n!}\,|p^n\rangle$ (line 594). -/
theorem iterCreateSite_ket_one (p : Nat.Primes) (n : ℕ) :
    iterCreateSite p n ⟨ket 1, ket_mem_finiteKetSpan 1⟩ =
      ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) • ket ((p : ℕ+) ^ n) := by
  induction n with
  | zero => simp [iterCreateSite]
  | succ m ih =>
    have hstep : iterCreateSite p (m + 1) ⟨ket 1, ket_mem_finiteKetSpan 1⟩ =
        createSite p ⟨iterCreateSite p m ⟨ket 1, ket_mem_finiteKetSpan 1⟩,
          (createSite_domain p).symm ▸ finiteKetSpan_le_siteDomain p
            ((createSiteFinEnd p ^ m) ⟨ket 1, ket_mem_finiteKetSpan 1⟩).2⟩ := by
      dsimp [iterCreateSite]; rw [pow_succ', mul_apply_eq_comp]; rfl
    have hdom : (⟨iterCreateSite p m ⟨ket 1, ket_mem_finiteKetSpan 1⟩,
          (createSite_domain p).symm ▸ finiteKetSpan_le_siteDomain p
            ((createSiteFinEnd p ^ m) ⟨ket 1, ket_mem_finiteKetSpan 1⟩).2⟩ :
          (createSite p).domain) = ((Real.sqrt (m.factorial : ℝ) : ℝ) : ℂ) •
          ⟨ket ((p : ℕ+) ^ m), ket_mem_siteDomain p ((p : ℕ+) ^ m)⟩ := Subtype.ext ih
    rw [hstep, hdom, (createSite p).map_smul, createSite_ket, smul_smul, primeExp_prime_pow,
      ite_refl, pow_succ, Nat.factorial_succ]
    congr 1; push_cast; rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    congr 2; ring

private lemma summable_pow_div_sqrt_factorial {r : ℝ} (hr : 0 ≤ r) :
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

private lemma pnatPrimeProd_prime_pow (w : Nat.Primes → ℂ) (p : Nat.Primes) (n : ℕ) :
    pnatPrimeProd w ((p : ℕ+) ^ n) = w p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pnatPrimeProd_one]
  | succ m ih => rw [pow_succ, pnatPrimeProd_mul, ih, pnatPrimeProd_prime, pow_succ]

private lemma bosonExpVec_eq_pnatPrimeProd (f : lp (fun _ : Nat.Primes ↦ ℂ) 2) (k : ℕ+) :
    bosonExpVec f k = pnatPrimeProd f k / (factWeight k : ℂ) := by
  rw [bosonExpVec_apply, pnatPrimeProd_def]

private lemma bosonExpVec_singleSiteAmp_pow (p : Nat.Primes) (c : ℂ) (n : ℕ) :
    bosonExpVec (lp.single 2 p c) ((p : ℕ+) ^ n) =
      c ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) := by
  rw [bosonExpVec_eq_pnatPrimeProd, pnatPrimeProd_prime_pow, lp.single_apply, Pi.single_eq_same,
    factWeight_prime_pow]

private lemma bosonExpVec_singleSiteAmp_eq_zero (p : Nat.Primes) (c : ℂ) {k : ℕ+}
    (hk : ∀ n : ℕ, k ≠ (p : ℕ+) ^ n) : bosonExpVec (lp.single 2 p c) k = 0 := by
  obtain ⟨q, hq_mem, hqp⟩ : ∃ q ∈ primeFactorFinset k, q ≠ p := by
    by_contra hnone; push Not at hnone
    exact hk (primeExp p k) ((prod_primeExp_eq_self_of_subset fun q hq ↦
      Finset.mem_singleton.mpr (hnone q hq)).symm.trans (Finset.prod_singleton _ p))
  have hpos := primeExp_pos_of_dvd (mem_primeFactorFinset_iff.mp hq_mem)
  rw [bosonExpVec_eq_pnatPrimeProd, pnatPrimeProd_def, ← Finset.mul_prod_erase _ _ hq_mem,
    lp.single_apply, Pi.single_eq_of_ne hqp, zero_pow hpos.ne', zero_mul, zero_div]

/-- Single-site coherent exponential formula for general parameter $c \in \mathbb{C}$. -/
theorem hasSum_exp_createSite_ket_one_of (p : Nat.Primes) (c : ℂ) :
    HasSum (fun n : ℕ ↦ (c ^ n / (n.factorial : ℂ)) •
        iterCreateSite p n ⟨ket 1, ket_mem_finiteKetSpan 1⟩)
      (bosonExpVec (lp.single 2 p c)) := by
  have hterm : (fun n : ℕ ↦ (c ^ n / (n.factorial : ℂ)) •
        iterCreateSite p n ⟨ket 1, ket_mem_finiteKetSpan 1⟩) =
      fun n : ℕ ↦ (c ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) • ket ((p : ℕ+) ^ n) := by
    ext n; rw [iterCreateSite_ket_one, smul_smul, div_eq_mul_inv, mul_assoc,
      complex_inv_fac_mul_sqrt, Complex.ofReal_inv, ← div_eq_mul_inv]
  rw [hterm]
  let φ : ℕ ↪ ℕ+ := ⟨fun n ↦ (p : ℕ+) ^ n, fun m n h ↦ by
    have hp := congrArg (primeExp p) h; simpa [primeExp_prime_pow] using hp⟩
  have hsupp : ∀ k ∉ Set.range φ, bosonExpVec (lp.single 2 p c) k • ket k = 0 := fun k hk ↦ by
    rw [bosonExpVec_singleSiteAmp_eq_zero p c (fun n hn ↦ hk ⟨n, hn.symm⟩), zero_smul]
  refine ((φ.injective.hasSum_iff hsupp).mpr (hasSum_ket_repr _)).congr_fun fun n ↦ ?_
  change _ = bosonExpVec (lp.single 2 p c) ((p : ℕ+) ^ n) • ket ((p : ℕ+) ^ n)
  rw [bosonExpVec_singleSiteAmp_pow]

/-- Single-site coherent exponential formula for $c = p^{-s^*}$ (line 596):
$\exp(p^{-s^*} \hat{a}_p^\dagger) |1\rangle =
\sum_{n=0}^\infty \frac{p^{-n s^*}}{\sqrt{n!}}\,|p^n\rangle$. -/
theorem hasSum_exp_createSite_ket_one (p : Nat.Primes) (s : ℂ) :
    HasSum (fun n : ℕ ↦ ((p : ℂ) ^ (-(n : ℂ) * star s) / (n.factorial : ℂ)) •
        iterCreateSite p n ⟨ket 1, ket_mem_finiteKetSpan 1⟩)
      (bosonExpVec (lp.single 2 p ((p : ℂ) ^ (-star s)))) := by
  refine (hasSum_exp_createSite_ket_one_of p ((p : ℂ) ^ (-star s))).congr_fun fun n ↦ ?_
  have hpow : ((p : ℂ) ^ (-star s)) ^ n = (p : ℂ) ^ (-(n : ℂ) * star s) := by
    rw [← Complex.cpow_nat_mul]; congr 1; ring
  rw [hpow]

private lemma pnat_divExact_mul_right (j a : ℕ+) : PNat.divExact (j * a) a = j :=
  PNat.eq <| Nat.eq_of_mul_eq_mul_left a.pos
    ((congrArg PNat.val (PNat.mul_div_exact (dvd_mul_left a j))).trans
      (congrArg PNat.val (mul_comm j a)))

private lemma pnat_divExact_one (k : ℕ+) : PNat.divExact k 1 = k := by
  simpa only [one_mul] using PNat.mul_div_exact (one_dvd k)

private lemma shiftByPrimePow_norm_sq_aux (q : Nat.Primes) (m : ℕ) (v : BosonFock) :
    Summable (fun k : ℕ+ ↦ ‖if _ : (q : ℕ+) ^ m ∣ k then
        v (PNat.divExact k ((q : ℕ+) ^ m)) else 0‖ ^ 2) ∧
      (∑' k : ℕ+, ‖if _ : (q : ℕ+) ^ m ∣ k then
        v (PNat.divExact k ((q : ℕ+) ^ m)) else 0‖ ^ 2) = ∑' j : ℕ+, ‖v j‖ ^ 2 := by
  let φ : ℕ+ ↪ ℕ+ := ⟨fun j ↦ j * (q : ℕ+) ^ m, fun _ _ h ↦ mul_right_cancel h⟩
  have hsupp : ∀ k ∉ Set.range φ, ‖if _ : (q : ℕ+) ^ m ∣ k then
      v (PNat.divExact k ((q : ℕ+) ^ m)) else 0‖ ^ 2 = 0 := fun k hk ↦ by
    have hnd : ¬ (q : ℕ+) ^ m ∣ k := fun ⟨j, hj⟩ ↦
      hk ⟨j, (mul_comm j ((q : ℕ+) ^ m)).trans hj.symm⟩
    rw [dite_eq_right hnd, norm_zero, zero_pow two_ne_zero]
  have hcomp : ∀ j : ℕ+, ((fun k : ℕ+ ↦ ‖if _ : (q : ℕ+) ^ m ∣ k then
      v (PNat.divExact k ((q : ℕ+) ^ m)) else 0‖ ^ 2) ∘ φ) j = ‖v j‖ ^ 2 := fun j ↦ by
    change ‖if _ : (q : ℕ+) ^ m ∣ j * (q : ℕ+) ^ m then
      v (PNat.divExact (j * (q : ℕ+) ^ m) ((q : ℕ+) ^ m)) else 0‖ ^ 2 = ‖v j‖ ^ 2
    rw [dite_eq_left (dvd_mul_left _ _), pnat_divExact_mul_right]
  have hsum := (φ.injective.hasSum_iff hsupp).mp ((summable_lp_norm_sq v).hasSum.congr_fun hcomp)
  exact ⟨hsum.summable, hsum.tsum_eq⟩

private def shiftByPrimePow (q : Nat.Primes) (m : ℕ) : BosonFock →ₗᵢ[ℂ] BosonFock where
  toFun v := ⟨fun k : ℕ+ ↦ if _ : (q : ℕ+) ^ m ∣ k then
      v (PNat.divExact k ((q : ℕ+) ^ m)) else 0,
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (shiftByPrimePow_norm_sq_aux q m v).1)⟩
  map_add' u v := by
    ext k; change (if _ : _ then (u + v) _ else 0) =
      (if _ : _ then u _ else 0) + (if _ : _ then v _ else 0); split_ifs <;> simp
  map_smul' c v := by
    ext k; change (if _ : _ then (c • v) _ else 0) = c * (if _ : _ then v _ else 0)
    split_ifs <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      (⟨fun k : ℕ+ ↦ if _ : (q : ℕ+) ^ m ∣ k then v (PNat.divExact k ((q : ℕ+) ^ m)) else 0,
        memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (shiftByPrimePow_norm_sq_aux q m v).1)⟩ : BosonFock)
    have h2 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    change ‖(⟨_, _⟩ : BosonFock)‖ ^ 2 = ‖v‖ ^ 2
    rw [h1, h2, (shiftByPrimePow_norm_sq_aux q m v).2]

private lemma shiftByPrimePow_apply (q : Nat.Primes) (m : ℕ) (v : BosonFock) (k : ℕ+) :
    shiftByPrimePow q m v k =
      if _ : (q : ℕ+) ^ m ∣ k then v (PNat.divExact k ((q : ℕ+) ^ m)) else 0 := rfl

private lemma shiftByPrimePow_zero (q : Nat.Primes) (v : BosonFock) :
    shiftByPrimePow q 0 v = v := by
  ext k; change shiftByPrimePow q 0 v k = v k
  rw [shiftByPrimePow_apply, pow_zero, dite_eq_left (one_dvd k), pnat_divExact_one]

private lemma singleSite_vanish_of_dvd {q p : Nat.Primes} (hqp : q ≠ p) (c : ℂ)
    {k : ℕ+} (hk : (q : ℕ+) ∣ k) : bosonExpVec (lp.single 2 p c) k = 0 := by
  refine bosonExpVec_singleSiteAmp_eq_zero p c fun n hn ↦ ?_; subst hn
  have h1 := mem_primeFactorFinset_iff.mpr hk
  rw [mem_primeFactorFinset_iff, PNat.dvd_iff, PNat.pow_coe, Nat.Primes.coe_pnat_nat,
    Nat.Primes.coe_pnat_nat] at h1
  rcases p.property.eq_one_or_self_of_dvd q (q.property.dvd_of_dvd_pow h1) with h0 | hpeq
  · exact q.property.ne_one h0
  · exact hqp (Subtype.ext hpeq)

private lemma shiftByPrimePow_mem_siteDomain {q : Nat.Primes} {v : BosonFock}
    (hv : ∀ k : ℕ+, (q : ℕ+) ∣ k → v k = 0) (m : ℕ) :
    shiftByPrimePow q m v ∈ siteDomain q := by
  rw [mem_siteDomain_iff]
  refine ((summable_lp_norm_sq (shiftByPrimePow q m v)).mul_right (m : ℝ)).congr fun k ↦ ?_
  by_cases h0 : shiftByPrimePow q m v k = 0
  · simp [h0]
  · rw [shiftByPrimePow_apply] at h0 ⊢
    split_ifs at h0 with hdvd
    · have hnd : ¬ (q : ℕ+) ∣ PNat.divExact k ((q : ℕ+) ^ m) := fun hd ↦ h0 (hv _ hd)
      have hexp : primeExp q k = m := by
        rw [← PNat.mul_div_exact hdvd, primeExp_mul, primeExp_prime_pow, ite_refl,
          primeExp_eq_zero_of_not_dvd hnd, add_zero]
      rw [dite_eq_left hdvd, hexp]
    · exact absurd rfl h0

private lemma createSite_shiftByPrimePow {q : Nat.Primes} {v : BosonFock}
    (hv : ∀ k : ℕ+, (q : ℕ+) ∣ k → v k = 0) (m : ℕ) :
    createSite q ⟨shiftByPrimePow q m v,
        (createSite_domain q).symm ▸ shiftByPrimePow_mem_siteDomain hv m⟩ =
      ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) • shiftByPrimePow q (m + 1) v := by
  ext k; erw [createSite_apply]; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  erw [shiftByPrimePow_apply, shiftByPrimePow_apply]
  by_cases hqk : (q : ℕ+) ∣ k
  · rw [dite_eq_left hqk]
    by_cases hqm1 : (q : ℕ+) ^ (m + 1) ∣ k
    · rw [dite_eq_left hqm1]
      have hqm : (q : ℕ+) ^ m ∣ PNat.divExact k q := by
        obtain ⟨j, hj⟩ := hqm1; refine ⟨j, PNat.eq <| Nat.eq_of_mul_eq_mul_left (q : ℕ+).pos ?_⟩
        have heq : (q : ℕ+) * PNat.divExact k q = (q : ℕ+) * ((q : ℕ+) ^ m * j) := by
          rw [PNat.mul_div_exact hqk, hj, pow_succ', mul_assoc]
        simpa only [PNat.mul_coe] using congrArg PNat.val heq
      have hdiv_eq : PNat.divExact (PNat.divExact k q) ((q : ℕ+) ^ m) =
          PNat.divExact k ((q : ℕ+) ^ (m + 1)) := by
        refine PNat.eq <| Nat.eq_of_mul_eq_mul_left ((q : ℕ+) ^ (m + 1)).pos ?_
        have heq : (q : ℕ+) ^ (m + 1) * PNat.divExact (PNat.divExact k q) ((q : ℕ+) ^ m) =
            (q : ℕ+) ^ (m + 1) * PNat.divExact k ((q : ℕ+) ^ (m + 1)) := by
          calc (q : ℕ+) ^ (m + 1) * PNat.divExact (PNat.divExact k q) ((q : ℕ+) ^ m)
              = (q : ℕ+) * ((q : ℕ+) ^ m * PNat.divExact (PNat.divExact k q) ((q : ℕ+) ^ m)) := by
                rw [pow_succ', mul_assoc]
            _ = (q : ℕ+) * PNat.divExact k q := by rw [PNat.mul_div_exact hqm]
            _ = k := PNat.mul_div_exact hqk
            _ = (q : ℕ+) ^ (m + 1) * PNat.divExact k ((q : ℕ+) ^ (m + 1)) :=
                (PNat.mul_div_exact hqm1).symm
        simpa only [PNat.mul_coe] using congrArg PNat.val heq
      rw [dite_eq_left hqm, hdiv_eq]
      by_cases hnd : (q : ℕ+) ∣ PNat.divExact k ((q : ℕ+) ^ (m + 1))
      · rw [hv _ hnd, mul_zero, mul_zero]
      · have hexp : primeExp q k = m + 1 := by
          rw [← PNat.mul_div_exact hqm1, primeExp_mul, primeExp_prime_pow, ite_refl,
            primeExp_eq_zero_of_not_dvd hnd, add_zero]
        rw [hexp]; push_cast; rfl
    · rw [dite_eq_right hqm1, mul_zero]
      by_cases hqm : (q : ℕ+) ^ m ∣ PNat.divExact k q
      · exact False.elim (hqm1 (by
          obtain ⟨j, hj⟩ := hqm; refine ⟨j, ?_⟩
          calc k = (q : ℕ+) * PNat.divExact k q := (PNat.mul_div_exact hqk).symm
            _ = (q : ℕ+) * ((q : ℕ+) ^ m * j) := by rw [hj]
            _ = (q : ℕ+) ^ (m + 1) * j := by rw [pow_succ', mul_assoc]))
      · rw [dite_eq_right hqm, mul_zero]
  · have hqm1 : ¬ (q : ℕ+) ^ (m + 1) ∣ k := fun h ↦
      hqk (dvd_trans (by rw [pow_succ']; exact dvd_mul_right _ _) h)
    rw [dite_eq_right hqk, dite_eq_right hqm1, mul_zero]

/-- Iterated application of $\hat{a}_q^\dagger$ (`m` times) to a vector $v$ supported away from
prime $q$: $\bigl(\hat{a}_q^\dagger\bigr)^m v = \sqrt{m!}\,S_{q^m}(v)$. -/
def iterCreateSiteAway (q : Nat.Primes) (m : ℕ) (v : BosonFock) : BosonFock :=
  ((Real.sqrt (m.factorial : ℝ) : ℝ) : ℂ) • shiftByPrimePow q m v

theorem iterCreateSiteAway_zero (q : Nat.Primes) (v : BosonFock) :
    iterCreateSiteAway q 0 v = v := by
  rw [iterCreateSiteAway, shiftByPrimePow_zero, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one,
    Complex.ofReal_one, one_smul]

theorem iterCreateSiteAway_mem_siteDomain {q : Nat.Primes} {v : BosonFock}
    (hv : ∀ k : ℕ+, (q : ℕ+) ∣ k → v k = 0) (m : ℕ) :
    iterCreateSiteAway q m v ∈ siteDomain q :=
  (siteDomain q).smul_mem _ (shiftByPrimePow_mem_siteDomain hv m)

theorem createSite_iterCreateSiteAway {q : Nat.Primes} {v : BosonFock}
    (hv : ∀ k : ℕ+, (q : ℕ+) ∣ k → v k = 0) (m : ℕ) :
    createSite q ⟨iterCreateSiteAway q m v,
        (createSite_domain q).symm ▸ iterCreateSiteAway_mem_siteDomain hv m⟩ =
      iterCreateSiteAway q (m + 1) v := by
  have hsub : (⟨iterCreateSiteAway q m v,
        (createSite_domain q).symm ▸ iterCreateSiteAway_mem_siteDomain hv m⟩ :
        (createSite q).domain) = ((Real.sqrt (m.factorial : ℝ) : ℝ) : ℂ) •
        ⟨shiftByPrimePow q m v,
          (createSite_domain q).symm ▸ shiftByPrimePow_mem_siteDomain hv m⟩ := Subtype.ext rfl
  rw [hsub, (createSite q).map_smul, createSite_shiftByPrimePow hv m, iterCreateSiteAway,
    smul_smul, Nat.factorial_succ]
  congr 1; push_cast; rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  congr 2; ring

private lemma bosonExpVec_singleSitePair_mul_pow {q p : Nat.Primes} (hqp : q ≠ p) (d c : ℂ)
    (m n : ℕ) :
    bosonExpVec (lp.single 2 p c + lp.single 2 q d) ((q : ℕ+) ^ m * (p : ℕ+) ^ n) =
      (d ^ m * c ^ n) /
        (((Real.sqrt (m.factorial : ℝ) : ℝ) : ℂ) * ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) := by
  rw [bosonExpVec_eq_pnatPrimeProd]
  have hcop : Nat.Coprime (((q : ℕ+) ^ m : ℕ+) : ℕ) (((p : ℕ+) ^ n : ℕ+) : ℕ) := by
    simpa only [PNat.pow_coe, Nat.Primes.coe_pnat_nat] using
      ((Nat.coprime_primes q.prop p.prop).mpr (Subtype.coe_ne_coe.mpr hqp)).pow m n
  rw [pnatPrimeProd_mul, pnatPrimeProd_prime_pow, pnatPrimeProd_prime_pow,
    factWeight_mul_of_coprime hcop, factWeight_prime_pow, factWeight_prime_pow]
  simp only [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_eq_of_ne hqp,
    Pi.single_eq_of_ne hqp.symm, Pi.single_eq_same, zero_add, add_zero]
  push_cast; rfl

private lemma bosonExpVec_singleSitePair_eq_zero {q p : Nat.Primes} (hqp : q ≠ p) (d c : ℂ)
    {k : ℕ+} (hk : ¬ ∃ m n : ℕ, k = (q : ℕ+) ^ m * (p : ℕ+) ^ n) :
    bosonExpVec (lp.single 2 p c + lp.single 2 q d) k = 0 := by
  obtain ⟨r, hr_mem, hrqp⟩ : ∃ r ∈ primeFactorFinset k, r ≠ q ∧ r ≠ p := by
    by_contra hnone; push Not at hnone; refine hk ⟨primeExp q k, primeExp p k, ?_⟩
    exact (prod_primeExp_eq_self_of_subset fun r hr ↦ by
      by_cases hrq : r = q
      · rw [hrq]; exact Finset.mem_insert_self q {p}
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hnone r hr hrq))).symm.trans
      (by rw [Finset.prod_insert (Finset.notMem_singleton.mpr hqp), Finset.prod_singleton])
  have hpos := primeExp_pos_of_dvd (mem_primeFactorFinset_iff.mp hr_mem)
  rw [bosonExpVec_eq_pnatPrimeProd, pnatPrimeProd_def, ← Finset.mul_prod_erase _ _ hr_mem]
  simp only [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_eq_of_ne hrqp.2,
    Pi.single_eq_of_ne hrqp.1, add_zero, zero_pow hpos.ne', zero_mul, zero_div]

private lemma primePow_primeExp_dvd (q : Nat.Primes) (k : ℕ+) :
    (q : ℕ+) ^ primeExp q k ∣ k := by
  refine ⟨∏ r ∈ (primeFactorFinset k).erase q, (r : ℕ+) ^ primeExp r k, ?_⟩
  by_cases hq_mem : q ∈ primeFactorFinset k
  · conv_lhs => rw [← prod_primeExp_eq_self k, ← Finset.mul_prod_erase _ _ hq_mem]
  · rw [primeExp_eq_zero_of_not_dvd (mem_primeFactorFinset_iff.not.mp hq_mem), pow_zero,
      Finset.erase_eq_of_notMem hq_mem, one_mul, prod_primeExp_eq_self]

/-- Two-prime exponential product formula (line 600 of `arXiv:2412.05991v1`):
$\exp(d \hat{a}_q^\dagger) \exp(c \hat{a}_p^\dagger) |1\rangle$ equals the joint norm-convergent
series $\sum_{m, n} \frac{d^m c^n}{\sqrt{m!}\sqrt{n!}} |q^m p^n\rangle$ for distinct primes
$q \ne p$. -/
theorem hasSum_exp_createSite_pair_ket_one {q p : Nat.Primes} (hqp : q ≠ p) (d c : ℂ) :
    HasSum (fun m : ℕ ↦ (d ^ m / (m.factorial : ℂ)) •
        iterCreateSiteAway q m (bosonExpVec (lp.single 2 p c)))
      (bosonExpVec (lp.single 2 p c + lp.single 2 q d)) ∧
    HasSum (fun mn : ℕ × ℕ ↦
        ((d ^ mn.1 * c ^ mn.2) /
          (((Real.sqrt (mn.1.factorial : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt (mn.2.factorial : ℝ) : ℝ) : ℂ))) •
          ket ((q : ℕ+) ^ mn.1 * (p : ℕ+) ^ mn.2))
      (bosonExpVec (lp.single 2 p c + lp.single 2 q d)) := by
  have h1_sum : Summable (fun m : ℕ ↦ ‖(d ^ m / (m.factorial : ℂ)) •
      iterCreateSiteAway q m (bosonExpVec (lp.single 2 p c))‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_pow_div_sqrt_factorial (norm_nonneg d)).mul_right
        ‖bosonExpVec (lp.single 2 p c)‖)
    rw [iterCreateSiteAway, smul_smul, norm_smul, (shiftByPrimePow q m).norm_map, norm_mul,
      norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv, mul_assoc (‖d‖ ^ m),
      real_inv_fac_mul_sqrt, ← div_eq_mul_inv]
  obtain ⟨L, hL⟩ := h1_sum.of_norm
  have hL_eq : L = bosonExpVec (lp.single 2 p c + lp.single 2 q d) := by
    ext k
    change (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 k) L =
      bosonExpVec (lp.single 2 p c + lp.single 2 q d) k
    have hk_lim := hL.mapL (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 k)
    have hterm_m : ∀ m : ℕ, (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 k)
        ((d ^ m / (m.factorial : ℂ)) •
          iterCreateSiteAway q m (bosonExpVec (lp.single 2 p c))) =
        if m = primeExp q k then
          bosonExpVec (lp.single 2 p c + lp.single 2 q d) k
        else 0 := fun m ↦ by
      change (d ^ m / (m.factorial : ℂ)) * (((Real.sqrt (m.factorial : ℝ) : ℝ) : ℂ) *
        shiftByPrimePow q m (bosonExpVec (lp.single 2 p c)) k) = _
      rw [shiftByPrimePow_apply]
      by_cases hdvd : (q : ℕ+) ^ m ∣ k
      · rw [dite_eq_left hdvd]
        by_cases heq : m = primeExp q k
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h), ← mul_assoc, div_eq_mul_inv,
            mul_assoc (d ^ m), complex_inv_fac_mul_sqrt, Complex.ofReal_inv, ← div_eq_mul_inv]
          by_cases hpow : ∃ n : ℕ, PNat.divExact k ((q : ℕ+) ^ m) = (p : ℕ+) ^ n
          · obtain ⟨n, hn⟩ := hpow
            have hk_eq : k = (q : ℕ+) ^ m * (p : ℕ+) ^ n := by
              rw [← hn, PNat.mul_div_exact hdvd]
            rw [hn, bosonExpVec_singleSiteAmp_pow, hk_eq,
              bosonExpVec_singleSitePair_mul_pow hqp d c m n]
            ring
          · push Not at hpow
            have hk_not : ¬ ∃ m' n : ℕ, k = (q : ℕ+) ^ m' * (p : ℕ+) ^ n := by
              rintro ⟨m', n, rfl⟩
              have hm' : m' = m := by
                rw [primeExp_mul, primeExp_prime_pow, primeExp_prime_pow, ite_refl,
                  ite_eq_right hqp, add_zero] at heq
                exact heq.symm
              rw [← hm'] at hpow
              exact hpow n (by rw [mul_comm ((q : ℕ+) ^ m'), pnat_divExact_mul_right])
            rw [bosonExpVec_singleSiteAmp_eq_zero p c hpow, mul_zero,
              bosonExpVec_singleSitePair_eq_zero hqp d c hk_not]
        · rw [ite_eq_right heq]
          have hd_q : (q : ℕ+) ∣ PNat.divExact k ((q : ℕ+) ^ m) := by
            by_contra hnd; apply heq
            calc m = primeExp q ((q : ℕ+) ^ m * PNat.divExact k ((q : ℕ+) ^ m)) := by
                  rw [primeExp_mul, primeExp_prime_pow, ite_refl,
                    primeExp_eq_zero_of_not_dvd hnd, add_zero]
              _ = primeExp q k := by rw [PNat.mul_div_exact hdvd]
          rw [singleSite_vanish_of_dvd hqp c hd_q, mul_zero, mul_zero]
      · rw [dite_eq_right hdvd, mul_zero, mul_zero]
        by_cases heq : m = primeExp q k
        · exact False.elim (hdvd (by rw [heq]; exact primePow_primeExp_dvd q k))
        · rw [ite_eq_right heq]
    let val := bosonExpVec (lp.single 2 p c + lp.single 2 q d) k
    have hsum_k : HasSum (fun m : ℕ ↦ if m = primeExp q k then val else 0)
        ((lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 k) L) :=
      hk_lim.congr_fun fun m ↦ (hterm_m m).symm
    have hite : HasSum (fun m : ℕ ↦ if m = primeExp q k then val else 0) val :=
      (hasSum_ite_eq (primeExp q k) val).congr_fun fun m ↦ by split_ifs <;> rfl
    exact hsum_k.unique hite
  rw [hL_eq] at hL; refine ⟨hL, ?_⟩
  let ψ : ℕ × ℕ ↪ ℕ+ := ⟨fun mn ↦ (q : ℕ+) ^ mn.1 * (p : ℕ+) ^ mn.2, fun a b h ↦ by
    have hq1 := congrArg (primeExp q) h; have hp1 := congrArg (primeExp p) h
    simp only [primeExp_mul, primeExp_prime_pow, ite_eq_right hqp,
      ite_eq_right hqp.symm, add_zero, zero_add] at hq1 hp1
    exact Prod.ext hq1 hp1⟩
  have hsupp : ∀ k ∉ Set.range ψ,
      bosonExpVec (lp.single 2 p c + lp.single 2 q d) k • ket k = 0 := fun k hk ↦ by
    rw [bosonExpVec_singleSitePair_eq_zero hqp d c (fun ⟨m, n, h⟩ ↦ hk ⟨(m, n), h.symm⟩),
      zero_smul]
  refine ((ψ.injective.hasSum_iff hsupp).mpr (hasSum_ket_repr _)).congr_fun fun ⟨m, n⟩ ↦ ?_
  dsimp only [ψ, Function.comp_apply, Function.Embedding.coeFn_mk]
  congr 1
  exact (bosonExpVec_singleSitePair_mul_pow hqp d c m n).symm

end SiteIteration

end Papers.arxiv_2412_05991

end
