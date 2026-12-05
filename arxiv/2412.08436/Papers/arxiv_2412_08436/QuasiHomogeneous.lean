/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Pokora, "On Poincaré polynomials for
   plane curves with quasi‐homogeneous singularities", arXiv:2412.08436,
   https://arxiv.org/abs/2412.08436, DOI: https://doi.org/10.1112/blms.70112. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08436.AnalyticGerm
public import Papers.arxiv_2412_08436.LocalIntersection

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# Local Biholomorphisms, Quasi-Homogeneous Plane Curve Germs, and Analytic $A_k$ Singularities

Convergent complex analytic coordinate-change invariance, quasi-homogeneity, K. Saito's forward
theorem ($\tau = \mu$), and analytic $A_k$ singularities on
$\mathbb{C}\{x, y\} = \mathrm{TauCeti.analyticGerms}\,\mathbb{C}\,(0 : \mathrm{Fin}\,2 \to
\mathbb{C})$:
1. Local biholomorphisms `IsLocalBiholomorphismAtZero`, pullback automorphisms `pullbackAlgEquiv`,
   the chain rule `analyticGermPDeriv_pullbackAlgHom`, and biholomorphic invariance of
   Jacobian/Tjurina ideals, $\mu$, $\tau$, $I_0$, orders, smooth branches, and ordinary
   singularities;
2. Quasi-homogeneous germs `IsQuasiHomogeneous`, biholomorphic and unit invariance (via analytic
   $d$-th roots and weighted rescalings), K. Saito's forward theorem $\tau = \mu$, and ordinary
   $r$-fold bridges on $\mathbb{C}\{x, y\}$;
3. Analytic $A_k$ singularities `IsAnalyticASingularity`, $\mu = \tau = k$, two-branch intersection
   multiplicity extraction for $A_{2m - 1}$ products, and complex witnesses (including the
   non-quasi-homogeneous ordinary quintic $x^5 + y^5 + x^3 y^3$ with $\mu = 16$, $\tau = 15$).

## Source correspondence
Corresponds to Section 2 quasi-homogeneous singularities and K. Saito's theorem
(`\tau_p = \mu_p`, `\cite{KS}`), and Section 3 $A_k$ singularity theory (`\cite{arnold}`) of
`arXiv:2412.08436` (`source.tex`, lines 170--172, 289--326).

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2412_08436

open Filter Finset Function Topology
open TauCeti (analyticGerms)
open TauCeti.analyticGerms
open scoped MvPowerSeries

local notation "𝒪₂" => analyticGerms ℂ (0 : Fin 2 → ℂ)
local notation "𝔪₂" => IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 2 → ℂ))
local notation "𝔪_ps" => IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℂ)

/-! ### 1. Local biholomorphisms at `0 : Fin 2 → ℂ` and pullback automorphisms -/

section LocalBiholomorphism
/-- A map $g : \mathbb{C}^2 \to \mathbb{C}^2$ is a local biholomorphism at $0$ if it is
complex-analytic at $0$, fixes $0$, and has invertible Fréchet derivative $Dg(0)$. -/
def IsLocalBiholomorphismAtZero (g : (Fin 2 → ℂ) → (Fin 2 → ℂ)) : Prop :=
  AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ ∃ L : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ), fderiv ℂ g 0 = L
/-- Definitional unfolding of `IsLocalBiholomorphismAtZero`. -/
theorem isLocalBiholomorphismAtZero_def (g : (Fin 2 → ℂ) → (Fin 2 → ℂ)) :
    IsLocalBiholomorphismAtZero g ↔
      AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
        ∃ L : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ), fderiv ℂ g 0 = L := by rfl
/-- The identity map on $\mathbb{C}^2$ is a local biholomorphism at the origin. -/
theorem IsLocalBiholomorphismAtZero.id :
    IsLocalBiholomorphismAtZero (_root_.id : (Fin 2 → ℂ) → (Fin 2 → ℂ)) :=
  ⟨analyticAt_id, rfl, ContinuousLinearEquiv.refl ℂ _, (hasFDerivAt_id (0 : Fin 2 → ℂ)).fderiv⟩
/-- Local biholomorphisms fixing the origin are closed under composition. -/
theorem IsLocalBiholomorphismAtZero.comp {g h : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) (hh : IsLocalBiholomorphismAtZero h) :
    IsLocalBiholomorphismAtZero (g ∘ h) := by
  obtain ⟨hg_an, hg0, Lg, hLg⟩ := hg; obtain ⟨hh_an, hh0, Lh, hLh⟩ := hh
  refine ⟨hg_an.comp_of_eq hh_an hh0, by simp [hh0, hg0], Lh.trans Lg, ?_⟩
  rw [fderiv_comp (0 : Fin 2 → ℂ) (hh0.symm ▸ hg_an.differentiableAt) hh_an.differentiableAt,
    hh0, hLg, hLh]; rfl
/-- **Analytic inverse function theorem at $0$**: every local biholomorphism at $0$ admits a local
biholomorphic inverse fixing $0$. -/
theorem IsLocalBiholomorphismAtZero.exists_localInverse {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) :
    ∃ h : (Fin 2 → ℂ) → (Fin 2 → ℂ), IsLocalBiholomorphismAtZero h ∧
      (fun z ↦ h (g z)) =ᶠ[𝓝 0] _root_.id ∧ (fun z ↦ g (h z)) =ᶠ[𝓝 0] _root_.id := by
  obtain ⟨hg_an, hg0, L, hL⟩ := hg
  obtain ⟨Θ, hΘ, h0_src, -, -, hΘ_an⟩ :=
    hg_an.exists_openPartialHomeomorph hL (Filter.univ_mem : Set.univ ∈ 𝓝 (0 : Fin 2 → ℂ))
  have h0_tgt : (0 : Fin 2 → ℂ) ∈ Θ.target := by simpa [hΘ, hg0] using Θ.map_source h0_src
  have hh_an : AnalyticAt ℂ Θ.symm 0 := hΘ_an 0 h0_tgt
  have hleft : (fun z ↦ Θ.symm (g z)) =ᶠ[𝓝 0] _root_.id := by
    filter_upwards [Θ.open_source.mem_nhds h0_src] with z hz
    exact hΘ ▸ Θ.left_inv hz
  have hright : (fun z ↦ g (Θ.symm z)) =ᶠ[𝓝 0] _root_.id := by
    filter_upwards [Θ.open_target.mem_nhds h0_tgt] with z hz
    exact hΘ ▸ Θ.right_inv hz
  refine ⟨Θ.symm, ⟨hh_an, (congrArg Θ.symm (by rw [hΘ, hg0] : (0 : Fin 2 → ℂ) = Θ 0)).trans
    (Θ.left_inv h0_src), L.symm, ?_⟩, hleft, hright⟩
  have hc := (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hleft).trans (hasFDerivAt_id (0 : _)).fderiv
  change fderiv ℂ (Θ.symm ∘ g) 0 = _ at hc
  rw [fderiv_comp (0 : Fin 2 → ℂ) (hg0.symm ▸ hh_an.differentiableAt) hg_an.differentiableAt,
    hg0, hL] at hc
  exact ContinuousLinearMap.ext fun v ↦ by
    simpa using congrArg (fun T : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) ↦ T (L.symm v)) hc
/-- The `ℂ`-algebra automorphism of $\mathbb{C}\{x, y\}$ induced by pullback along `g`. -/
noncomputable def pullbackAlgEquiv (g : (Fin 2 → ℂ) → (Fin 2 → ℂ))
    (hg : IsLocalBiholomorphismAtZero g) : 𝒪₂ ≃ₐ[ℂ] 𝒪₂ :=
  let h := hg.exists_localInverse.choose; let hh := hg.exists_localInverse.choose_spec
  AlgEquiv.ofRingEquiv (f := equivOfInverse g h hg.1 hh.1.1 hg.2.1 hh.2.1 hh.2.2) fun c ↦
    (equivOfInverse_apply g h hg.1 hh.1.1 hg.2.1 hh.2.1 hh.2.2 _).trans
      (pullback_algebraMap g hg.1 hg.2.1 c)
/-- Pullback along a local biholomorphism acts on germs as `pullbackAlgHom`. -/
@[simp, grind =] theorem pullbackAlgEquiv_apply (g : (Fin 2 → ℂ) → (Fin 2 → ℂ))
    (hg : IsLocalBiholomorphismAtZero g) (φ : 𝒪₂) :
    pullbackAlgEquiv g hg φ = pullbackAlgHom g hg.1 hg.2.1 φ := by
  rw [pullbackAlgHom_apply]
  exact equivOfInverse_apply g hg.exists_localInverse.choose hg.1
    hg.exists_localInverse.choose_spec.1.1 hg.2.1
    hg.exists_localInverse.choose_spec.2.1 hg.exists_localInverse.choose_spec.2.2 φ
/-- If `h` is a local left inverse to `g` at `0`, then `(pullbackAlgEquiv g hg).symm =
pullbackAlgEquiv h hh`. -/
theorem pullbackAlgEquiv_symm_eq {g h : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) (hh : IsLocalBiholomorphismAtZero h)
    (hhg : (fun z ↦ h (g z)) =ᶠ[𝓝 0] _root_.id) :
    (pullbackAlgEquiv g hg).symm = pullbackAlgEquiv h hh := by
  refine AlgEquiv.ext fun φ ↦ (pullbackAlgEquiv g hg).injective ?_
  rw [AlgEquiv.apply_symm_apply, pullbackAlgEquiv_apply, pullbackAlgEquiv_apply,
    pullbackAlgHom_apply, pullbackAlgHom_apply, pullback_pullback]
  exact ((DFunLike.congr_fun (pullback_congr (hh.1.comp_of_eq hg.1 hg.2.1) analyticAt_id
    (by simp [hg.2.1, hh.2.1]) rfl hhg) φ).trans (pullback_id φ rfl)).symm
/-- Pullback along the identity biholomorphism is the identity automorphism. -/
@[simp] theorem pullbackAlgEquiv_id :
    pullbackAlgEquiv _root_.id IsLocalBiholomorphismAtZero.id = AlgEquiv.refl :=
  AlgEquiv.ext fun φ ↦ by rw [pullbackAlgEquiv_apply, pullbackAlgHom_apply, pullback_id]; rfl
/-- Pullback automorphisms compose contravariantly with local biholomorphisms. -/
theorem pullbackAlgEquiv_comp {g h : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) (hh : IsLocalBiholomorphismAtZero h) :
    (pullbackAlgEquiv g hg).trans (pullbackAlgEquiv h hh) =
      pullbackAlgEquiv (g ∘ h) (hg.comp hh) :=
  AlgEquiv.ext fun φ ↦ by
    rw [AlgEquiv.trans_apply, pullbackAlgEquiv_apply, pullbackAlgEquiv_apply,
      pullbackAlgEquiv_apply, pullbackAlgHom_apply, pullbackAlgHom_apply,
      pullbackAlgHom_apply, pullback_pullback]
private lemma pi_eq_sum_single (v : Fin 2 → ℂ) : v = ∑ j : Fin 2, v j • Pi.single j (1 : ℂ) := by
  ext k; fin_cases k <;> simp [Fin.sum_univ_two]
private lemma ofMvPolynomial_X_eq_ofAnalyticAt (j : Fin 2) :
    ofMvPolynomial (MvPolynomial.X j) =
      ofAnalyticAt (⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j))
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j).analyticAt 0) := by
  rw [ofMvPolynomial_X, coordGerm_def]; exact ofAnalyticAt_congr (.of_forall fun z ↦ by simp)
/-- **Chain rule for partial derivations on $\mathbb{C}\{x, y\}$**:
$\partial_i (g^* \varphi) = \sum_{j=0}^1 \partial_i(g^* X_j) \cdot g^*(\partial_j \varphi)$. -/
theorem analyticGermPDeriv_pullbackAlgHom {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) (i : Fin 2) (φ : 𝒪₂) :
    analyticGermPDeriv i (pullbackAlgHom g hg hg0 φ) =
      ∑ j : Fin 2,
        analyticGermPDeriv i (pullbackAlgHom g hg hg0 (ofMvPolynomial (MvPolynomial.X j))) *
          pullbackAlgHom g hg hg0 (analyticGermPDeriv j φ) := by
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ
  let pj (j : Fin 2) := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j
  have hterm (j : Fin 2) :
      analyticGermPDeriv i (pullbackAlgHom g hg hg0 (ofMvPolynomial (MvPolynomial.X j))) *
          pullbackAlgHom g hg hg0 (analyticGermPDeriv j (ofAnalyticAt f hf)) =
        ofAnalyticAt (fun z ↦ fderiv ℂ ((pj j) ∘ g) z (Pi.single i 1) *
            fderiv ℂ f (g z) (Pi.single j 1))
          ((analyticAt_fderiv_single i (((pj j).analyticAt 0).comp_of_eq hg hg0)).mul
            ((analyticAt_fderiv_single j hf).comp_of_eq hg hg0)) := by
    rw [ofMvPolynomial_X_eq_ofAnalyticAt, pullbackAlgHom_apply, pullback_ofAnalyticAt,
      analyticGermPDeriv_ofAnalyticAt, analyticGermPDeriv_ofAnalyticAt, pullbackAlgHom_apply,
      pullback_ofAnalyticAt, ← ofAnalyticAt_mul]; rfl
  rw [Fin.sum_univ_two, hterm 0, hterm 1, ← ofAnalyticAt_add, pullbackAlgHom_apply,
    pullback_ofAnalyticAt, analyticGermPDeriv_ofAnalyticAt]
  refine ofAnalyticAt_congr ?_
  filter_upwards [hg.eventually_analyticAt,
    (hg0 ▸ hg.continuousAt.tendsto).eventually hf.eventually_analyticAt] with z hgz hfz
  have hc (j : Fin 2) : fderiv ℂ ((pj j) ∘ g) z = (pj j).comp (fderiv ℂ g z) :=
    ((pj j).hasFDerivAt.comp z hgz.differentiableAt.hasFDerivAt).fderiv
  change fderiv ℂ (f ∘ g) z (Pi.single i 1) =
    fderiv ℂ ((pj 0) ∘ g) z (Pi.single i 1) * fderiv ℂ f (g z) (Pi.single 0 1) +
    fderiv ℂ ((pj 1) ∘ g) z (Pi.single i 1) * fderiv ℂ f (g z) (Pi.single 1 1)
  rw [fderiv_comp z hfz.differentiableAt hgz.differentiableAt, ContinuousLinearMap.comp_apply,
    hc 0, hc 1]
  conv_lhs => rw [pi_eq_sum_single (fderiv ℂ g z (Pi.single i 1))]
  simp [pj, Fin.sum_univ_two, smul_eq_mul]
private lemma jacobianIdeal_pullbackAlgHom_le {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) (φ : 𝒪₂) :
    RingTheory.jacobianIdeal analyticGermPDeriv (pullbackAlgHom g hg hg0 φ) ≤
      (RingTheory.jacobianIdeal analyticGermPDeriv φ).map (pullbackAlgHom g hg hg0).toRingHom := by
  rw [RingTheory.jacobianIdeal_le_iff]; intro i; rw [analyticGermPDeriv_pullbackAlgHom hg hg0 i φ]
  exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _
    (Ideal.mem_map_of_mem _ (RingTheory.derivation_mem_jacobianIdeal analyticGermPDeriv φ j))
/-- **Biholomorphic invariance of the Jacobian ideal**: $g^*(J(\varphi)) = J(g^* \varphi)$. -/
theorem map_jacobianIdeal_pullbackAlgEquiv {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) (φ : 𝒪₂) :
    (RingTheory.jacobianIdeal analyticGermPDeriv φ).map (pullbackAlgEquiv g hg).toRingHom =
      RingTheory.jacobianIdeal analyticGermPDeriv (pullbackAlgEquiv g hg φ) := by
  obtain ⟨h, hh, hhg, -⟩ := hg.exists_localInverse
  have htr {k} (hk : IsLocalBiholomorphismAtZero k) :
      (pullbackAlgEquiv k hk).toRingHom = (pullbackAlgHom k hk.1 hk.2.1).toRingHom :=
    RingHom.ext (pullbackAlgEquiv_apply k hk)
  refine le_antisymm ?_ (by rw [pullbackAlgEquiv_apply, htr hg]
                            exact jacobianIdeal_pullbackAlgHom_le hg.1 hg.2.1 φ)
  have hle := jacobianIdeal_pullbackAlgHom_le hh.1 hh.2.1 (pullbackAlgEquiv g hg φ)
  rw [← pullbackAlgEquiv_apply h hh, ← htr hh, ← pullbackAlgEquiv_symm_eq hg hh hhg,
    AlgEquiv.symm_apply_apply] at hle
  have hm := Ideal.map_mono (f := (pullbackAlgEquiv g hg).toRingHom) hle
  rwa [Ideal.map_map, show (pullbackAlgEquiv g hg).toRingHom.comp
    (pullbackAlgEquiv g hg).symm.toRingHom = RingHom.id 𝒪₂ from
    RingHom.ext (pullbackAlgEquiv g hg).apply_symm_apply, Ideal.map_id] at hm
/-- **Biholomorphic invariance of the Tjurina ideal**:
$g^*((\varphi) + J(\varphi)) = (g^* \varphi) + J(g^* \varphi)$. -/
theorem map_tjurinaIdeal_pullbackAlgEquiv {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) (φ : 𝒪₂) :
    (RingTheory.tjurinaIdeal analyticGermPDeriv φ).map (pullbackAlgEquiv g hg).toRingHom =
      RingTheory.tjurinaIdeal analyticGermPDeriv (pullbackAlgEquiv g hg φ) := by
  rw [RingTheory.tjurinaIdeal_def, RingTheory.tjurinaIdeal_def, Ideal.map_sup, Ideal.map_span,
    Set.image_singleton, map_jacobianIdeal_pullbackAlgEquiv]; rfl
/-- **Biholomorphic invariance of the analytic Milnor number**: $\mu(g^* \varphi) = \mu(\varphi)$.
-/
theorem analyticMilnorNumber_pullbackAlgEquiv {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) (φ : 𝒪₂) :
    analyticMilnorNumber (pullbackAlgEquiv g hg φ) = analyticMilnorNumber φ := by
  rw [analyticMilnorNumber_def, analyticMilnorNumber_def, milnorNumber_eq_length_quotient,
    milnorNumber_eq_length_quotient]
  exact (Ideal.quotientEquivAlg _ _ (pullbackAlgEquiv g hg)
    (map_jacobianIdeal_pullbackAlgEquiv hg φ).symm).toLinearEquiv.length_eq.symm
/-- **Biholomorphic invariance of the analytic Tjurina number**:
$\tau(g^* \varphi) = \tau(\varphi)$. -/
theorem analyticTjurinaNumber_pullbackAlgEquiv {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) (φ : 𝒪₂) :
    analyticTjurinaNumber (pullbackAlgEquiv g hg φ) = analyticTjurinaNumber φ := by
  rw [analyticTjurinaNumber_def, analyticTjurinaNumber_def, tjurinaNumber_eq_length_quotient,
    tjurinaNumber_eq_length_quotient]
  exact (Ideal.quotientEquivAlg _ _ (pullbackAlgEquiv g hg)
    (map_tjurinaIdeal_pullbackAlgEquiv hg φ).symm).toLinearEquiv.length_eq.symm
/-- **Biholomorphic invariance of local intersection multiplicity**:
$I_0(g^* \varphi, g^* \psi) = I_0(\varphi, \psi)$. -/
theorem analyticInterMult_pullbackAlgEquiv {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) (φ ψ : 𝒪₂) :
    analyticInterMult (pullbackAlgEquiv g hg φ) (pullbackAlgEquiv g hg ψ) =
      analyticInterMult φ ψ := by
  rw [analyticInterMult_def, analyticInterMult_def]
  have hmap : Ideal.span ({pullbackAlgEquiv g hg φ, pullbackAlgEquiv g hg ψ} : Set 𝒪₂) =
      (Ideal.span ({φ, ψ} : Set 𝒪₂)).map (pullbackAlgEquiv g hg).toRingHom := by
    rw [Ideal.map_span, Set.image_pair]; rfl
  exact (Ideal.quotientEquivAlg _ _ (pullbackAlgEquiv g hg) hmap).toLinearEquiv.length_eq.symm
private lemma le_order_taylor_iff_mem_maximalIdeal_pow (r : ℕ) (φ : 𝒪₂) :
    (r : ℕ∞) ≤ (taylorMvPowerSeries φ).order ↔ φ ∈ 𝔪₂ ^ r := by
  rw [le_order_iff_mem_maximalIdeal_pow, ← Ideal.Quotient.eq_zero_iff_mem,
    ← analyticGermModMaxPowEquivPowerSeries_mk r φ, map_eq_zero_iff _
      (analyticGermModMaxPowEquivPowerSeries r).injective, Ideal.Quotient.eq_zero_iff_mem]
private lemma pullbackAlgEquiv_mem_maximalIdeal_pow_iff {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) (r : ℕ) (φ : 𝒪₂) :
    pullbackAlgEquiv g hg φ ∈ 𝔪₂ ^ r ↔ φ ∈ 𝔪₂ ^ r := by
  let e := pullbackAlgEquiv g hg
  have hmem (x : 𝒪₂) : e x ∈ 𝔪₂ ↔ x ∈ 𝔪₂ := by
    rw [mem_maximalIdeal_iff, mem_maximalIdeal_iff, pullbackAlgEquiv_apply, pullbackAlgHom_apply,
      eval_pullback]
  have hpow : (𝔪₂ ^ r).map e.toRingHom = 𝔪₂ ^ r := by
    rw [Ideal.map_pow]; congr 1
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (hmem x).mpr hx) fun y hy ↦ ?_
    simpa using Ideal.mem_map_of_mem e.toRingHom ((hmem (e.symm y)).mp (by simpa using hy))
  refine ⟨fun h ↦ ?_, fun h ↦ hpow ▸ Ideal.mem_map_of_mem _ h⟩
  obtain ⟨y, hy, hy'⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp (hpow.symm ▸ h)
  exact e.injective hy' ▸ hy
/-- **Biholomorphic invariance of formal order bounds**: $g^*$ preserves order bounds. -/
theorem le_order_taylor_pullbackAlgEquiv {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) (r : ℕ) (φ : 𝒪₂) :
    (r : ℕ∞) ≤ (taylorMvPowerSeries (pullbackAlgEquiv g hg φ)).order ↔
      (r : ℕ∞) ≤ (taylorMvPowerSeries φ).order := by
  rw [le_order_taylor_iff_mem_maximalIdeal_pow, le_order_taylor_iff_mem_maximalIdeal_pow,
    pullbackAlgEquiv_mem_maximalIdeal_pow_iff]
private lemma order_eq_nat_iff_le_and_not {r : ℕ} {f : MvPowerSeries (Fin 2) ℂ} :
    f.order = (r : ℕ∞) ↔ (r : ℕ∞) ≤ f.order ∧ ¬ ((r + 1 : ℕ) : ℕ∞) ≤ f.order := by
  refine ⟨fun h ↦ ⟨h.symm.le, fun h1 ↦ by
    rw [h] at h1; exact absurd (Nat.cast_le.mp h1) (by omega)⟩, fun ⟨hle,
      hnot⟩ ↦ le_antisymm ?_ hle⟩
  by_contra! hgt
  rcases eq_or_ne f.order ⊤ with htop | hne
  · exact hnot (htop ▸ le_top)
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hk] at hgt hnot
    exact hnot (Nat.cast_le.mpr (Nat.cast_lt.mp hgt))
/-- **Biholomorphic invariance of exact formal order**: $g^*$ preserves `order = r`. -/
theorem order_taylor_pullbackAlgEquiv {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) (r : ℕ) (φ : 𝒪₂) :
    (taylorMvPowerSeries (pullbackAlgEquiv g hg φ)).order = (r : ℕ∞) ↔
      (taylorMvPowerSeries φ).order = (r : ℕ∞) := by
  rw [order_eq_nat_iff_le_and_not, order_eq_nat_iff_le_and_not,
    le_order_taylor_pullbackAlgEquiv, le_order_taylor_pullbackAlgEquiv]
/-- **Biholomorphic invariance of smooth branches**: $g^*$ preserves `IsSmoothBranch`. -/
theorem isSmoothBranch_taylor_pullbackAlgEquiv {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) (φ : 𝒪₂) :
    IsSmoothBranch (taylorMvPowerSeries (pullbackAlgEquiv g hg φ)) ↔
      IsSmoothBranch (taylorMvPowerSeries φ) := by
  simpa [isSmoothBranch_iff] using order_taylor_pullbackAlgEquiv hg 1 φ
private def linMatrix (L : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j i ↦ L (Pi.single i 1) j
private lemma linMatrix_id : linMatrix (ContinuousLinearMap.id ℂ (Fin 2 → ℂ)) = 1 := by
  ext j i; simp [linMatrix, Matrix.one_apply, Pi.single_apply]
private lemma linMatrix_mul (L₂ L₁ : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) :
    linMatrix L₂ * linMatrix L₁ = linMatrix (L₂.comp L₁) := by
  ext j i
  rw [Matrix.mul_apply]
  change ∑ k : Fin 2, L₂ (Pi.single k 1) j * L₁ (Pi.single i 1) k = L₂ (L₁ (Pi.single i 1)) j
  conv_rhs => rw [pi_eq_sum_single (L₁ (Pi.single i 1))]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
private noncomputable def linPolyEquiv (L : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ)) :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ where
  toFun := MvPolynomial.linearSubst (linMatrix L)
  invFun := MvPolynomial.linearSubst (linMatrix L.symm)
  left_inv p := by
    rw [← MvPolynomial.linearSubst_mul_apply, linMatrix_mul,
      show (L : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)).comp (L.symm : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) =
        ContinuousLinearMap.id ℂ _ from by ext v; simp,
      linMatrix_id, MvPolynomial.linearSubst_one, AlgHom.id_apply]
  right_inv p := by
    rw [← MvPolynomial.linearSubst_mul_apply, linMatrix_mul,
      show (L.symm : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)).comp (L : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) =
        ContinuousLinearMap.id ℂ _ from by ext v; simp,
      linMatrix_id, MvPolynomial.linearSubst_one, AlgHom.id_apply]
  map_mul' := map_mul _
  map_add' := map_add _
  commutes' := AlgHom.commutes _
private lemma deg_of_mem_support {r : ℕ} {P : MvPolynomial (Fin 2) ℂ}
    (hP : P.IsHomogeneous r) {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : m 0 + m 1 = r := by
  have h := hP (MvPolynomial.mem_support_iff.mp hm)
  rwa [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two,
    Pi.one_apply, Pi.one_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
private lemma pow_sub_pow_mem_ideal_pow {A : Type*} [CommRing A] {I : Ideal A}
    {a b : A} (ha : a ∈ I) (hb : b ∈ I) (hab : a - b ∈ I ^ 2) (k : ℕ) :
    a ^ k - b ^ k ∈ I ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a ^ (k + 1) - b ^ (k + 1) = (a ^ k - b ^ k) * a + b ^ k * (a - b) by ring]
    exact add_mem (pow_succ I (k + 1) ▸ Ideal.mul_mem_mul ih ha)
      (by rw [show (k + 1) + 1 = k + 2 by omega, pow_add]
          exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hb k) hab)
private lemma pullback_ofMvPolynomial_sub_linPolyHom_mem {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) {L : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ)}
    (hL : fderiv ℂ g 0 = L) {r : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : P.IsHomogeneous r) :
    pullbackAlgEquiv g hg (ofMvPolynomial P) -
      ofMvPolynomial (MvPolynomial.linearSubst (linMatrix L) P) ∈ 𝔪₂ ^ (r + 1) := by
  let pj (j : Fin 2) := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j
  have hX (j : Fin 2) : pullbackAlgEquiv g hg (ofMvPolynomial (MvPolynomial.X j)) -
      ofMvPolynomial (MvPolynomial.linearSubst (linMatrix L) (MvPolynomial.X j)) ∈ 𝔪₂ ^ 2 := by
    rw [mem_maximalIdeal_sq_iff]
    refine ⟨by rw [map_sub, pullbackAlgEquiv_apply, pullbackAlgHom_apply, eval_pullback,
                 eval_ofMvPolynomial, eval_ofMvPolynomial, MvPolynomial.eval_X,
                 MvPolynomial.linearSubst_X]
               simp [Fin.sum_univ_two], ?_⟩
    rw [map_sub, sub_eq_zero, pullbackAlgEquiv_apply, pullbackAlgHom_apply,
      ofMvPolynomial_X_eq_ofAnalyticAt, pullback_ofAnalyticAt g hg.1 hg.2.1,
      germFDeriv_ofAnalyticAt,
      ((pj j).hasFDerivAt.comp (0 : Fin 2 → ℂ) hg.1.differentiableAt.hasFDerivAt).fderiv, hL,
      MvPolynomial.linearSubst_X, map_sum, map_sum]
    ext v; simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, pj,
      ContinuousLinearMap.proj_apply]
    conv_lhs => rw [pi_eq_sum_single v]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, ofMvPolynomial_C, germFDeriv_mul, eval_algebraMap, eval_ofMvPolynomial,
      MvPolynomial.eval_X, Pi.zero_apply, zero_smul, add_zero, ofMvPolynomial_X,
      germFDeriv_coordGerm]; simp [linMatrix, mul_comm]
  have ha (j : Fin 2) : pullbackAlgEquiv g hg (ofMvPolynomial (MvPolynomial.X j)) ∈ 𝔪₂ := by
    rw [mem_maximalIdeal_iff, pullbackAlgEquiv_apply, pullbackAlgHom_apply, eval_pullback,
      eval_ofMvPolynomial, MvPolynomial.eval_X]; rfl
  have hb (j : Fin 2) :
      ofMvPolynomial (MvPolynomial.linearSubst (linMatrix L) (MvPolynomial.X j)) ∈ 𝔪₂ := by
    rw [mem_maximalIdeal_iff, eval_ofMvPolynomial, MvPolynomial.linearSubst_X]
    simp [Fin.sum_univ_two]
  rw [P.as_sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun m hm ↦ ?_
  have hdeg := deg_of_mem_support hP hm
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  simp only [map_mul, map_pow, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
    AlgEquiv.commutes]
  set a0 := pullbackAlgEquiv g hg (ofMvPolynomial (MvPolynomial.X 0))
  set a1 := pullbackAlgEquiv g hg (ofMvPolynomial (MvPolynomial.X 1))
  set b0 := ofMvPolynomial (MvPolynomial.linearSubst (linMatrix L) (MvPolynomial.X 0))
  set b1 := ofMvPolynomial (MvPolynomial.linearSubst (linMatrix L) (MvPolynomial.X 1))
  rw [show algebraMap ℂ 𝒪₂ (P.coeff m) * (a0 ^ m 0 * a1 ^ m 1) -
      algebraMap ℂ 𝒪₂ (P.coeff m) * (b0 ^ m 0 * b1 ^ m 1) = algebraMap ℂ 𝒪₂ (P.coeff m) *
      ((a0 ^ m 0 - b0 ^ m 0) * a1 ^ m 1 + b0 ^ m 0 * (a1 ^ m 1 - b1 ^ m 1)) by ring]
  exact Ideal.mul_mem_left _ _ (add_mem
    (by rw [show r + 1 = (m 0 + 1) + m 1 by omega, pow_add]
        exact Ideal.mul_mem_mul (pow_sub_pow_mem_ideal_pow (ha 0) (hb 0) (hX 0) (m 0))
          (Ideal.pow_mem_pow (ha 1) (m 1)))
    (by rw [show r + 1 = m 0 + (m 1 + 1) by omega, pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hb 0) (m 0))
          (pow_sub_pow_mem_ideal_pow (ha 1) (hb 1) (hX 1) (m 1))))
private lemma homogeneousComponentPolynomial_taylor_pullbackAlgEquiv
    {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) {L : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ)}
    (hL : fderiv ℂ g 0 = L) {r : ℕ} {φ : 𝒪₂}
    (hge : (r : ℕ∞) ≤ (taylorMvPowerSeries φ).order) :
    MvPowerSeries.homogeneousComponentPolynomial r
        (taylorMvPowerSeries (pullbackAlgEquiv g hg φ)) =
      linPolyEquiv L (MvPowerSeries.homogeneousComponentPolynomial r (taylorMvPowerSeries φ)) := by
  set P := MvPowerSeries.homogeneousComponentPolynomial r (taylorMvPowerSeries φ)
  have hP : P.IsHomogeneous r :=
    MvPowerSeries.isHomogeneous_homogeneousComponentPolynomial r (taylorMvPowerSeries φ)
  have hdiff_φ : φ - ofMvPolynomial P ∈ 𝔪₂ ^ (r + 1) := by
    rw [← le_order_taylor_iff_mem_maximalIdeal_pow]
    have hr_le : (r : ℕ∞) ≤ (taylorMvPowerSeries (φ - ofMvPolynomial P)).order := by
      rw [map_sub, taylorMvPowerSeries_ofMvPolynomial]
      exact MvPowerSeries.le_order_sub hge (le_order_coe_of_isHomogeneous hP)
    refine MvPowerSeries.succ_le_order_of_homogeneousComponent_eq_zero hr_le ?_
    rw [← MvPowerSeries.coe_homogeneousComponentPolynomial, map_sub,
      homogeneousComponentPolynomial_sub, taylorMvPowerSeries_ofMvPolynomial,
      homogeneousComponentPolynomial_coe_of_isHomogeneous hP, sub_self, MvPolynomial.coe_zero]
  have hdiff_g :
      pullbackAlgEquiv g hg φ -
          ofMvPolynomial (MvPolynomial.linearSubst (linMatrix L) P) ∈ 𝔪₂ ^ (r + 1) := by
    have hsum := add_mem (map_sub (pullbackAlgEquiv g hg) φ _ ▸
        (pullbackAlgEquiv_mem_maximalIdeal_pow_iff hg (r + 1) _).mpr hdiff_φ)
      (pullback_ofMvPolynomial_sub_linPolyHom_mem hg hL hP)
    rwa [sub_add_sub_cancel] at hsum
  have h0 := (le_order_taylor_iff_mem_maximalIdeal_pow (r + 1) _).mpr hdiff_g
  have hzero := homogeneousComponentPolynomial_eq_zero_of_lt_order
    (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self r)) h0)
  rw [map_sub, homogeneousComponentPolynomial_sub, taylorMvPowerSeries_ofMvPolynomial,
    homogeneousComponentPolynomial_coe_of_isHomogeneous (hP.linearSubst _), sub_eq_zero] at hzero
  exact hzero
private lemma squarefree_algEquiv_fwd {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A]
    [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) {x : A} (hx : Squarefree x) : Squarefree (e x) :=
  fun a ⟨b, hb⟩ ↦ by
    simpa using (hx (e.symm a) ⟨e.symm b, e.injective (by simp [hb])⟩).map e.toRingHom
private lemma squarefree_algEquiv_iff {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A]
    [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) (x : A) : Squarefree (e x) ↔ Squarefree x :=
  ⟨fun h ↦ by simpa using squarefree_algEquiv_fwd e.symm h, squarefree_algEquiv_fwd e⟩
/-- **Biholomorphic invariance of ordinary singularities**: $g^*$ preserves
`IsOrdinarySingularity r`. -/
theorem isOrdinarySingularity_taylor_pullbackAlgEquiv {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) (r : ℕ) (φ : 𝒪₂) :
    IsOrdinarySingularity r (taylorMvPowerSeries (pullbackAlgEquiv g hg φ)) ↔
      IsOrdinarySingularity r (taylorMvPowerSeries φ) := by
  obtain ⟨L, hL⟩ := hg.2.2
  rw [isOrdinarySingularity_iff, isOrdinarySingularity_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hord, hsq⟩ ↦ ?_, fun ⟨hord, hsq⟩ ↦ ?_⟩
  · have hord' := (order_taylor_pullbackAlgEquiv hg r φ).mp hord
    exact ⟨hord',
      by rwa [homogeneousComponentPolynomial_taylor_pullbackAlgEquiv hg hL hord'.symm.le,
      squarefree_algEquiv_iff] at hsq⟩
  · exact ⟨(order_taylor_pullbackAlgEquiv hg r φ).mpr hord, by
      rw [homogeneousComponentPolynomial_taylor_pullbackAlgEquiv hg hL hord.symm.le,
        squarefree_algEquiv_iff]
      exact hsq⟩
end LocalBiholomorphism

/-! ### 2. Quasi-homogeneous germs and K. Saito's forward theorem -/

section QuasiHomogeneous
/-- A convergent germ $\varphi \in \mathbb{C}\{x, y\}$ is **quasi-homogeneous** if some local
biholomorphism $g$ at $0$ pulls $\varphi$ back to a weighted-homogeneous polynomial $P$ of positive
weights $w_0, w_1 > 0$ and positive weighted degree $d > 0$. -/
def IsQuasiHomogeneous (φ : 𝒪₂) : Prop :=
  ∃ (g : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (hg : IsLocalBiholomorphismAtZero g)
    (w : Fin 2 → ℕ) (d : ℕ) (P : MvPolynomial (Fin 2) ℂ),
    (∀ i, 0 < w i) ∧ 0 < d ∧ P.IsWeightedHomogeneous w d ∧
      pullbackAlgEquiv g hg φ = ofMvPolynomial P
/-- Definitional unfolding of `IsQuasiHomogeneous`. -/
theorem isQuasiHomogeneous_def (φ : 𝒪₂) :
    IsQuasiHomogeneous φ ↔
      ∃ (g : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (hg : IsLocalBiholomorphismAtZero g)
        (w : Fin 2 → ℕ) (d : ℕ) (P : MvPolynomial (Fin 2) ℂ),
        (∀ i, 0 < w i) ∧ 0 < d ∧ P.IsWeightedHomogeneous w d ∧
          pullbackAlgEquiv g hg φ = ofMvPolynomial P := by rfl
/-- Quasi-homogeneity is invariant under pullback along any local biholomorphism. -/
theorem IsQuasiHomogeneous.comp_biholomorphism {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) {φ : 𝒪₂} (hφ : IsQuasiHomogeneous φ) :
    IsQuasiHomogeneous (pullbackAlgEquiv g hg φ) := by
  obtain ⟨g₁, hg₁, w, d, P, hw, hd, hP, hEq⟩ := hφ; obtain ⟨h, hh, hhg, -⟩ := hg.exists_localInverse
  refine ⟨h ∘ g₁, hh.comp hg₁, w, d, P, hw, hd, hP, ?_⟩
  rw [← pullbackAlgEquiv_comp hh hg₁, AlgEquiv.trans_apply, ← pullbackAlgEquiv_symm_eq hg hh hhg,
    AlgEquiv.symm_apply_apply, hEq]
/-- Pulling back by a local biholomorphism preserves quasi-homogeneity in both directions. -/
theorem isQuasiHomogeneous_pullbackAlgEquiv_iff {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) (φ : 𝒪₂) :
    IsQuasiHomogeneous (pullbackAlgEquiv g hg φ) ↔ IsQuasiHomogeneous φ := by
  refine ⟨fun hq ↦ ?_, fun hq ↦ hq.comp_biholomorphism hg⟩
  obtain ⟨h, hh, hhg, -⟩ := hg.exists_localInverse
  have hcomp := hq.comp_biholomorphism hh
  rwa [← pullbackAlgEquiv_symm_eq hg hh hhg, AlgEquiv.symm_apply_apply] at hcomp
private lemma eval_weighted_mul {w : Fin 2 → ℕ} {d : ℕ} {P : MvPolynomial (Fin 2) ℂ}
    (hP : P.IsWeightedHomogeneous w d) (s : ℂ) (z : Fin 2 → ℂ) :
    MvPolynomial.eval (fun i ↦ s ^ w i * z i) P = s ^ d * MvPolynomial.eval z P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hwt : m 0 * w 0 + m 1 * w 1 = d := by
    have h := hP (MvPolynomial.mem_support_iff.mp hm)
    rwa [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two,
      smul_eq_mul, smul_eq_mul] at h
  rw [Fin.prod_univ_two, Fin.prod_univ_two, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← hwt, pow_add,
    mul_comm (m 0), mul_comm (m 1)]; ring
private lemma exists_analytic_root {d : ℕ} (hd : 0 < d) {u : 𝒪₂} (hu : IsUnit u) :
    ∃ (r : (Fin 2 → ℂ) → ℂ) (hr : AnalyticAt ℂ r 0),
      r 0 ≠ 0 ∧ ofAnalyticAt (fun z ↦ r z ^ d) (hr.pow d) = u := by
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt u
  have hf0 : f 0 ≠ 0 := by rwa [analyticGerms.isUnit_iff, eval_ofAnalyticAt] at hu
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (f 0) hd
  have hc0 : c ≠ 0 := fun h0 ↦ hf0 (by rw [← hc, h0, zero_pow hd.ne'])
  let q : (Fin 2 → ℂ) → ℂ := fun z ↦ f z * (f 0)⁻¹
  have hq : AnalyticAt ℂ q 0 := hf.mul analyticAt_const
  have hq0 : q 0 = 1 := mul_inv_cancel₀ hf0
  let r : (Fin 2 → ℂ) → ℂ := fun z ↦ c * Complex.exp ((d : ℂ)⁻¹ * Complex.log (q z))
  have hr : AnalyticAt ℂ r 0 := analyticAt_const.mul
    (analyticAt_const.mul (hq.clog (hq0.symm ▸ Complex.one_mem_slitPlane))).cexp
  refine ⟨r, hr, by simp [r, hq0, hc0], ofAnalyticAt_congr ?_⟩
  filter_upwards [hq.continuousAt.eventually_ne (hq0.symm ▸ one_ne_zero)] with z hqz
  change (c * Complex.exp ((d : ℂ)⁻¹ * Complex.log (q z))) ^ d = f z
  rw [mul_pow, hc, ← Complex.exp_nat_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), one_mul, Complex.exp_log hqz]
  dsimp [q]; rw [mul_comm (f z), mul_inv_cancel_left₀ hf0]
/-- **Unit invariance of quasi-homogeneity**: multiplying a quasi-homogeneous germ by any unit
$u \in \mathbb{C}\{x, y\}^\times$ yields a quasi-homogeneous germ. -/
theorem IsQuasiHomogeneous.unit_mul {u φ : 𝒪₂} (hu : IsUnit u) (hφ : IsQuasiHomogeneous φ) :
    IsQuasiHomogeneous (u * φ) := by
  obtain ⟨g, hg, w, d, P, hw, hd, hP, hgφ⟩ := hφ
  rw [← isQuasiHomogeneous_pullbackAlgEquiv_iff hg, map_mul, hgφ]
  set u' := pullbackAlgEquiv g hg u
  have hu' : IsUnit u' := hu.map (pullbackAlgEquiv g hg).toRingHom
  obtain ⟨r, hr, hr0, hr_pow⟩ := exists_analytic_root hd hu'
  let ψ : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun z i ↦ r z ^ w i * z i
  let pj (i : Fin 2) := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i
  let L : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi fun i ↦ (r 0 ^ w i) • pj i)
    (ContinuousLinearMap.pi fun i ↦ (r 0 ^ w i)⁻¹ • pj i)
    (fun v ↦ funext fun i ↦ by simp [pj, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr0)])
    (fun v ↦ funext fun i ↦ by simp [pj, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr0)])
  have hψ : IsLocalBiholomorphismAtZero ψ :=
    ⟨AnalyticAt.pi fun i ↦ (hr.pow (w i)).mul ((pj i).analyticAt 0), funext fun i ↦ by simp [ψ], L,
      (hasFDerivAt_pi.mpr fun i ↦ by
        have h1 : HasFDerivAt (fun z : Fin 2 → ℂ ↦ r z ^ w i)
            (fderiv ℂ (fun z : Fin 2 → ℂ ↦ r z ^ w i) 0) 0 :=
          (hr.pow (w i)).differentiableAt.hasFDerivAt
        have h2 : HasFDerivAt (fun z : Fin 2 → ℂ ↦ z i) (pj i) 0 := (pj i).hasFDerivAt
        have hmul := h1.mul h2; rw [Pi.zero_apply, zero_smul, add_zero] at hmul; exact hmul).fderiv⟩
  have hpull : pullbackAlgEquiv ψ hψ (ofMvPolynomial P) = u' * ofMvPolynomial P := by
    rw [← hr_pow, ofMvPolynomial_eq_ofAnalyticAt, pullbackAlgEquiv_apply, pullbackAlgHom_apply,
      pullback_ofAnalyticAt, ← ofAnalyticAt_mul]
    exact ofAnalyticAt_congr (.of_forall fun z ↦ eval_weighted_mul hP (r z) z)
  obtain ⟨ψ_inv, hψ_inv, hψ_left, -⟩ := hψ.exists_localInverse
  refine ⟨ψ_inv, hψ_inv, w, d, P, hw, hd, hP, ?_⟩
  rw [← hpull, ← pullbackAlgEquiv_symm_eq hψ hψ_inv hψ_left, AlgEquiv.symm_apply_apply]
/-- Multiplying by a unit preserves quasi-homogeneity in both directions. -/
theorem isQuasiHomogeneous_unit_mul_iff {u φ : 𝒪₂} (hu : IsUnit u) :
    IsQuasiHomogeneous (u * φ) ↔ IsQuasiHomogeneous φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.unit_mul hu⟩
  obtain ⟨u₀, rfl⟩ := hu; simpa [← mul_assoc] using h.unit_mul (Units.isUnit u₀⁻¹)
/-- Every homogeneous polynomial $P \in \mathbb{C}[x, y]$ of degree $d \ge 1$ defines a
quasi-homogeneous germ in $\mathbb{C}\{x, y\}$. -/
theorem isQuasiHomogeneous_ofMvPolynomial_isHomogeneous {d : ℕ} (hd : 0 < d)
    {P : MvPolynomial (Fin 2) ℂ} (hP : P.IsHomogeneous d) :
    IsQuasiHomogeneous (ofMvPolynomial P) :=
  ⟨_root_.id, .id, fun _ ↦ 1, d, P, fun _ ↦ Nat.zero_lt_one, hd, hP, by simp⟩
/-- **K. Saito's forward theorem**: every quasi-homogeneous plane curve germ satisfies
$\tau(\varphi) = \mu(\varphi)$ in $\mathbb{N} \cup \{\infty\}$. -/
theorem IsQuasiHomogeneous.analyticTjurinaNumber_eq_analyticMilnorNumber {φ : 𝒪₂}
    (hφ : IsQuasiHomogeneous φ) : analyticTjurinaNumber φ = analyticMilnorNumber φ := by
  obtain ⟨g, hg, w, d, P, -, hd, hP, hgφ⟩ := hφ
  rw [← analyticTjurinaNumber_pullbackAlgEquiv hg φ, ← analyticMilnorNumber_pullbackAlgEquiv hg φ,
    hgφ, analyticTjurinaNumber_def, analyticMilnorNumber_def]
  have heuler : ∑ i ∈ (Finset.univ : Finset (Fin 2)),
      ofMvPolynomial ((w i : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X i) *
        analyticGermPDeriv i (ofMvPolynomial P) =
      algebraMap ℂ 𝒪₂ (d : ℂ) * ofMvPolynomial P := by
    have hmap := congrArg ofMvPolynomial
      (show ∑ i : Fin 2, ((w i : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X i) *
          MvPolynomial.pderiv i P = MvPolynomial.C (d : ℂ) * P by
        simpa [nsmul_eq_mul, mul_assoc, MvPolynomial.C_eq_natCast] using hP.sum_weight_X_mul_pderiv)
    simpa [map_sum, map_mul, ofMvPolynomial_C, analyticGermPDeriv_ofMvPolynomial] using hmap
  exact RingTheory.tjurinaNumber_eq_milnorNumber_of_euler
    ((isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne')).map (algebraMap ℂ 𝒪₂)) heuler
/-- Every analytic ordinary $r$-fold singularity has Milnor number $\mu(\varphi) = (r - 1)^2$. -/
theorem analyticMilnorNumber_eq_of_isOrdinarySingularity {r : ℕ} {φ : 𝒪₂}
    (hφ : IsOrdinarySingularity r (taylorMvPowerSeries φ)) :
    analyticMilnorNumber φ = (((r - 1) ^ 2 : ℕ) : ℕ∞) := by
  rw [analyticMilnorNumber_eq_mvPowerSeries]; exact hφ.milnorNumber_eq
/-- Every analytic ordinary $r$-fold singularity with $r \le 4$ satisfies
$\tau(\varphi) = (r - 1)^2$. -/
theorem analyticTjurinaNumber_eq_of_isOrdinarySingularity_of_le_four {r : ℕ} {φ : 𝒪₂}
    (hφ : IsOrdinarySingularity r (taylorMvPowerSeries φ)) (hr : r ≤ 4) :
    analyticTjurinaNumber φ = (((r - 1) ^ 2 : ℕ) : ℕ∞) := by
  rw [analyticTjurinaNumber_eq_mvPowerSeries]; exact hφ.tjurinaNumber_eq_of_le_four hr
/-- Every quasi-homogeneous analytic ordinary $r$-fold singularity satisfies
$\tau(\varphi) = (r - 1)^2$. -/
theorem analyticTjurinaNumber_eq_of_isOrdinarySingularity_of_isQuasiHomogeneous {r : ℕ} {φ : 𝒪₂}
    (hφ : IsOrdinarySingularity r (taylorMvPowerSeries φ))
    (hqh : IsQuasiHomogeneous φ) : analyticTjurinaNumber φ = (((r - 1) ^ 2 : ℕ) : ℕ∞) := by
  rw [hqh.analyticTjurinaNumber_eq_analyticMilnorNumber,
    analyticMilnorNumber_eq_of_isOrdinarySingularity hφ]
end QuasiHomogeneous

/-! ### 3. Analytic $A_k$ singularities and complex witnesses -/

section AnalyticASingularity
/-- A germ $\varphi \in \mathbb{C}\{x, y\}$ is an **analytic $A_k$ singularity** if $g^* \varphi =
u \cdot (y^2 - x^{k + 1})$ for some local biholomorphism $g$ at $0$ and unit $u$. -/
def IsAnalyticASingularity (k : ℕ) (φ : 𝒪₂) : Prop :=
  ∃ (g : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (hg : IsLocalBiholomorphismAtZero g) (u : 𝒪₂),
    IsUnit u ∧ pullbackAlgEquiv g hg φ = u * ofMvPolynomial (MvPolynomial.aSingularity k)
/-- Definitional unfolding of `IsAnalyticASingularity`. -/
theorem isAnalyticASingularity_def (k : ℕ) (φ : 𝒪₂) :
    IsAnalyticASingularity k φ ↔
      ∃ (g : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (hg : IsLocalBiholomorphismAtZero g) (u : 𝒪₂),
        IsUnit u ∧ pullbackAlgEquiv g hg φ = u * ofMvPolynomial (MvPolynomial.aSingularity k) := by
  rfl
/-- Analytic $A_k$ type is preserved under pullback along any local biholomorphism. -/
theorem IsAnalyticASingularity.comp_biholomorphism {k : ℕ} {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) {φ : 𝒪₂} (hφ : IsAnalyticASingularity k φ) :
    IsAnalyticASingularity k (pullbackAlgEquiv g hg φ) := by
  obtain ⟨g₁, hg₁, u, hu, hEq⟩ := hφ; obtain ⟨h, hh, hhg, -⟩ := hg.exists_localInverse
  refine ⟨h ∘ g₁, hh.comp hg₁, u, hu, ?_⟩
  rw [← pullbackAlgEquiv_comp hh hg₁, AlgEquiv.trans_apply, ← pullbackAlgEquiv_symm_eq hg hh hhg,
    AlgEquiv.symm_apply_apply, hEq]
/-- Pulling back by a local biholomorphism preserves `IsAnalyticASingularity k`. -/
theorem isAnalyticASingularity_pullbackAlgEquiv_iff {k : ℕ} {g : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hg : IsLocalBiholomorphismAtZero g) (φ : 𝒪₂) :
    IsAnalyticASingularity k (pullbackAlgEquiv g hg φ) ↔ IsAnalyticASingularity k φ := by
  refine ⟨fun hA ↦ ?_, fun hA ↦ hA.comp_biholomorphism hg⟩
  obtain ⟨h, hh, hhg, -⟩ := hg.exists_localInverse
  have hcomp := hA.comp_biholomorphism hh
  rwa [← pullbackAlgEquiv_symm_eq hg hh hhg, AlgEquiv.symm_apply_apply] at hcomp
/-- Multiplying an analytic $A_k$ singularity by a unit preserves $A_k$ type. -/
theorem IsAnalyticASingularity.unit_mul {k : ℕ} {u φ : 𝒪₂} (hu : IsUnit u)
    (hφ : IsAnalyticASingularity k φ) : IsAnalyticASingularity k (u * φ) := by
  obtain ⟨g, hg, v, hv, hEq⟩ := hφ
  exact ⟨g, hg, pullbackAlgEquiv g hg u * v, (hu.map (pullbackAlgEquiv g hg).toRingHom).mul hv,
    by rw [map_mul, hEq, mul_assoc]⟩
/-- Multiplying by a unit preserves `IsAnalyticASingularity k` in both directions. -/
theorem isAnalyticASingularity_unit_mul_iff {k : ℕ} {u φ : 𝒪₂} (hu : IsUnit u) :
    IsAnalyticASingularity k (u * φ) ↔ IsAnalyticASingularity k φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.unit_mul hu⟩
  obtain ⟨u₀, rfl⟩ := hu; simpa [← mul_assoc] using h.unit_mul (Units.isUnit u₀⁻¹)
/-- Every analytic $A_k$ singularity is quasi-homogeneous. -/
theorem IsAnalyticASingularity.isQuasiHomogeneous {k : ℕ} {φ : 𝒪₂}
    (hφ : IsAnalyticASingularity k φ) : IsQuasiHomogeneous φ := by
  obtain ⟨g, hg, u, hu, hEq⟩ := hφ
  have hstd : IsQuasiHomogeneous (ofMvPolynomial (MvPolynomial.aSingularity k)) :=
    ⟨_root_.id, .id, ![2, k + 1], 2 * (k + 1), MvPolynomial.aSingularity k,
      fun i ↦ by fin_cases i <;> simp, by omega,
      MvPolynomial.isWeightedHomogeneous_aSingularity k, by simp⟩
  exact (isQuasiHomogeneous_pullbackAlgEquiv_iff hg φ).mp (hEq ▸ hstd.unit_mul hu)
/-- Every analytic $A_k$ singularity has analytic Tjurina number $\tau(\varphi) = k$. -/
theorem IsAnalyticASingularity.analyticTjurinaNumber_eq {k : ℕ} {φ : 𝒪₂}
    (hφ : IsAnalyticASingularity k φ) : analyticTjurinaNumber φ = k := by
  obtain ⟨g, hg, u, hu, hEq⟩ := hφ
  rw [← analyticTjurinaNumber_pullbackAlgEquiv hg φ, hEq, analyticTjurinaNumber_unit_mul hu,
    analyticTjurinaNumber_eq_mvPowerSeries, taylorMvPowerSeries_ofMvPolynomial,
    MvPowerSeries.coe_aSingularity]
  exact MvPowerSeries.tjurinaNumber_aSingularity k (by norm_num)
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
/-- Every analytic $A_k$ singularity has analytic Milnor number $\mu(\varphi) = k$. -/
theorem IsAnalyticASingularity.analyticMilnorNumber_eq {k : ℕ} {φ : 𝒪₂}
    (hφ : IsAnalyticASingularity k φ) : analyticMilnorNumber φ = k := by
  rw [← hφ.isQuasiHomogeneous.analyticTjurinaNumber_eq_analyticMilnorNumber,
    hφ.analyticTjurinaNumber_eq]
/-- **Branch count and intersection multiplicity of an analytic $A_{2m - 1}$ product**: a finite
product of smooth analytic branches with an analytic $A_{2m - 1}$ singularity ($m \ge 1$) has
exactly $2$ branches with local intersection multiplicity $m$. -/
theorem IsAnalyticASingularity.card_and_interMult_of_prod {ι : Type*} {s : Finset ι} {m : ℕ}
    (hm : 1 ≤ m) {ψ : ι → 𝒪₂}
    (hψ : ∀ i ∈ s, IsSmoothBranch (taylorMvPowerSeries (ψ i)))
    (hA : IsAnalyticASingularity (2 * m - 1) (∏ i ∈ s, ψ i)) :
    s.card = 2 ∧ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ analyticInterMult (ψ a) (ψ b) = m := by
  classical
  obtain ⟨g, hg, u, ⟨u₀, rfl⟩, hEq⟩ := hA
  have hprod_ps : taylorMvPowerSeries (↑u₀⁻¹ : 𝒪₂) *
      ∏ i ∈ s, taylorMvPowerSeries (pullbackAlgEquiv g hg (ψ i)) =
      MvPowerSeries.aSingularity (2 * m - 1) := by
    rw [← map_prod, ← map_mul, ← map_prod, hEq, ← mul_assoc, Units.inv_mul, one_mul,
      taylorMvPowerSeries_ofMvPolynomial, MvPowerSeries.coe_aSingularity]
  obtain ⟨hcard, hinter⟩ := card_and_interMult_of_prod_eq_aSingularity hm
    (by norm_num : (2 : ℂ) ≠ 0) ((Units.isUnit u₀⁻¹).map taylorMvPowerSeries.toRingHom)
    (fun i hi ↦ (isSmoothBranch_taylor_pullbackAlgEquiv hg (ψ i)).mpr (hψ i hi)) hprod_ps
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp hcard
  refine ⟨hcard, a, hs ▸ Finset.mem_insert_self a {b}, b,
    hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hab, ?_⟩
  rw [← analyticInterMult_pullbackAlgEquiv hg (ψ a) (ψ b), analyticInterMult_eq_mvPowerSeries]
  exact hinter a (hs ▸ Finset.mem_insert_self a {b}) b
    (hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) hab
/-- The polynomial germ $y^2 - x^{k + 1}$ is an analytic $A_k$ singularity for every $k$. -/
theorem isAnalyticASingularity_aSingularity (k : ℕ) :
    IsAnalyticASingularity k (ofMvPolynomial (MvPolynomial.aSingularity k)) :=
  ⟨_root_.id, .id, 1, isUnit_one, by simp⟩
/-- Concrete complex witnesses for odd analytic singularities $A_3$, $A_5$, and $A_7$. -/
theorem analyticASingularity_odd_witness :
    (let φ₃ : 𝒪₂ := ofMvPolynomial (MvPolynomial.aSingularity 3);
      IsAnalyticASingularity 3 φ₃ ∧ IsQuasiHomogeneous φ₃ ∧
      analyticMilnorNumber φ₃ = 3 ∧ analyticTjurinaNumber φ₃ = 3) ∧
    (let φ₅ : 𝒪₂ := ofMvPolynomial (MvPolynomial.aSingularity 5);
      IsAnalyticASingularity 5 φ₅ ∧ IsQuasiHomogeneous φ₅ ∧
      analyticMilnorNumber φ₅ = 5 ∧ analyticTjurinaNumber φ₅ = 5) ∧
    (let φ₇ : 𝒪₂ := ofMvPolynomial (MvPolynomial.aSingularity 7);
      IsAnalyticASingularity 7 φ₇ ∧ IsQuasiHomogeneous φ₇ ∧
      analyticMilnorNumber φ₇ = 7 ∧ analyticTjurinaNumber φ₇ = 7) :=
  let mk (k : ℕ) := let h := isAnalyticASingularity_aSingularity k
    (⟨h, h.isQuasiHomogeneous, h.analyticMilnorNumber_eq, h.analyticTjurinaNumber_eq⟩ :
      let φ : 𝒪₂ := ofMvPolynomial (MvPolynomial.aSingularity k)
      IsAnalyticASingularity k φ ∧ IsQuasiHomogeneous φ ∧
        analyticMilnorNumber φ = k ∧ analyticTjurinaNumber φ = k)
  ⟨mk 3, mk 5, mk 7⟩
private lemma isRelPrime_X_zero_X_one_complex :
    IsRelPrime (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) (MvPolynomial.X 1) := by
  intro d hd0 hd1; by_contra hnu
  have hp0 : Prime (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) :=
    prime_of_isHomogeneous_one (MvPolynomial.isHomogeneous_X ℂ 0)
      (MvPolynomial.X_ne_zero 0)
  obtain ⟨q, hq⟩ := ((hp0.irreducible.dvd_iff.mp hd0).resolve_left hnu).dvd.trans hd1
  simpa using congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℂ)) hq
/-- Concrete complex node witness: $x y \in \mathbb{C}\{x, y\}$ is quasi-homogeneous, an ordinary
double point, and has $\mu = \tau = 1$. -/
theorem isQuasiHomogeneous_node_witness :
    let φ : 𝒪₂ := ofMvPolynomial (MvPolynomial.X 0 * MvPolynomial.X 1)
    IsQuasiHomogeneous φ ∧ IsOrdinarySingularity 2 (taylorMvPowerSeries φ) ∧
    analyticMilnorNumber φ = 1 ∧ analyticTjurinaNumber φ = 1 := by
  intro φ
  let P : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 * MvPolynomial.X 1
  have hP : P.IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 1)
  have hpart : MvPowerSeries.homogeneousComponentPolynomial 2 (taylorMvPowerSeries φ) = P := by
    rw [taylorMvPowerSeries_ofMvPolynomial,
      homogeneousComponentPolynomial_coe_of_isHomogeneous hP]
  have hord : IsOrdinarySingularity 2 (taylorMvPowerSeries φ) := by
    refine ⟨le_rfl, order_eq_nat_iff_le_order_and_ne_zero.mpr
      ⟨taylorMvPowerSeries_ofMvPolynomial P ▸ le_order_coe_of_isHomogeneous hP,
        hpart ▸ mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)⟩,
      hpart ▸ squarefree_of_isRelPrime_pderiv fun g hg0 hg1 ↦
        isRelPrime_X_zero_X_one_complex (by simpa [P, Derivation.leibniz] using hg1)
          (by simpa [P, Derivation.leibniz] using hg0)⟩
  exact ⟨isQuasiHomogeneous_ofMvPolynomial_isHomogeneous (by omega) hP, hord,
    by simpa using analyticMilnorNumber_eq_of_isOrdinarySingularity hord,
    by simpa using analyticTjurinaNumber_eq_of_isOrdinarySingularity_of_le_four hord (by omega)⟩
/-- **Non-quasi-homogeneous ordinary quintic witness over $\mathbb{C}$**:
$\varphi = x^5 + y^5 + x^3 y^3 \in \mathbb{C}\{x, y\}$ is an ordinary $5$-fold singularity with
$\mu(\varphi) = 16$ and $\tau(\varphi) = 15$, hence is **not** quasi-homogeneous. -/
theorem not_isQuasiHomogeneous_quintic_witness :
    let φ : 𝒪₂ := ofMvPolynomial (MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5 +
      MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3)
    IsOrdinarySingularity 5 (taylorMvPowerSeries φ) ∧
    analyticMilnorNumber φ = 16 ∧ analyticTjurinaNumber φ = 15 ∧ ¬ IsQuasiHomogeneous φ := by
  intro φ
  let P5 : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5
  let P6 : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3
  have hP5 : P5.IsHomogeneous 5 :=
    (MvPolynomial.isHomogeneous_X_pow 0 5).add (MvPolynomial.isHomogeneous_X_pow 1 5)
  have hP6 : P6.IsHomogeneous 6 :=
    (MvPolynomial.isHomogeneous_X_pow 0 3).mul (MvPolynomial.isHomogeneous_X_pow 1 3)
  set f : MvPowerSeries (Fin 2) ℂ := taylorMvPowerSeries φ
  set P6s : MvPowerSeries (Fin 2) ℂ := (P6 : MvPowerSeries (Fin 2) ℂ)
  have hf_eq : f = (P5 : MvPowerSeries (Fin 2) ℂ) + P6s := by
    simp [f, φ, P5, P6s, P6, taylorMvPowerSeries_ofMvPolynomial]
  have hpart5 : MvPowerSeries.homogeneousComponentPolynomial 5 f = P5 := by
    rw [hf_eq, homogeneousComponentPolynomial_add_of_le_order (le_order_coe_of_isHomogeneous hP6),
      homogeneousComponentPolynomial_coe_of_isHomogeneous hP5]
  have hdp5 (i : Fin 2) :
      MvPolynomial.pderiv i P5 = MvPolynomial.C (5 : ℂ) * MvPolynomial.X i ^ 4 := by
    fin_cases i <;> simp [P5, map_ofNat]
  have hord : IsOrdinarySingularity 5 f := by
    refine ⟨by omega, order_eq_nat_iff_le_order_and_ne_zero.mpr ⟨hf_eq ▸
      MvPowerSeries.le_order_add (le_order_coe_of_isHomogeneous hP5)
        (le_trans (by decide) (le_order_coe_of_isHomogeneous hP6)),
      hpart5 ▸ fun h0 ↦ by
        simpa [P5] using congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℂ)) h0⟩, ?_⟩
    rw [hpart5]; refine squarefree_of_isRelPrime_pderiv fun g hg0 hg1 ↦ ?_
    have hdiv (i : Fin 2) (h : g ∣ MvPolynomial.pderiv i P5) : g ∣ MvPolynomial.X i ^ 4 := by
      obtain ⟨q, hq⟩ := h; rw [hdp5] at hq; refine ⟨MvPolynomial.C (5 : ℂ)⁻¹ * q, ?_⟩
      rw [← mul_assoc, mul_comm g, mul_assoc, ← hq, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ (by norm_num), map_one, one_mul]
    exact (isRelPrime_X_zero_X_one_complex.pow_left (m := 4)).pow_right (n := 4)
      (hdiv 0 hg0) (hdiv 1 hg1)
  have hμ : analyticMilnorNumber φ = 16 := by
    simpa using analyticMilnorNumber_eq_of_isOrdinarySingularity hord
  have hτ : analyticTjurinaNumber φ = 15 := by
    rw [analyticTjurinaNumber_eq_mvPowerSeries]
    obtain ⟨h0, h1, hcop⟩ := pderiv_order_and_coprime hord
    have hpow7 : 𝔪_ps ^ 7 ≤ MvPowerSeries.jacobianIdeal f :=
      jacobianIdeal_eq_span_pair f ▸
        maximalIdeal_pow_le_span_of_isRelPrime_initialForm (m := 4) (by omega)
          h0 h1 rfl rfl hcop
    have heuler_rem : MvPowerSeries.C (5 : ℂ) * f - MvPowerSeries.X 0 * MvPowerSeries.pderiv 0 f -
        MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 f = -P6s := by
      have h5 := hP5.sum_X_mul_pderiv; have h6 := hP6.sum_X_mul_pderiv
      simp only [Fin.sum_univ_two, nsmul_eq_mul, Nat.cast_ofNat] at h5 h6
      have hmap := congrArg (taylorMvPowerSeries.comp ofMvPolynomial)
        (show MvPolynomial.C (5 : ℂ) * (P5 + P6) - MvPolynomial.X 0 * MvPolynomial.pderiv 0
          (P5 + P6) - MvPolynomial.X 1 * MvPolynomial.pderiv 1 (P5 + P6) = -P6 by
          simp only [map_add, map_ofNat]; linear_combination -h5 - h6)
      simp only [AlgHom.comp_apply, map_sub, map_mul, map_neg, ← analyticGermPDeriv_ofMvPolynomial,
        ← taylorMvPowerSeries_pderiv] at hmap
      simpa only [show taylorMvPowerSeries (ofMvPolynomial (P5 + P6)) = f from rfl,
        taylorMvPowerSeries_ofMvPolynomial, MvPolynomial.coe_C, MvPolynomial.coe_X] using hmap
    have hmon_ge6 : ((6 : ℕ) : ℕ∞) ≤ P6s.order := le_order_coe_of_isHomogeneous hP6
    have hmon_not_mem : P6s ∉ MvPowerSeries.jacobianIdeal f := by
      intro hmem; rw [jacobianIdeal_eq_span_pair] at hmem
      have hpm := homogeneousComponentPolynomial_mem_span_of_mem_span_of_isRelPrime (m := 4)
        (by omega) h0 h1 rfl rfl hcop hmem hmon_ge6
      rw [homogeneousComponentPolynomial_pderiv, homogeneousComponentPolynomial_pderiv, hpart5,
        homogeneousComponentPolynomial_coe_of_isHomogeneous hP6, Ideal.mem_span_pair] at hpm
      obtain ⟨A, B, hAB⟩ := hpm
      have hc := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff (biExp 3 3)) hAB
      have hkill (i : Fin 2) (Q : MvPolynomial (Fin 2) ℂ) :
          (Q * MvPolynomial.pderiv i P5).coeff (biExp 3 3) = 0 := by
        rw [hdp5 i, MvPolynomial.coeff_mul]; refine Finset.sum_eq_zero fun uv huv ↦ ?_
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        split_ifs with hs
        · exfalso; have hle := DFunLike.congr_fun (Finset.mem_antidiagonal.mp huv) i
          simp only [Finsupp.add_apply, ← hs, Finsupp.single_eq_same] at hle
          fin_cases i <;> simp [biExp_zero, biExp_one] at hle
        · simp
      have hrhs : P6.coeff (biExp 3 3) = 1 := by
        simp only [P6, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
        change (MvPolynomial.monomial (biExp 3 3) (1 : ℂ)).coeff _ = 1; simp
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hkill 0 A, hkill 1 B, add_zero, hrhs] at hc
      exact zero_ne_one hc
    have hf_eq_mon : MvPowerSeries.mkMilnor f f = (-5⁻¹ : ℂ) • MvPowerSeries.mkMilnor f P6s := by
      have h1 : (5 : ℂ) • MvPowerSeries.mkMilnor f f = -MvPowerSeries.mkMilnor f P6s := by
        rw [← map_smul, MvPowerSeries.smul_eq_C_mul, ← map_neg, RingTheory.mkMilnor_eq_iff,
          ← heuler_rem, show MvPowerSeries.C (5 : ℂ) * f - (MvPowerSeries.C (5 : ℂ) * f -
            MvPowerSeries.X 0 * MvPowerSeries.pderiv 0 f - MvPowerSeries.X 1 *
            MvPowerSeries.pderiv 1 f) = MvPowerSeries.X 0 * MvPowerSeries.pderiv 0 f +
            MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 f by ring]
        exact Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal _ f 0))
          (Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal _ f 1))
      rw [← inv_smul_smul₀ (by norm_num : (5 : ℂ) ≠ 0) (MvPowerSeries.mkMilnor f f), h1,
        smul_neg, neg_smul]
    let π : MvPowerSeries.MilnorAlgebra f →ₗ[ℂ] MvPowerSeries.TjurinaAlgebra f :=
      (MvPowerSeries.milnorToTjurina f).toLinearMap
    have hker_eq : LinearMap.ker π = Submodule.span ℂ {MvPowerSeries.mkMilnor f P6s} := by
      refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      · obtain ⟨g, rfl⟩ := RingTheory.mkMilnor_surjective _ f x
        rw [LinearMap.mem_ker] at hx; change MvPowerSeries.milnorToTjurina f _ = 0 at hx
        rw [RingTheory.milnorToTjurina_mkMilnor, RingTheory.mkTjurina_eq_zero_iff] at hx
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp
          (by simpa only [RingTheory.tjurinaIdeal_def] using hx :
            g ∈ Ideal.span {f} ⊔ MvPowerSeries.jacobianIdeal f)
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
        let c₀ : ℂ := MvPowerSeries.constantCoeff c
        have hc_sub : (1 : ℕ∞) ≤ (c - MvPowerSeries.C c₀).order :=
          MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (by simp [c₀])
        have htail : (c - MvPowerSeries.C c₀) * P6s ∈ MvPowerSeries.jacobianIdeal f := by
          refine hpow7 (le_order_iff_mem_maximalIdeal_pow.mp ?_)
          have h7 : ((7 : ℕ) : ℕ∞) = 1 + 6 := by decide
          rw [h7]; exact (add_le_add hc_sub hmon_ge6).trans MvPowerSeries.le_order_mul
        refine Submodule.mem_span_singleton.mpr ⟨-5⁻¹ * c₀, ?_⟩
        rw [← hab, map_add, RingTheory.mkMilnor_eq_zero_iff.mpr hb, add_zero, map_mul, hf_eq_mon,
          smul_mul_assoc, ← map_mul,
          show MvPowerSeries.mkMilnor f (P6s * c) = c₀ • MvPowerSeries.mkMilnor f P6s by
            rw [← map_smul, RingTheory.mkMilnor_eq_iff, MvPowerSeries.smul_eq_C_mul]
            simpa [show P6s * c - MvPowerSeries.C c₀ * P6s = (c - MvPowerSeries.C c₀) * P6s by ring]
              using htail, smul_smul]
      · change MvPowerSeries.milnorToTjurina f (MvPowerSeries.mkMilnor f P6s) = 0
        rw [RingTheory.milnorToTjurina_mkMilnor, RingTheory.mkTjurina_eq_zero_iff]
        exact neg_mem_iff.mp (heuler_rem ▸ Ideal.sub_mem _
          (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (RingTheory.self_mem_tjurinaIdeal _ f))
            (Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_tjurinaIdeal _ f 0)))
          (Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_tjurinaIdeal _ f 1)))
    have hker_len : Module.length ℂ (LinearMap.ker π) = 1 := by
      have e := (LinearEquiv.toSpanNonzeroSingleton ℂ (MvPowerSeries.MilnorAlgebra f)
        (MvPowerSeries.mkMilnor f P6s) fun h ↦
          hmon_not_mem (RingTheory.mkMilnor_eq_zero_iff.mp h)).trans
        (LinearEquiv.ofEq _ _ hker_eq.symm)
      rw [← e.length_eq, Module.length_eq_one]
    have hexact := Module.length_eq_add_of_exact (LinearMap.ker π).subtype π
      (Submodule.subtype_injective _) (RingTheory.milnorToTjurina_surjective _ f)
      (LinearMap.exact_subtype_ker_map π)
    have hμ_ps : Module.length ℂ (MvPowerSeries.MilnorAlgebra f) = 16 := by
      rw [← MvPowerSeries.milnorNumber_def]; simpa using hord.milnorNumber_eq
    rw [hμ_ps, hker_len, ← MvPowerSeries.tjurinaNumber_def] at hexact
    rw [show (16 : ℕ∞) = 1 + 15 by decide] at hexact
    exact (WithTop.add_left_inj (by decide : (1 : ℕ∞) ≠ ⊤)).mp hexact.symm
  refine ⟨hord, hμ, hτ, fun hqh ↦ ?_⟩
  have heq := hqh.analyticTjurinaNumber_eq_analyticMilnorNumber
  rw [hτ, hμ] at heq; exact absurd heq (by decide)
end AnalyticASingularity

end Papers.arxiv_2412_08436
