module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Checcoli, Arno Fehm, "On Widmer’s
   criteria for the Northcott property", arXiv:2401.03730, https://arxiv.org/abs/2401.03730,
   DOI: https://doi.org/10.1090/proc/16926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Galois.Abelian
public import Papers.arxiv_2401_03730.Defs

import PaperLib.NumberTheory.Height.SilvermanDiscriminant
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# Widmer's Northcott Criterion and its Galois Simplification

This module formalizes Widmer's relative-discriminant criterion for the Northcott property and its
simplification for Galois and abelian extensions from `arXiv:2401.03730` (Sara Checcoli and Arno
Fehm, *On Widmer's criteria for the Northcott property*), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_03730.widmerGammaAux_sup_adjoin_le_two_mul_exp`,
  `Papers.arxiv_2401_03730.widmerGamma_sup_adjoin_le_two_mul_exp`: Widmer's relative
  discriminant upper bound $\gamma(K(\alpha) / K) \le 2 \exp(2 h(\alpha))$ for any algebraic
  element $\alpha$ over a number field $K$.
- `Papers.arxiv_2401_03730.hasNorthcottProperty_of_widmerLiminf_eq_top`,
  `Papers.arxiv_2401_03730.northcott_absLogHeight₁_of_widmerLiminf_eq_top`,
  `Papers.arxiv_2401_03730.widmerLiminf_eq_liminf_strictSubextension`,
  `Papers.arxiv_2401_03730.hasNorthcottProperty_of_liminf_strictSubextension_eq_top`: Widmer's
  new sufficient criterion for the Northcott property when
  $\liminf_{K \subseteq M \subset L} \gamma(M / K) = \infty$.
- `Papers.arxiv_2401_03730.widmerGammaAux_le_widmerGammaAux_inf_of_linearDisjoint`: monotonicity
  $\gamma_M(F) \le \gamma_M(M \cap F)$ for number fields $M$ and $F$ linearly disjoint over
  $M \cap F$.
- `Papers.arxiv_2401_03730.widmerGammaSub_eq_widmerGamma`: equality
  $\gamma'(M / K) = \gamma(M / K)$ for any finite Galois extension $M / K$ of number fields,
  together with its cofinite lower-limit consequences
  `widmerLiminf_eq_widmerSubLiminf_of_forall_isGalois`,
  `widmerLiminf_eq_widmerSubLiminf_of_isAbelianGalois_extendScalars`,
  `widmerLiminf_eq_widmerSubLiminf_of_isAbelianGalois`, and
  `widmerLiminf_eq_widmerSubLiminf_of_commute`.

## Source correspondence

- `\label{new-crit-Wid}` (`main.tex`, lines 105–112):
  `hasNorthcottProperty_of_widmerLiminf_eq_top`,
  `northcott_absLogHeight₁_of_widmerLiminf_eq_top`, `widmerLiminf_eq_liminf_strictSubextension`,
  `hasNorthcottProperty_of_liminf_strictSubextension_eq_top`.
- `\label{simply-Wid-prop}` (`main.tex`, lines 187–225):
  `widmerGammaAux_le_widmerGammaAux_inf_of_linearDisjoint`.
- `\label{simply-Wid}` (`main.tex`, lines 227–239) and §3 (`main.tex`, lines 319–323):
  `widmerGammaSub_eq_widmerGamma`, `widmerLiminf_eq_widmerSubLiminf_of_forall_isGalois`,
  `widmerLiminf_eq_widmerSubLiminf_of_isAbelianGalois_extendScalars`,
  `widmerLiminf_eq_widmerSubLiminf_of_isAbelianGalois`,
  `widmerLiminf_eq_widmerSubLiminf_of_commute`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_03730

open scoped NumberField
open Filter Ideal IntermediateField Module NumberField Polynomial

/-! ### Widmer's new criterion for the Northcott property -/

private lemma finiteDimensional_of_le {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {E M : IntermediateField K Ω} (hEM : E ≤ M) [FiniteDimensional K M] :
    FiniteDimensional K E :=
  Module.Finite.of_injective (IntermediateField.inclusion hEM).toLinearMap
    (IntermediateField.inclusion hEM).injective

private lemma isAlgebraic_val_of_isAlgebraic {Ω : Type*} [Field Ω] [CharZero Ω]
    {L : IntermediateField ℚ Ω} [Algebra.IsAlgebraic ℚ L] (x : L) :
    IsAlgebraic ℚ (x : Ω) := by
  obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x
  refine ⟨p, hp0, ?_⟩
  have hmap := congrArg L.val hp
  rwa [← aeval_algHom_apply, map_zero] at hmap

/-- For number fields $K \subseteq F$ in an ambient characteristic-zero field $\Omega$ and any
element $\alpha \in \Omega$ algebraic over $\mathbb{Q}$, the normalized relative discriminant
quantity of $M = K(\alpha)$ over $F$ satisfies $\gamma_M(F) \le 2 \exp(2 h(\alpha))$. -/
theorem widmerGammaAux_sup_adjoin_le_two_mul_exp {Ω : Type*} [Field Ω] [CharZero Ω]
    {K F : IntermediateField ℚ Ω} (hKF : K ≤ F) [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ F] {α : Ω} (hα : IsAlgebraic ℚ α) :
    widmerGammaAux (K ⊔ IntermediateField.adjoin ℚ {α}) F ≤
      2 * Real.exp (2 * absLogHeight₁ α) := by
  have : FiniteDimensional ℚ ↥(IntermediateField.adjoin ℚ {α}) :=
    IntermediateField.adjoin.finiteDimensional hα.isIntegral
  let M : IntermediateField ℚ Ω := K ⊔ IntermediateField.adjoin ℚ {α}
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup K _
  have : FiniteDimensional ℚ ↥(M ⊔ F) := IntermediateField.finiteDimensional_sup M F
  let MF : IntermediateField F Ω := IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)
  have : FiniteDimensional F ↥MF :=
    IntermediateField.finiteDimensional_extendScalars (le_sup_right : F ≤ M ⊔ F)
  have hα_mem : α ∈ M ⊔ F :=
    (le_sup_left : M ≤ M ⊔ F)
      ((le_sup_right : IntermediateField.adjoin ℚ {α} ≤ M)
        (IntermediateField.mem_adjoin_simple_self ℚ α))
  let β : ↥MF := ⟨α, hα_mem⟩
  have hβ_gen : IntermediateField.adjoin F {β} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    let E_F : IntermediateField F ↥MF := IntermediateField.adjoin F {β}
    let L_Ω : IntermediateField ℚ Ω := (E_F.map MF.val).restrictScalars ℚ
    have hF_le : F ≤ L_Ω := by
      intro y hy
      exact ⟨algebraMap F ↥MF ⟨y, hy⟩, E_F.algebraMap_mem ⟨y, hy⟩, MF.val.commutes ⟨y, hy⟩⟩
    have hadj_le : IntermediateField.adjoin ℚ {α} ≤ L_Ω := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨β, IntermediateField.mem_adjoin_simple_self F β, rfl⟩
    have hMF_le : M ⊔ F ≤ L_Ω := sup_le (sup_le (hKF.trans hF_le) hadj_le) hF_le
    obtain ⟨w, hw, hw_eq⟩ := hMF_le z.2
    have hzw : z = w := Subtype.ext hw_eq.symm
    exact hzw ▸ hw
  rw [widmerGammaAux_apply]
  have hbound := NumberField.rpow_absNorm_relDiscr_le_exp_absLogHeight₁ hβ_gen
  have hht : absLogHeight₁ β = absLogHeight₁ α :=
    (absLogHeight₁_map MF.val.toRingHom β).symm
  rwa [hht] at hbound

/-- For any number field $K \subseteq \Omega$ and any element $\alpha \in \Omega$ algebraic over
$\mathbb{Q}$, Widmer's invariant of $K(\alpha) / K$ satisfies
$\gamma(K(\alpha) / K) \le 2 \exp(2 h(\alpha))$. -/
theorem widmerGamma_sup_adjoin_le_two_mul_exp {Ω : Type*} [Field Ω] [CharZero Ω]
    (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] {α : Ω} (hα : IsAlgebraic ℚ α) :
    widmerGamma K (K ⊔ IntermediateField.adjoin ℚ {α}) ≤
      2 * Real.exp (2 * absLogHeight₁ α) := by
  have : FiniteDimensional ℚ ↥(IntermediateField.adjoin ℚ {α}) :=
    IntermediateField.adjoin.finiteDimensional hα.isIntegral
  have : FiniteDimensional ℚ ↥(K ⊔ IntermediateField.adjoin ℚ {α}) :=
    IntermediateField.finiteDimensional_sup K _
  rw [widmerGamma_le_iff]
  intro F hKF _
  exact widmerGammaAux_sup_adjoin_le_two_mul_exp hKF hα

/-- **Widmer's criterion for the Northcott property**: if $K \subseteq L$ is an algebraic
extension of a number field $K$ inside a characteristic-zero field $\Omega$ satisfying
$\liminf_{K \subseteq M \subseteq L} \gamma(M / K) = \infty$ over all number fields $M$ between
$K$ and $L$, then $L$ has the Northcott property. -/
theorem hasNorthcottProperty_of_widmerLiminf_eq_top {Ω : Type*} [Field Ω] [CharZero Ω]
    {K L : IntermediateField ℚ Ω} (hKL : K ≤ L) [FiniteDimensional ℚ K]
    [Algebra.IsAlgebraic ℚ L] (hlim : widmerLiminf K L = ⊤) :
    HasNorthcottProperty L := by
  rw [hasNorthcottProperty_iff_forall_le]
  intro B
  let C : ℝ := 2 * Real.exp (2 * B)
  have hS : {M : FiniteSubextension K L | widmerGamma K M.1 ≤ C}.Finite :=
    (widmerLiminf_eq_top_iff K L).mp hlim C
  refine (hS.biUnion fun M _ ↦
    (((hasNorthcottProperty_iff_forall_le M.1).mp (hasNorthcottProperty_numberField M.1) B).image
      (IntermediateField.inclusion M.le_right))).subset ?_
  intro x hx
  have hx_alg : IsAlgebraic ℚ (x : Ω) := isAlgebraic_val_of_isAlgebraic x
  have : FiniteDimensional ℚ ↥(IntermediateField.adjoin ℚ {(x : Ω)}) :=
    IntermediateField.adjoin.finiteDimensional hx_alg.isIntegral
  let M₀ : IntermediateField ℚ Ω := K ⊔ IntermediateField.adjoin ℚ {(x : Ω)}
  have hM₀_le : M₀ ≤ L :=
    sup_le hKL (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.2))
  have hM₀_fd : FiniteDimensional ℚ M₀ := IntermediateField.finiteDimensional_sup K _
  let M : FiniteSubextension K L := ⟨M₀, le_sup_left, hM₀_le, hM₀_fd⟩
  have hM_mem : M ∈ {N : FiniteSubextension K L | widmerGamma K N.1 ≤ C} := by
    change widmerGamma K M₀ ≤ 2 * Real.exp (2 * B)
    have h1 := widmerGamma_sup_adjoin_le_two_mul_exp K hx_alg
    have hht : absLogHeight₁ (x : Ω) = absLogHeight₁ x := absLogHeight₁_map L.val.toRingHom x
    rw [hht] at h1
    have hexp : Real.exp (2 * absLogHeight₁ x) ≤ Real.exp (2 * B) :=
      Real.exp_le_exp.mpr (by linarith [show absLogHeight₁ x ≤ B from hx])
    exact h1.trans (mul_le_mul_of_nonneg_left hexp zero_le_two)
  have hx_M₀ : (x : Ω) ∈ M₀ :=
    (le_sup_right : IntermediateField.adjoin ℚ {(x : Ω)} ≤ M₀)
      (IntermediateField.mem_adjoin_simple_self ℚ (x : Ω))
  let y : M.1 := ⟨(x : Ω), hx_M₀⟩
  have hy_ht : absLogHeight₁ y ≤ B := by
    have hmap : absLogHeight₁ (IntermediateField.inclusion M.le_right y) = absLogHeight₁ y :=
      absLogHeight₁_map (IntermediateField.inclusion M.le_right).toRingHom y
    have hyx : IntermediateField.inclusion M.le_right y = x := Subtype.ext rfl
    rw [← hmap, hyx]
    exact hx
  exact Set.mem_biUnion hM_mem ⟨y, hy_ht, Subtype.ext rfl⟩

/-- Reformulation of `hasNorthcottProperty_of_widmerLiminf_eq_top` using `Northcott` on
`NumberField.absLogHeight₁`. -/
theorem northcott_absLogHeight₁_of_widmerLiminf_eq_top {Ω : Type*} [Field Ω] [CharZero Ω]
    {K L : IntermediateField ℚ Ω} (hKL : K ≤ L) [FiniteDimensional ℚ K]
    [Algebra.IsAlgebraic ℚ L] (hlim : widmerLiminf K L = ⊤) :
    Northcott (absLogHeight₁ (K := L)) :=
  (hasNorthcottProperty_iff_northcott L).mp
    (hasNorthcottProperty_of_widmerLiminf_eq_top hKL hlim)

/-- When $L / \mathbb{Q}$ is infinite, `widmerLiminf K L` coincides with the cofinite lower limit
indexed strictly over proper number-field subextensions $K \subseteq M \subsetneq L$. -/
theorem widmerLiminf_eq_liminf_strictSubextension {Ω : Type*} [Field Ω] [CharZero Ω]
    (K L : IntermediateField ℚ Ω) (hL_inf : ¬ FiniteDimensional ℚ L) :
    widmerLiminf K L =
      Filter.liminf
        (fun M : {M : IntermediateField ℚ Ω // K ≤ M ∧ M < L ∧ FiniteDimensional ℚ M} ↦
          (widmerGamma K M.1 : EReal))
        Filter.cofinite := by
  let e : {M : IntermediateField ℚ Ω // K ≤ M ∧ M < L ∧ FiniteDimensional ℚ M} ≃
      FiniteSubextension K L :=
    ⟨fun M ↦ ⟨M.1, M.2.1, M.2.2.1.le, M.2.2.2⟩,
      fun M ↦ ⟨M.1, M.le_left, M.lt_right hL_inf, M.instFiniteDimensional⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [widmerLiminf_def, Filter.liminf_eq, Filter.liminf_eq]
  congr 1; ext a
  simp only [Set.mem_ofPred_eq, Filter.eventually_cofinite]
  exact ⟨fun hfin ↦ (hfin.preimage e.injective.injOn).subset fun _ hM ↦ hM,
    fun hfin ↦ (hfin.image e).subset fun M hM ↦ ⟨e.symm M, hM, e.apply_symm_apply M⟩⟩

/-- **Widmer's criterion for infinite algebraic extensions**: if $K$ is a number field, $L / K$
is an infinite algebraic extension inside $\Omega$, and
$\liminf_{K \subseteq M \subsetneq L} \gamma(M / K) = \infty$, then $L$ has the Northcott
property. -/
theorem hasNorthcottProperty_of_liminf_strictSubextension_eq_top
    {Ω : Type*} [Field Ω] [CharZero Ω] {K L : IntermediateField ℚ Ω} (hKL : K ≤ L)
    [FiniteDimensional ℚ K] [Algebra.IsAlgebraic ℚ L] (hL_inf : ¬ FiniteDimensional ℚ L)
    (hlim : Filter.liminf
      (fun M : {M : IntermediateField ℚ Ω // K ≤ M ∧ M < L ∧ FiniteDimensional ℚ M} ↦
        (widmerGamma K M.1 : EReal))
      Filter.cofinite = ⊤) :
    HasNorthcottProperty L := by
  rw [← widmerLiminf_eq_liminf_strictSubextension K L hL_inf] at hlim
  exact hasNorthcottProperty_of_widmerLiminf_eq_top hKL hlim

/-! ### Linear disjointness and Galois simplification of Widmer's criterion -/

/-- If two number fields $M$ and $F$ inside $\Omega$ are linearly disjoint over their intersection
$M \cap F$, then $\gamma_M(F) \le \gamma_M(M \cap F)$. -/
theorem widmerGammaAux_le_widmerGammaAux_inf_of_linearDisjoint
    {Ω : Type*} [Field Ω] [CharZero Ω] (M F : IntermediateField ℚ Ω)
    [FiniteDimensional ℚ M] [FiniteDimensional ℚ F]
    (hdisj : (IntermediateField.extendScalars (inf_le_left : M ⊓ F ≤ M)).LinearDisjoint
      (IntermediateField.extendScalars (inf_le_right : M ⊓ F ≤ F))) :
    widmerGammaAux M F ≤ widmerGammaAux M (M ⊓ F) := by
  let E : IntermediateField ℚ Ω := M ⊓ F
  have hEM : E ≤ M := inf_le_left
  have hEF : E ≤ F := inf_le_right
  have : FiniteDimensional ℚ E := finiteDimensional_of_le hEM
  have : FiniteDimensional ℚ ↥(M ⊔ F) := IntermediateField.finiteDimensional_sup M F
  let M_E : IntermediateField E Ω := IntermediateField.extendScalars hEM
  let F_E : IntermediateField E Ω := IntermediateField.extendScalars hEF
  let MF_E : IntermediateField E Ω :=
    IntermediateField.extendScalars (hEM.trans (le_sup_left : M ≤ M ⊔ F))
  let MF_M : IntermediateField M Ω := IntermediateField.extendScalars (le_sup_left : M ≤ M ⊔ F)
  let MF_F : IntermediateField F Ω := IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)
  have : FiniteDimensional E M_E := IntermediateField.finiteDimensional_extendScalars hEM
  have : FiniteDimensional E F_E := IntermediateField.finiteDimensional_extendScalars hEF
  have : FiniteDimensional E MF_E :=
    IntermediateField.finiteDimensional_extendScalars (hEM.trans (le_sup_left : M ≤ M ⊔ F))
  have : FiniteDimensional M MF_M :=
    IntermediateField.finiteDimensional_extendScalars (le_sup_left : M ≤ M ⊔ F)
  have : FiniteDimensional F MF_F :=
    IntermediateField.finiteDimensional_extendScalars (le_sup_right : F ≤ M ⊔ F)
  -- Degree relations from tower multiplicativity and linear disjointness over E = M ⊓ F.
  have hsup_E : MF_E = M_E ⊔ F_E := (IntermediateField.extendScalars_sup hEM hEF).symm
  have hfin_MFE_mul : finrank E MF_E = finrank E M_E * finrank E F_E := by
    calc finrank E MF_E = finrank E ↥(M_E ⊔ F_E) :=
          (IntermediateField.equivOfEq hsup_E).toLinearEquiv.finrank_eq
      _ = finrank E M_E * finrank E F_E := hdisj.finrank_sup
  have hmul_M : finrank E M_E * finrank M MF_M = finrank E MF_E := by
    rw [← relfinrank_eq_finrank_of_le, ← relfinrank_eq_finrank_of_le,
      ← relfinrank_eq_finrank_of_le]
    exact relfinrank_mul_relfinrank hEM le_sup_left
  have hmul_F : finrank E F_E * finrank F MF_F = finrank E MF_E := by
    rw [← relfinrank_eq_finrank_of_le, ← relfinrank_eq_finrank_of_le,
      ← relfinrank_eq_finrank_of_le]
    exact relfinrank_mul_relfinrank hEF le_sup_right
  have hdeg_F_eq : finrank F MF_F = finrank E M_E := by
    refine Nat.eq_of_mul_eq_mul_left (finrank_pos (R := E) (M := F_E)) ?_
    rw [hmul_F, hfin_MFE_mul, mul_comm]
  have hQ_M : finrank ℚ E * finrank E M_E = finrank ℚ M := by
    rw [← relfinrank_eq_finrank_of_le]; exact finrank_bot_mul_relfinrank hEM
  have hQ_MFE : finrank ℚ E * finrank E MF_E = finrank ℚ ↥(M ⊔ F) := by
    rw [← relfinrank_eq_finrank_of_le]; exact finrank_bot_mul_relfinrank (hEM.trans le_sup_left)
  have hQ_MFM : finrank ℚ M * finrank M MF_M = finrank ℚ ↥(M ⊔ F) := by
    rw [← relfinrank_eq_finrank_of_le]; exact finrank_bot_mul_relfinrank le_sup_left
  -- Discriminant tower identities and Tôyama's divisibility inequality over E.
  have htower_MF : |(discr ↥(M ⊔ F) : ℝ)| =
      |(discr E : ℝ)| ^ finrank E MF_E * Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 MF_E)) :=
    abs_discr_eq_pow_mul_absNorm_relDiscr E MF_E
  have htower_M : |(discr M : ℝ)| =
      |(discr E : ℝ)| ^ finrank E M_E * Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 M_E)) :=
    abs_discr_eq_pow_mul_absNorm_relDiscr E M_E
  have htower_F : |(discr F : ℝ)| =
      |(discr E : ℝ)| ^ finrank E F_E * Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 F_E)) :=
    abs_discr_eq_pow_mul_absNorm_relDiscr E F_E
  have htoy_real : (Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 MF_E)) : ℝ) ≤
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 M_E)) : ℝ) ^ finrank M MF_M *
        (Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 F_E)) : ℝ) ^ finrank F MF_F := by
    exact_mod_cast absNorm_relDiscr_compositum_le hEM hEF
  have hdiscr_ineq : |(discr ↥(M ⊔ F) : ℝ)| * |(discr E : ℝ)| ^ finrank E MF_E ≤
      |(discr M : ℝ)| ^ finrank M MF_M * |(discr F : ℝ)| ^ finrank F MF_F := by
    calc |(discr ↥(M ⊔ F) : ℝ)| * |(discr E : ℝ)| ^ finrank E MF_E
        = (|(discr E : ℝ)| ^ finrank E MF_E *
            Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 MF_E))) *
            |(discr E : ℝ)| ^ finrank E MF_E := by rw [htower_MF]
      _ ≤ (|(discr E : ℝ)| ^ finrank E MF_E *
            ((Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 M_E)) : ℝ) ^ finrank M MF_M *
              (Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 F_E)) : ℝ) ^ finrank F MF_F)) *
            |(discr E : ℝ)| ^ finrank E MF_E := by gcongr
      _ = (|(discr E : ℝ)| ^ (finrank E M_E * finrank M MF_M) *
            (Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 M_E)) : ℝ) ^ finrank M MF_M) *
          (|(discr E : ℝ)| ^ (finrank E F_E * finrank F MF_F) *
            (Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 F_E)) : ℝ) ^ finrank F MF_F) := by
          conv_lhs => lhs; lhs; rw [← hmul_M]
          conv_lhs => rhs; rw [← hmul_F]
          ring
      _ = |(discr M : ℝ)| ^ finrank M MF_M * |(discr F : ℝ)| ^ finrank F MF_F := by
          rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← htower_M, ← htower_F]
  -- Extract roots and compare quotient formulas for γ_M(F) and γ_M(E).
  rw [widmerGammaAux_eq_discr_div M F, widmerGammaAux_eq_discr_div_of_le hEM]
  have hposE : 0 < |(discr E : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero E))
  have hposM : 0 < |(discr M : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero M))
  have hposF : 0 < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hposF _) (Real.rpow_pos_of_pos hposE _)]
  let r : ℝ := 1 / ((finrank ℚ ↥(M ⊔ F) * finrank F MF_F : ℕ) : ℝ)
  have hrpow := Real.rpow_le_rpow (by positivity) hdiscr_ineq (show 0 ≤ r by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast |(discr E : ℝ)|, ← Real.rpow_mul hposE.le,
    ← Real.rpow_natCast |(discr M : ℝ)|, ← Real.rpow_mul hposM.le,
    ← Real.rpow_natCast |(discr F : ℝ)|, ← Real.rpow_mul hposF.le] at hrpow
  have hexpE : (finrank E MF_E : ℝ) * r = 1 / (finrank ℚ M : ℝ) := by
    have h1 : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.mpr finrank_pos
    have h2 : (0 : ℝ) < finrank E MF_E := Nat.cast_pos.mpr finrank_pos
    have h3 : (0 : ℝ) < finrank E M_E := Nat.cast_pos.mpr finrank_pos
    dsimp only [r]; rw [hdeg_F_eq, ← hQ_MFE, ← hQ_M]; push_cast
    field_simp [h1.ne', h2.ne', h3.ne']
  have hexpM : (finrank M MF_M : ℝ) * r = 1 / ((finrank ℚ M * finrank E M_E : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) < finrank ℚ M := Nat.cast_pos.mpr finrank_pos
    have h2 : (0 : ℝ) < finrank M MF_M := Nat.cast_pos.mpr finrank_pos
    have h3 : (0 : ℝ) < finrank E M_E := Nat.cast_pos.mpr finrank_pos
    dsimp only [r]; rw [hdeg_F_eq, ← hQ_MFM]; push_cast
    field_simp [h1.ne', h2.ne', h3.ne']
  have hexpF : (finrank F MF_F : ℝ) * r = 1 / (finrank ℚ ↥(M ⊔ F) : ℝ) := by
    have h1 : (0 : ℝ) < finrank ℚ ↥(M ⊔ F) := Nat.cast_pos.mpr finrank_pos
    have h2 : (0 : ℝ) < finrank F MF_F := Nat.cast_pos.mpr finrank_pos
    dsimp only [r]; push_cast; field_simp [h1.ne', h2.ne']
  rwa [hexpE, hexpM, hexpF] at hrpow

private lemma isGalois_extendScalars_of_le_of_le {Ω : Type*} [Field Ω] [CharZero Ω]
    {K E M : IntermediateField ℚ Ω} (hKE : K ≤ E) (hEM : E ≤ M)
    [IsGalois K ↥(IntermediateField.extendScalars (hKE.trans hEM))] :
    IsGalois E ↥(IntermediateField.extendScalars hEM) := by
  let E_K : IntermediateField K Ω := IntermediateField.extendScalars hKE
  let M_K : IntermediateField K Ω := IntermediateField.extendScalars (hKE.trans hEM)
  have hE_le_M : E_K ≤ M_K := hEM
  exact IntermediateField.isGalois_extendScalars (F := K) (K := E_K) (N := M_K) hE_le_M

/-- **Simplification of Widmer's invariant for Galois extensions**: if $M / K$ is a finite Galois
extension of number fields inside $\Omega$, then $\gamma'(M / K) = \gamma(M / K)$. -/
theorem widmerGammaSub_eq_widmerGamma {Ω : Type*} [Field Ω] [CharZero Ω]
    {K M : IntermediateField ℚ Ω} (hKM : K ≤ M) [FiniteDimensional ℚ M]
    [IsGalois K ↥(IntermediateField.extendScalars hKM)] :
    widmerGammaSub K M = widmerGamma K M := by
  apply le_antisymm (widmerGammaSub_le_widmerGamma hKM)
  have : FiniteDimensional ℚ K := finiteDimensional_of_le hKM
  rw [widmerGamma_le_iff]
  intro F hKF _
  let E : IntermediateField ℚ Ω := M ⊓ F
  have hKE : K ≤ E := le_inf hKM hKF
  have hEM : E ≤ M := inf_le_left
  have hEF : E ≤ F := inf_le_right
  have : FiniteDimensional ℚ E := finiteDimensional_of_le hEM
  have : IsGalois K ↥(IntermediateField.extendScalars (hKE.trans hEM)) := by
    convert ‹IsGalois K ↥(IntermediateField.extendScalars hKM)›
  have : IsGalois E ↥(IntermediateField.extendScalars hEM) :=
    isGalois_extendScalars_of_le_of_le hKE hEM
  have : FiniteDimensional E ↥(IntermediateField.extendScalars hEM) :=
    IntermediateField.finiteDimensional_extendScalars hEM
  have : FiniteDimensional E ↥(IntermediateField.extendScalars hEF) :=
    IntermediateField.finiteDimensional_extendScalars hEF
  have hdisj : (IntermediateField.extendScalars hEM).LinearDisjoint
      (IntermediateField.extendScalars hEF) :=
    IntermediateField.LinearDisjoint.of_inf_eq_bot IntermediateField.extendScalars_inf_eq_bot
  exact (widmerGammaAux_le_widmerGammaAux_inf_of_linearDisjoint M F hdisj).trans
    (le_widmerGammaSub hKE hEM)

/-- If every number field $M$ with $K \subseteq M \subseteq L$ is Galois over $K$, then Widmer's
cofinite lower limit coincides with its subfield-restricted counterpart:
$\liminf_{K \subseteq M \subset L} \gamma(M / K) =
\liminf_{K \subseteq M \subset L} \gamma'(M / K)$. -/
theorem widmerLiminf_eq_widmerSubLiminf_of_forall_isGalois
    {Ω : Type*} [Field Ω] [CharZero Ω] (K L : IntermediateField ℚ Ω)
    (hgal : ∀ M : FiniteSubextension K L,
      IsGalois K ↥(IntermediateField.extendScalars M.le_left)) :
    widmerLiminf K L = widmerSubLiminf K L := by
  rw [widmerLiminf_def, widmerSubLiminf_def]
  congr 1; ext M
  have : IsGalois K ↥(IntermediateField.extendScalars M.le_left) := hgal M
  rw [widmerGammaSub_eq_widmerGamma M.le_left]

/-- If $L / K$ is an abelian Galois extension inside $\Omega$, then
$\liminf_{K \subseteq M \subset L} \gamma(M / K) =
\liminf_{K \subseteq M \subset L} \gamma'(M / K)$. -/
theorem widmerLiminf_eq_widmerSubLiminf_of_isAbelianGalois_extendScalars
    {Ω : Type*} [Field Ω] [CharZero Ω] {K L : IntermediateField ℚ Ω} (hKL : K ≤ L)
    [IsAbelianGalois K ↥(IntermediateField.extendScalars hKL)] :
    widmerLiminf K L = widmerSubLiminf K L := by
  refine widmerLiminf_eq_widmerSubLiminf_of_forall_isGalois K L fun M ↦ ?_
  have hle : IntermediateField.extendScalars M.le_left ≤ IntermediateField.extendScalars hKL :=
    M.le_right
  have : IsAbelianGalois K ↥(IntermediateField.extendScalars M.le_left) :=
    IsAbelianGalois.of_algHom (IntermediateField.inclusion hle)
  infer_instance

/-- If $L / \mathbb{Q}$ is an abelian Galois extension inside $\Omega$, then for every
intermediate field $K$, Widmer's cofinite lower limit equals its restricted counterpart:
$\liminf_{K \subseteq M \subset L} \gamma(M / K) =
\liminf_{K \subseteq M \subset L} \gamma'(M / K)$. -/
theorem widmerLiminf_eq_widmerSubLiminf_of_isAbelianGalois
    {Ω : Type*} [Field Ω] [CharZero Ω] (K L : IntermediateField ℚ Ω) [IsAbelianGalois ℚ L] :
    widmerLiminf K L = widmerSubLiminf K L := by
  refine widmerLiminf_eq_widmerSubLiminf_of_forall_isGalois K L fun M ↦ ?_
  have : IsAbelianGalois ℚ M.1 := IsAbelianGalois.of_algHom (inclusion M.le_right)
  exact IntermediateField.isGalois_extendScalars M.le_left

/-- Variant of `widmerLiminf_eq_widmerSubLiminf_of_isAbelianGalois` phrased directly in terms of
`IsGalois ℚ L` and commutativity of $\mathrm{Gal}(L / \mathbb{Q})$. -/
theorem widmerLiminf_eq_widmerSubLiminf_of_commute
    {Ω : Type*} [Field Ω] [CharZero Ω] (K L : IntermediateField ℚ Ω)
    [IsGalois ℚ L] (hab : ∀ σ τ : L ≃ₐ[ℚ] L, σ * τ = τ * σ) :
    widmerLiminf K L = widmerSubLiminf K L := by
  have : IsMulCommutative (L ≃ₐ[ℚ] L) := ⟨⟨hab⟩⟩
  have : IsAbelianGalois ℚ L := {}
  exact widmerLiminf_eq_widmerSubLiminf_of_isAbelianGalois K L

/-- For an abelian Galois extension $L / K$ of a number field $K$, divergence of the restricted
invariant $\liminf_{K \subseteq M \subset L} \gamma'(M / K) = \infty$ implies the Northcott
property for $L$. -/
theorem hasNorthcottProperty_of_widmerSubLiminf_eq_top
    {Ω : Type*} [Field Ω] [CharZero Ω] {K L : IntermediateField ℚ Ω} (hKL : K ≤ L)
    [FiniteDimensional ℚ K] [IsAbelianGalois K ↥(IntermediateField.extendScalars hKL)]
    (hlim : widmerSubLiminf K L = ⊤) :
    HasNorthcottProperty L := by
  have : IsScalarTower ℚ K ↥(IntermediateField.extendScalars hKL) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic ℚ L :=
    Algebra.IsAlgebraic.trans ℚ K ↥(IntermediateField.extendScalars hKL)
  rw [← widmerLiminf_eq_widmerSubLiminf_of_isAbelianGalois_extendScalars hKL] at hlim
  exact hasNorthcottProperty_of_widmerLiminf_eq_top hKL hlim

/-! ### Non-degenerate witness on a quadratic Galois number field -/

/-- On the Galois quadratic field $\mathbb{Q}(i) = \mathrm{CyclotomicField}\ 4\ \mathbb{Q}$, the
restricted and unrestricted Widmer invariants over $\mathbb{Q}$ coincide and strictly exceed the
trivial lower bound $1$. -/
theorem one_lt_widmerGamma_cyclotomicField_four :
    let K : IntermediateField ℚ (CyclotomicField 4 ℚ) := ⊥
    let M : IntermediateField ℚ (CyclotomicField 4 ℚ) := ⊤
    widmerGammaSub K M = widmerGamma K M ∧ 1 < widmerGamma K M := by
  intro K M
  have hKM : K ≤ M := bot_le
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have : IsAbelianGalois ℚ (CyclotomicField 4 ℚ) := IsCyclotomicExtension.isAbelianGalois {4} ℚ _
  have : IsAbelianGalois ℚ M := IsAbelianGalois.of_algHom IntermediateField.topEquiv.toAlgHom
  have : IsGalois K ↥(IntermediateField.extendScalars hKM) :=
    IntermediateField.isGalois_extendScalars hKM
  refine ⟨widmerGammaSub_eq_widmerGamma hKM, ?_⟩
  have hgt1 : 1 < widmerGammaAux M K := by
    rw [widmerGammaAux_eq_discr_div_of_le hKM]
    have hdiscr_K : discr K = 1 := by
      rw [discr_eq_discr_of_algEquiv K (IntermediateField.botEquiv ℚ _)]
      exact Rat.numberField_discr
    have hdiscr_M : discr M = discr (CyclotomicField 4 ℚ) :=
      discr_eq_discr_of_algEquiv M IntermediateField.topEquiv
    have hdeg : finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
      rw [IsCyclotomicExtension.finrank (CyclotomicField 4 ℚ)
        (Polynomial.cyclotomic.irreducible_rat (n := 4) (by decide))]
      decide
    have hgt2 : (2 : ℝ) < |(discr M : ℝ)| := by
      rw [hdiscr_M]
      exact_mod_cast NumberField.abs_discr_gt_two (K := CyclotomicField 4 ℚ) (by omega)
    have hexp_pos : (0 : ℝ) <
        1 / ((finrank ℚ M * finrank K ↥(IntermediateField.extendScalars hKM) : ℕ) : ℝ) := by
      have hp : 0 < finrank ℚ M * finrank K ↥(IntermediateField.extendScalars hKM) :=
        mul_pos finrank_pos finrank_pos
      positivity
    rw [hdiscr_K]; simp only [Int.cast_one, abs_one, Real.one_rpow, div_one]
    exact Real.one_lt_rpow (by linarith) hexp_pos
  exact hgt1.trans_le (le_widmerGamma le_rfl)

end Papers.arxiv_2401_03730
