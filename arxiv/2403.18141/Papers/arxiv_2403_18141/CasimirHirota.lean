module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lazag, "The 2D Toda lattice
   hierarchy for multiplicative statistics of Schur measures", arXiv:2403.18141 (v3),
   https://arxiv.org/abs/2403.18141. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18141.BosonFermion
public import TauCeti.Analysis.Complex.Laurent.Basic

import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Casimir Tensor Commutation and Bilinear Hirota Equations (`prop:schurtau`)

This module formalizes the fermionic Casimir commutation predicate `CommutesTensorCasimir` for
$\Psi = \sum_{k \in \mathbb{Z}'} \psi_k \otimes \psi_k^*$ tested on semi-infinite wedge basis
states, its extension `commutesTensorCasimir_ext` to states satisfying `HasExpEnergyDecay`, and
Proposition 4.2 (`tildeTauFn_prop_schurtau`, `eq:hirotagene`) establishing the bilinear Hirota
equations for $\tilde{\tau}_n(t, t'; A)$ from Pierre Lazag's *The 2D Toda lattice hierarchy for
multiplicative statistics of Schur measures* (`arXiv:2403.18141v3`, Section 4.3).

## Main declarations

* `Papers.«arxiv-2403.18141».CommutesTensorCasimir`,
  `Papers.«arxiv-2403.18141».summable_commutesTensorCasimir_left`,
  `Papers.«arxiv-2403.18141».summable_commutesTensorCasimir_right`,
  `Papers.«arxiv-2403.18141».commutesTensorCasimir_ext`: Casimir commutation predicate and
  extension to states with `HasExpEnergyDecay`.
* `Papers.«arxiv-2403.18141».hirotaGenLHS`, `Papers.«arxiv-2403.18141».hirotaGenRHS`,
  `Papers.«arxiv-2403.18141».tildeTauFn_prop_schurtau`: generating symbols and Proposition 4.2
  (bilinear Hirota equations for $\tilde{\tau}_n$).

## Source correspondence

* Section 4.3, Proposition 4.2 (`2D_Toda_mult._schur._main_1_.tex` lines 524--584):
  `CommutesTensorCasimir` (`eq:defPsi`), `hirotaGenLHS`, `hirotaGenRHS`,
  `tildeTauFn_prop_schurtau` (`eq:hirotagene`).

## Source notes

* Section 4.3 (`arXiv:2403.18141v3`, `2D_Toda_mult._schur._main_1_.tex:539, 581`,
  `eq:hirotagene`) prints $t \pm s'$ on the right-hand side instead of $t' \pm s'$
  (`hirotaGenRHS`).
-/

public section

namespace Papers.arxiv_2403_18141

open Complex Filter Finset Topology
open scoped ENNReal NNReal InnerProductSpace lp

/-! ### 0. Internal energy, Fock-pairing, and half-integer cardinality bounds -/

private def halfIntEquiv : HalfInt ≃ ℤ :=
  ⟨HalfInt.toInt, fun n ↦ ⟨n⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma norm_wedgeBasis (S : LaurentSeries.MayaState) : ‖wedgeBasis S‖ = 1 := by
  rw [wedgeBasis_def, lp.norm_single (by norm_num) S 1, norm_one]

private lemma fp_add_l (u₁ u₂ v : WedgeHilbert) :
    fockPairing (u₁ + u₂) v = fockPairing u₁ v + fockPairing u₂ v := by
  have h (w : WedgeHilbert) : Summable fun S ↦ w S * v S :=
    .of_norm (summable_norm_mul_of_wedgeHilbert w v)
  rw [fockPairing_def, fockPairing_def, fockPairing_def, ← (h u₁).tsum_add (h u₂)]
  exact tsum_congr fun _ ↦ add_mul _ _ _

private lemma fp_smul_l (a : ℂ) (u v : WedgeHilbert) :
    fockPairing (a • u) v = a * fockPairing u v := by
  rw [fockPairing_def, fockPairing_def, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by simp [mul_assoc]

private lemma fp_smul_r (a : ℂ) (u v : WedgeHilbert) :
    fockPairing u (a • v) = a * fockPairing u v := by
  rw [fockPairing_comm, fp_smul_l, fockPairing_comm]

private noncomputable def fpRightCLM (v : WedgeHilbert) : WedgeHilbert →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ fockPairing u v, map_add' := fun u₁ u₂ ↦ fp_add_l u₁ u₂ v,
      map_smul' := fun c u ↦ fp_smul_l c u v }
    ‖v‖ fun u ↦ by rw [mul_comm]; exact norm_fockPairing_le u v

private lemma fpRightCLM_apply (v u : WedgeHilbert) : fpRightCLM v u = fockPairing u v := rfl

private lemma fockPairing_psiStarCLM_left (k : HalfInt) (u v : WedgeHilbert) :
    fockPairing (psiStarCLM k u) v = fockPairing u (psiCLM k v) := by
  rw [fockPairing_comm, ← fockPairing_psiCLM_left, fockPairing_comm]

private lemma halfInt_neg_ge {S : LaurentSeries.MayaState} {m : ℤ} (hm : m ∈ S.neg) :
    (1 / 2 : ℝ) ≤ (halfIntToSite.symm m).toReal := by
  rw [HalfInt.toReal_def, halfIntToSite_symm_apply]
  have : (m : ℝ) ≤ -1 := by exact_mod_cast (by have := S.neg_lt m hm; omega : m ≤ -1)
  push_cast; linarith

private lemma halfInt_hole_ge {S : LaurentSeries.MayaState} {m : ℤ} (hm : m ∈ S.holes) :
    (1 / 2 : ℝ) ≤ -(halfIntToSite.symm m).toReal := by
  rw [HalfInt.toReal_def, halfIntToSite_symm_apply]
  have : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast S.holes_nonneg m hm
  push_cast; linarith

private lemma card_mayaPosFinset_le_energy (S : LaurentSeries.MayaState) :
    ((mayaPosFinset S).card : ℝ) ≤ 2 * mayaEnergy S := by
  have hmap : mayaPosFinset S =
      S.neg.map ⟨halfIntToSite.symm, halfIntToSite.symm.injective⟩ := by
    ext k; simp only [mem_mayaPosFinset_iff, Finset.mem_map, Function.Embedding.coeFn_mk,
      mayaMem_iff, HalfInt.isPos_iff]
    refine ⟨fun ⟨hk, h⟩ ↦ h.elim (fun h1 ↦ ⟨_, h1.2, halfIntToSite.symm_apply_apply k⟩)
      (fun h2 ↦ absurd hk h2.1), fun ⟨m, hm, hmk⟩ ↦ ?_⟩
    subst hmk; have hm0 : 0 ≤ (halfIntToSite.symm m).toInt := by
      rw [← HalfInt.isPos_iff, halfIntToSite_symm_isPos_iff]; exact S.neg_lt m hm
    exact ⟨hm0, Or.inl ⟨hm0, by simpa using hm⟩⟩
  rw [hmap, Finset.card_map, mayaEnergy_def]
  have h1 : (S.neg.card : ℝ) * (1 / 2) ≤ ∑ m ∈ S.neg, (halfIntToSite.symm m).toReal := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun _ hm ↦ halfInt_neg_ge hm
  have h2 : 0 ≤ ∑ m ∈ S.holes, -(halfIntToSite.symm m).toReal :=
    Finset.sum_nonneg fun _ hm ↦ by linarith [halfInt_hole_ge hm]
  linarith

private lemma card_mayaHoleFinset_le_energy (S : LaurentSeries.MayaState) :
    ((mayaHoleFinset S).card : ℝ) ≤ 2 * mayaEnergy S := by
  have hmap : mayaHoleFinset S =
      S.holes.map ⟨halfIntToSite.symm, halfIntToSite.symm.injective⟩ := by
    ext k; simp only [mem_mayaHoleFinset_iff, Finset.mem_map, Function.Embedding.coeFn_mk,
      mayaMem_eq_false_iff, HalfInt.isPos_iff]
    refine ⟨fun ⟨hk, h⟩ ↦ h.elim (fun h1 ↦ absurd h1.1 hk)
      (fun h2 ↦ ⟨_, h2.2, halfIntToSite.symm_apply_apply k⟩), fun ⟨m, hm, hmk⟩ ↦ ?_⟩
    subst hmk; have hm0 : ¬0 ≤ (halfIntToSite.symm m).toInt := by
      rw [← HalfInt.isPos_iff, halfIntToSite_symm_isPos_iff]
      have := S.holes_nonneg m hm; omega
    exact ⟨hm0, Or.inr ⟨hm0, by simpa using hm⟩⟩
  rw [hmap, Finset.card_map, mayaEnergy_def]
  have h1 : (S.holes.card : ℝ) * (1 / 2) ≤ ∑ m ∈ S.holes, -(halfIntToSite.symm m).toReal := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun _ hm ↦ halfInt_hole_ge hm
  have h2 : 0 ≤ ∑ m ∈ S.neg, (halfIntToSite.symm m).toReal :=
    Finset.sum_nonneg fun _ hm ↦ by linarith [halfInt_neg_ge hm]
  linarith

private lemma summable_norm_mul_energy_of_decay {u : WedgeHilbert} {ρ : ℝ}
    (hu : HasExpEnergyDecay u ρ) :
    Summable fun S : LaurentSeries.MayaState ↦ ‖u S‖ * (1 + mayaEnergy S) := by
  obtain ⟨hρ1, hu_sum⟩ := (hasExpEnergyDecay_iff u ρ).mp hu
  have hlog : 0 < Real.log ρ := Real.log_pos hρ1
  refine (hu_sum.mul_left (1 + (Real.log ρ)⁻¹)).of_nonneg_of_le
    (fun S ↦ mul_nonneg (norm_nonneg _) (by linarith [mayaEnergy_nonneg S])) fun S ↦ ?_
  have h1 : (1 : ℝ) ≤ ρ ^ (mayaEnergy S) := Real.one_le_rpow hρ1.le (mayaEnergy_nonneg S)
  have h2 : mayaEnergy S ≤ (Real.log ρ)⁻¹ * ρ ^ (mayaEnergy S) := by
    have hexp := Real.add_one_le_exp (Real.log ρ * mayaEnergy S)
    rw [← Real.rpow_def_of_pos (by linarith)] at hexp
    rw [inv_mul_eq_div, le_div_iff₀ hlog]; linarith
  calc ‖u S‖ * (1 + mayaEnergy S)
      ≤ ‖u S‖ * (ρ ^ (mayaEnergy S) + (Real.log ρ)⁻¹ * ρ ^ (mayaEnergy S)) := by gcongr
    _ = (1 + (Real.log ρ)⁻¹) * (‖u S‖ * ρ ^ (mayaEnergy S)) := by ring

/-! ### 1. Casimir commutation predicate and extension to exponential-decay states -/

/-- Casimir commutation predicate $(A \otimes A)\Psi = \Psi(A \otimes A)$ for
$\Psi = \sum_{k \in \mathbb{Z}'} \psi_k \otimes \psi_k^*$ tested against basis states. -/
def CommutesTensorCasimir (A : WedgeHilbert →L[ℂ] WedgeHilbert) : Prop :=
  ∀ S₁ S₂ T₁ T₂ : LaurentSeries.MayaState,
    (∑' k : HalfInt,
        fockPairing (A (psiCLM k (wedgeBasis S₁))) (wedgeBasis T₁) *
          fockPairing (A (psiStarCLM k (wedgeBasis S₂))) (wedgeBasis T₂)) =
      ∑' k : HalfInt,
        fockPairing (psiCLM k (A (wedgeBasis S₁))) (wedgeBasis T₁) *
          fockPairing (psiStarCLM k (A (wedgeBasis S₂))) (wedgeBasis T₂)

/-- Definitional expansion of `CommutesTensorCasimir`. -/
lemma commutesTensorCasimir_def (A : WedgeHilbert →L[ℂ] WedgeHilbert) :
    CommutesTensorCasimir A =
      (∀ S₁ S₂ T₁ T₂ : LaurentSeries.MayaState,
        (∑' k : HalfInt,
            fockPairing (A (psiCLM k (wedgeBasis S₁))) (wedgeBasis T₁) *
              fockPairing (A (psiStarCLM k (wedgeBasis S₂))) (wedgeBasis T₂)) =
          ∑' k : HalfInt,
            fockPairing (psiCLM k (A (wedgeBasis S₁))) (wedgeBasis T₁) *
              fockPairing (psiStarCLM k (A (wedgeBasis S₂))) (wedgeBasis T₂)) := by rfl

/-- Characterization of `CommutesTensorCasimir`. -/
@[grind =]
theorem commutesTensorCasimir_iff (A : WedgeHilbert →L[ℂ] WedgeHilbert) :
    CommutesTensorCasimir A ↔
      ∀ S₁ S₂ T₁ T₂ : LaurentSeries.MayaState,
        (∑' k : HalfInt,
            fockPairing (A (psiCLM k (wedgeBasis S₁))) (wedgeBasis T₁) *
              fockPairing (A (psiStarCLM k (wedgeBasis S₂))) (wedgeBasis T₂)) =
          ∑' k : HalfInt,
            fockPairing (psiCLM k (A (wedgeBasis S₁))) (wedgeBasis T₁) *
              fockPairing (psiStarCLM k (A (wedgeBasis S₂))) (wedgeBasis T₂) :=
  Iff.rfl

private lemma hasSum_wedgeBasis_of_decay {u : WedgeHilbert} {ρ : ℝ}
    (hu : HasExpEnergyDecay u ρ) :
    Summable (fun S : LaurentSeries.MayaState ↦ ‖u S‖) ∧
      HasSum (fun S : LaurentSeries.MayaState ↦ u S • wedgeBasis S) u := by
  have hnorm : Summable fun S : LaurentSeries.MayaState ↦ ‖u S‖ :=
    (summable_norm_mul_energy_of_decay hu).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun S ↦ le_mul_of_one_le_right (norm_nonneg _) (by linarith [mayaEnergy_nonneg S])
  have hs : Summable fun S : LaurentSeries.MayaState ↦ u S • wedgeBasis S :=
    .of_norm (hnorm.congr fun S ↦ by rw [norm_smul, norm_wedgeBasis, mul_one])
  have heq : (∑' S : LaurentSeries.MayaState, u S • wedgeBasis S) = u := by
    ext T
    have hfp := (hs.hasSum.map (fpRightCLM (wedgeBasis T))
      (fpRightCLM (wedgeBasis T)).continuous).tsum_eq
    rw [← fockPairing_wedgeBasis_right _ T, ← fpRightCLM_apply, ← hfp]
    refine (tsum_eq_single T fun S hST ↦ ?_).trans ?_
    · dsimp only [Function.comp_apply]
      rw [fpRightCLM_apply, fp_smul_l, fockPairing_wedgeBasis_right, wedgeBasis_apply,
        ite_eq_right (fun h ↦ hST h.symm), mul_zero]
    · dsimp only [Function.comp_apply]
      rw [fpRightCLM_apply, fp_smul_l, fockPairing_wedgeBasis_right, wedgeBasis_apply,
        ite_eq_left rfl, mul_one]
  have hsum := hs.hasSum; rw [heq] at hsum; exact ⟨hnorm, hsum⟩

private lemma fockPairing_clm_eq_tsum (B : WedgeHilbert →L[ℂ] WedgeHilbert)
    {u v : WedgeHilbert} {ρ₁ ρ₂ : ℝ} (hu : HasExpEnergyDecay u ρ₁)
    (hv : HasExpEnergyDecay v ρ₂) :
    Summable (fun p : LaurentSeries.MayaState × LaurentSeries.MayaState ↦
      ‖u p.1 * v p.2 * fockPairing (B (wedgeBasis p.1)) (wedgeBasis p.2)‖) ∧
    fockPairing (B u) v = ∑' p : LaurentSeries.MayaState × LaurentSeries.MayaState,
      u p.1 * v p.2 * fockPairing (B (wedgeBasis p.1)) (wedgeBasis p.2) := by
  obtain ⟨hu_n, hu_s⟩ := hasSum_wedgeBasis_of_decay hu
  obtain ⟨hv_n, _⟩ := hasSum_wedgeBasis_of_decay hv
  have hnorm : Summable fun p : LaurentSeries.MayaState × LaurentSeries.MayaState ↦
      ‖u p.1 * v p.2 * fockPairing (B (wedgeBasis p.1)) (wedgeBasis p.2)‖ := by
    refine ((hu_n.mul_of_nonneg hv_n (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)).mul_right ‖B‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hfp : ‖fockPairing (B (wedgeBasis p.1)) (wedgeBasis p.2)‖ ≤ ‖B‖ :=
      (norm_fockPairing_le _ _).trans <| by
        simpa [norm_wedgeBasis] using
          mul_le_mul_of_nonneg_right (B.le_opNorm (wedgeBasis p.1)) (norm_nonneg (wedgeBasis p.2))
    rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_left hfp (by positivity)
  refine ⟨hnorm, ?_⟩
  have h1 : fockPairing (B u) v = ∑' S, u S * fockPairing (B (wedgeBasis S)) v := by
    have hfp := (hu_s.map ((fpRightCLM v).comp B) ((fpRightCLM v).comp B).continuous).tsum_eq
    rw [← fpRightCLM_apply v (B u), ← ContinuousLinearMap.comp_apply (fpRightCLM v) B u, ← hfp]
    exact tsum_congr fun S ↦ by
      dsimp only [Function.comp_apply]
      rw [ContinuousLinearMap.comp_apply, map_smul, fpRightCLM_apply, fp_smul_l]
  have hp : Summable fun p : LaurentSeries.MayaState × LaurentSeries.MayaState ↦
      u p.1 * v p.2 * fockPairing (B (wedgeBasis p.1)) (wedgeBasis p.2) := .of_norm hnorm
  rw [hp.tsum_prod' (fun S ↦ hp.comp_injective (Prod.mk_right_injective S)), h1]
  refine tsum_congr fun S ↦ ?_; rw [fockPairing_def, ← tsum_mul_left]
  exact tsum_congr fun T ↦ by rw [fockPairing_wedgeBasis_right]; ring

private lemma summable_halfInt_ind_bound {ι : Type*}
    (f₁ f₂ : ι → LaurentSeries.MayaState) {w : ι → ℝ} (hw0 : ∀ p, 0 ≤ w p)
    (hw1 : Summable fun p ↦ w p * mayaEnergy (f₁ p))
    (hw2 : Summable fun p ↦ w p * mayaEnergy (f₂ p)) :
    Summable fun q : HalfInt × ι ↦
      w q.2 * ((if q.1 ∈ mayaPosFinset (f₁ q.2) then (1 : ℝ) else 0) +
        if q.1 ∈ mayaHoleFinset (f₂ q.2) then 1 else 0) := by
  let G (k : HalfInt) (p : ι) : ℝ :=
    w p * ((if k ∈ mayaPosFinset (f₁ p) then 1 else 0) +
      if k ∈ mayaHoleFinset (f₂ p) then 1 else 0)
  have hG0 (p : ι) (k : HalfInt) : 0 ≤ G k p :=
    mul_nonneg (hw0 p) (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
  have hsupp (p : ι) {k : HalfInt} (hk : k ∉ mayaPosFinset (f₁ p) ∪ mayaHoleFinset (f₂ p)) :
      G k p = 0 := by
    rw [Finset.mem_union, not_or] at hk
    simp only [G, ite_eq_right hk.1, ite_eq_right hk.2, add_zero, mul_zero]
  have hcol_le (p : ι) :
      (∑' k : HalfInt, G k p) ≤ w p * (2 * mayaEnergy (f₁ p) + 2 * mayaEnergy (f₂ p)) := by
    rw [tsum_eq_sum (s := mayaPosFinset (f₁ p) ∪ mayaHoleFinset (f₂ p)) (fun k hk ↦ hsupp p hk)]
    simp_rw [G, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : (∑ k ∈ mayaPosFinset (f₁ p) ∪ mayaHoleFinset (f₂ p),
        if k ∈ mayaPosFinset (f₁ p) then (1 : ℝ) else 0) = ((mayaPosFinset (f₁ p)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr Finset.subset_union_left, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : (∑ k ∈ mayaPosFinset (f₁ p) ∪ mayaHoleFinset (f₂ p),
        if k ∈ mayaHoleFinset (f₂ p) then (1 : ℝ) else 0) = ((mayaHoleFinset (f₂ p)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr Finset.subset_union_right, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (card_mayaPosFinset_le_energy (f₁ p)) (card_mayaHoleFinset_le_energy (f₂ p)))
      (hw0 p)
  have hcol : Summable fun p ↦ ∑' k : HalfInt, G k p :=
    (((hw1.mul_left 2).add (hw2.mul_left 2)).congr fun p ↦ by ring).of_nonneg_of_le
      (fun p ↦ tsum_nonneg (hG0 p)) hcol_le
  exact ((Equiv.prodComm HalfInt ι).summable_iff (f := fun q ↦ G q.2 q.1)).mpr
    ((summable_prod_of_nonneg fun q ↦ hG0 q.1 q.2).mpr
      ⟨fun p ↦ summable_of_ne_finset_zero (fun _ hk ↦ hsupp p hk), hcol⟩)

private lemma psi_pair_norm_bound (B : WedgeHilbert →L[ℂ] WedgeHilbert) {C_B : ℝ}
    (hCB : 0 ≤ C_B) (hB : ∀ x, ‖B x‖ ≤ C_B * ‖x‖) (k : HalfInt)
    (S₁ S₂ : LaurentSeries.MayaState) (v₁ v₂ : WedgeHilbert) :
    ‖fockPairing (B (psiCLM k (wedgeBasis S₁))) v₁‖ *
        ‖fockPairing (B (psiStarCLM k (wedgeBasis S₂))) v₂‖ ≤
      (C_B ^ 2 * ‖v₁‖ * ‖v₂‖) *
        ((if k ∈ mayaPosFinset S₂ then (1 : ℝ) else 0) +
          if k ∈ mayaHoleFinset S₁ then 1 else 0) := by
  have hb₁ : ‖fockPairing (B (psiCLM k (wedgeBasis S₁))) v₁‖ ≤
      C_B * ‖v₁‖ * (if mayaMem S₁ k = false then (1 : ℝ) else 0) := by
    by_cases hm : mayaMem S₁ k = false
    · rw [ite_eq_left hm, mul_one]
      have hψ : ‖psiCLM k (wedgeBasis S₁)‖ ≤ 1 := by
        rw [psiCLM_wedgeBasis, ite_eq_left hm, norm_smul, norm_pow, norm_neg, norm_one, one_pow,
          one_mul, norm_wedgeBasis]
      exact (norm_fockPairing_le _ v₁).trans (mul_le_mul_of_nonneg_right
        ((hB _).trans ((mul_le_mul_of_nonneg_left hψ hCB).trans_eq (mul_one C_B)))
        (norm_nonneg _))
    · rw [psiCLM_wedgeBasis, ite_eq_right hm, ite_eq_right hm, map_zero, fockPairing_def]
      simp
  have hb₂ : ‖fockPairing (B (psiStarCLM k (wedgeBasis S₂))) v₂‖ ≤
      C_B * ‖v₂‖ * (if mayaMem S₂ k = true then (1 : ℝ) else 0) := by
    by_cases hm : mayaMem S₂ k = true
    · rw [ite_eq_left hm, mul_one]
      have hψ : ‖psiStarCLM k (wedgeBasis S₂)‖ ≤ 1 := by
        rw [psiStarCLM_wedgeBasis, ite_eq_left hm, norm_smul, norm_pow, norm_neg, norm_one, one_pow,
          one_mul, norm_wedgeBasis]
      exact (norm_fockPairing_le _ v₂).trans (mul_le_mul_of_nonneg_right
        ((hB _).trans ((mul_le_mul_of_nonneg_left hψ hCB).trans_eq (mul_one C_B)))
        (norm_nonneg _))
    · rw [psiStarCLM_wedgeBasis, ite_eq_right hm, ite_eq_right hm, map_zero, fockPairing_def]
      simp
  have hcomb : (if mayaMem S₂ k = true then (1 : ℝ) else 0) *
      (if mayaMem S₁ k = false then (1 : ℝ) else 0) ≤
      (if k ∈ mayaPosFinset S₂ then (1 : ℝ) else 0) +
        if k ∈ mayaHoleFinset S₁ then 1 else 0 := by
    by_cases hk : k.isPos <;> split_ifs with h2 h1 hp hh <;>
      simp_all [mem_mayaPosFinset_iff, mem_mayaHoleFinset_iff]
  calc ‖fockPairing (B (psiCLM k (wedgeBasis S₁))) v₁‖ *
          ‖fockPairing (B (psiStarCLM k (wedgeBasis S₂))) v₂‖
      ≤ (C_B * ‖v₁‖ * if mayaMem S₁ k = false then (1 : ℝ) else 0) *
          (C_B * ‖v₂‖ * if mayaMem S₂ k = true then 1 else 0) := by gcongr
    _ = (C_B ^ 2 * ‖v₁‖ * ‖v₂‖) *
          ((if mayaMem S₂ k = true then (1 : ℝ) else 0) *
            (if mayaMem S₁ k = false then (1 : ℝ) else 0)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcomb (by positivity)

private lemma commutesTensorCasimir_aux (A : WedgeHilbert →L[ℂ] WedgeHilbert)
    {u₁ u₂ v₁ v₂ : WedgeHilbert} {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (hu₁ : HasExpEnergyDecay u₁ ρ₁) (hu₂ : HasExpEnergyDecay u₂ ρ₂)
    (hv₁ : HasExpEnergyDecay v₁ ρ₃) (hv₂ : HasExpEnergyDecay v₂ ρ₄) :
    let P := (LaurentSeries.MayaState × LaurentSeries.MayaState) ×
      (LaurentSeries.MayaState × LaurentSeries.MayaState)
    let FL : HalfInt × P → ℂ := fun q ↦
      (u₁ q.2.1.1 * v₁ q.2.1.2 * (u₂ q.2.2.1 * v₂ q.2.2.2)) *
        (fockPairing (A (psiCLM q.1 (wedgeBasis q.2.1.1))) (wedgeBasis q.2.1.2) *
          fockPairing (A (psiStarCLM q.1 (wedgeBasis q.2.2.1))) (wedgeBasis q.2.2.2))
    let FR : HalfInt × P → ℂ := fun q ↦
      (u₁ q.2.1.1 * v₁ q.2.1.2 * (u₂ q.2.2.1 * v₂ q.2.2.2)) *
        (fockPairing (psiCLM q.1 (A (wedgeBasis q.2.1.1))) (wedgeBasis q.2.1.2) *
          fockPairing (psiStarCLM q.1 (A (wedgeBasis q.2.2.1))) (wedgeBasis q.2.2.2))
    Summable FL ∧ Summable FR ∧
      (∀ k, fockPairing (A (psiCLM k u₁)) v₁ * fockPairing (A (psiStarCLM k u₂)) v₂ =
        ∑' p : P, FL (k, p)) ∧
      (∀ k, fockPairing (psiCLM k (A u₁)) v₁ * fockPairing (psiStarCLM k (A u₂)) v₂ =
        ∑' p : P, FR (k, p)) := by
  intro P FL FR
  obtain ⟨hu₁_n, _⟩ := hasSum_wedgeBasis_of_decay hu₁
  obtain ⟨hu₂_n, _⟩ := hasSum_wedgeBasis_of_decay hu₂
  obtain ⟨hv₁_n, _⟩ := hasSum_wedgeBasis_of_decay hv₁
  obtain ⟨hv₂_n, _⟩ := hasSum_wedgeBasis_of_decay hv₂
  have hE0 (u : WedgeHilbert) (S : LaurentSeries.MayaState) :
      0 ≤ ‖u S‖ * (1 + mayaEnergy S) :=
    mul_nonneg (norm_nonneg _) (by linarith [mayaEnergy_nonneg S])
  let wn : P → ℝ := fun p ↦ ‖A‖ ^ 2 * (‖u₁ p.1.1‖ * ‖v₁ p.1.2‖ * (‖u₂ p.2.1‖ * ‖v₂ p.2.2‖))
  have hwn0 (p : P) : 0 ≤ wn p := by dsimp [wn]; positivity
  have h4 {a b c d : LaurentSeries.MayaState → ℝ}
      (ha : Summable a) (hb : Summable b) (hc : Summable c) (hd : Summable d)
      (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) (hc0 : ∀ x, 0 ≤ c x) (hd0 : ∀ x, 0 ≤ d x) :
      Summable fun p : P ↦ ‖A‖ ^ 2 * (a p.1.1 * b p.1.2 * (c p.2.1 * d p.2.2)) :=
    ((ha.mul_of_nonneg hb ha0 hb0).mul_of_nonneg (hc.mul_of_nonneg hd hc0 hd0)
      (fun _ ↦ mul_nonneg (ha0 _) (hb0 _)) (fun _ ↦ mul_nonneg (hc0 _) (hd0 _))).mul_left _
  have hmE₁ : Summable fun p : P ↦ wn p * mayaEnergy p.1.1 := by
    refine (h4 (summable_norm_mul_energy_of_decay hu₁) hv₁_n hu₂_n hv₂_n (hE0 u₁)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_nonneg_of_le
      (fun p ↦ mul_nonneg (hwn0 p) (mayaEnergy_nonneg _)) fun p ↦ ?_
    have := le_add_of_nonneg_left (zero_le_one' ℝ) (a := mayaEnergy p.1.1); dsimp only [wn]
    calc ‖A‖ ^ 2 * (‖u₁ p.1.1‖ * ‖v₁ p.1.2‖ * (‖u₂ p.2.1‖ * ‖v₂ p.2.2‖)) * mayaEnergy p.1.1
        = ‖A‖ ^ 2 * (‖u₁ p.1.1‖ * mayaEnergy p.1.1 * ‖v₁ p.1.2‖ *
            (‖u₂ p.2.1‖ * ‖v₂ p.2.2‖)) := by ring
      _ ≤ _ := by gcongr
  have hmE₂ : Summable fun p : P ↦ wn p * mayaEnergy p.2.1 := by
    refine (h4 hu₁_n hv₁_n (summable_norm_mul_energy_of_decay hu₂) hv₂_n (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _) (hE0 u₂) (fun _ ↦ norm_nonneg _)).of_nonneg_of_le
      (fun p ↦ mul_nonneg (hwn0 p) (mayaEnergy_nonneg _)) fun p ↦ ?_
    have := le_add_of_nonneg_left (zero_le_one' ℝ) (a := mayaEnergy p.2.1); dsimp only [wn]
    calc ‖A‖ ^ 2 * (‖u₁ p.1.1‖ * ‖v₁ p.1.2‖ * (‖u₂ p.2.1‖ * ‖v₂ p.2.2‖)) * mayaEnergy p.2.1
        = ‖A‖ ^ 2 * (‖u₁ p.1.1‖ * ‖v₁ p.1.2‖ *
            (‖u₂ p.2.1‖ * mayaEnergy p.2.1 * ‖v₂ p.2.2‖)) := by ring
      _ ≤ _ := by gcongr
  have hmT₁ : Summable fun p : P ↦ wn p * mayaEnergy p.1.2 := by
    refine (h4 hu₁_n (summable_norm_mul_energy_of_decay hv₁) hu₂_n hv₂_n (fun _ ↦ norm_nonneg _)
      (hE0 v₁) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_nonneg_of_le
      (fun p ↦ mul_nonneg (hwn0 p) (mayaEnergy_nonneg _)) fun p ↦ ?_
    have := le_add_of_nonneg_left (zero_le_one' ℝ) (a := mayaEnergy p.1.2); dsimp only [wn]
    calc ‖A‖ ^ 2 * (‖u₁ p.1.1‖ * ‖v₁ p.1.2‖ * (‖u₂ p.2.1‖ * ‖v₂ p.2.2‖)) * mayaEnergy p.1.2
        = ‖A‖ ^ 2 * (‖u₁ p.1.1‖ * (‖v₁ p.1.2‖ * mayaEnergy p.1.2) *
            (‖u₂ p.2.1‖ * ‖v₂ p.2.2‖)) := by ring
      _ ≤ _ := by gcongr
  have hmT₂ : Summable fun p : P ↦ wn p * mayaEnergy p.2.2 := by
    refine (h4 hu₁_n hv₁_n hu₂_n (summable_norm_mul_energy_of_decay hv₂) (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (hE0 v₂)).of_nonneg_of_le
      (fun p ↦ mul_nonneg (hwn0 p) (mayaEnergy_nonneg _)) fun p ↦ ?_
    have := le_add_of_nonneg_left (zero_le_one' ℝ) (a := mayaEnergy p.2.2); dsimp only [wn]
    calc ‖A‖ ^ 2 * (‖u₁ p.1.1‖ * ‖v₁ p.1.2‖ * (‖u₂ p.2.1‖ * ‖v₂ p.2.2‖)) * mayaEnergy p.2.2
        = ‖A‖ ^ 2 * (‖u₁ p.1.1‖ * ‖v₁ p.1.2‖ *
            (‖u₂ p.2.1‖ * (‖v₂ p.2.2‖ * mayaEnergy p.2.2))) := by ring
      _ ≤ _ := by gcongr
  have hFL : Summable FL := by
    refine .of_norm ((summable_halfInt_ind_bound (fun p : P ↦ p.2.1) (fun p : P ↦ p.1.1) hwn0
      hmE₂ hmE₁).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun q ↦ ?_)
    dsimp only [FL]; simp only [norm_mul]
    have h1 := psi_pair_norm_bound A (norm_nonneg A) A.le_opNorm q.1 q.2.1.1 q.2.2.1
      (wedgeBasis q.2.1.2) (wedgeBasis q.2.2.2)
    rw [norm_wedgeBasis, norm_wedgeBasis, mul_one, mul_one] at h1
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    dsimp only [wn]; ring
  have hFR : Summable FR := by
    refine .of_norm ((summable_halfInt_ind_bound (fun p : P ↦ p.1.2) (fun p : P ↦ p.2.2) hwn0
      hmT₁ hmT₂).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun q ↦ ?_)
    dsimp only [FR]; simp only [norm_mul]
    have h1 := psi_pair_norm_bound (ContinuousLinearMap.id ℂ WedgeHilbert) zero_le_one
      (fun x ↦ by simp) q.1 q.2.2.2 q.2.1.2 (A (wedgeBasis q.2.2.1)) (A (wedgeBasis q.2.1.1))
    simp only [ContinuousLinearMap.id_apply, one_pow, one_mul] at h1
    have hle₁ : ‖A (wedgeBasis q.2.2.1)‖ ≤ ‖A‖ := by
      simpa [norm_wedgeBasis] using A.le_opNorm (wedgeBasis q.2.2.1)
    have hle₂ : ‖A (wedgeBasis q.2.1.1)‖ ≤ ‖A‖ := by
      simpa [norm_wedgeBasis] using A.le_opNorm (wedgeBasis q.2.1.1)
    have h2 : ‖fockPairing (psiCLM q.1 (A (wedgeBasis q.2.1.1))) (wedgeBasis q.2.1.2)‖ *
          ‖fockPairing (psiStarCLM q.1 (A (wedgeBasis q.2.2.1))) (wedgeBasis q.2.2.2)‖ ≤
        ‖A‖ ^ 2 * ((if q.1 ∈ mayaPosFinset q.2.1.2 then (1 : ℝ) else 0) +
          if q.1 ∈ mayaHoleFinset q.2.2.2 then 1 else 0) := by
      rw [fockPairing_psiCLM_left, fockPairing_psiStarCLM_left, fockPairing_comm (A _),
        fockPairing_comm (A _), mul_comm]
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [sq]; exact mul_le_mul hle₁ hle₂ (norm_nonneg _) (norm_nonneg A)
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    dsimp only [wn]; ring
  refine ⟨hFL, hFR, fun k ↦ ?_, fun k ↦ ?_⟩
  · have t1 := fockPairing_clm_eq_tsum (A.comp (psiCLM k)) hu₁ hv₁
    have t2 := fockPairing_clm_eq_tsum (A.comp (psiStarCLM k)) hu₂ hv₂
    rw [← ContinuousLinearMap.comp_apply A (psiCLM k),
      ← ContinuousLinearMap.comp_apply A (psiStarCLM k), t1.2, t2.2,
      tsum_mul_tsum_of_summable_norm t1.1 t2.1]
    exact tsum_congr fun p ↦ by dsimp only [FL]; simp only [ContinuousLinearMap.comp_apply]; ring
  · have t1 := fockPairing_clm_eq_tsum ((psiCLM k).comp A) hu₁ hv₁
    have t2 := fockPairing_clm_eq_tsum ((psiStarCLM k).comp A) hu₂ hv₂
    rw [← ContinuousLinearMap.comp_apply (psiCLM k) A,
      ← ContinuousLinearMap.comp_apply (psiStarCLM k) A, t1.2, t2.2,
      tsum_mul_tsum_of_summable_norm t1.1 t2.1]
    exact tsum_congr fun p ↦ by dsimp only [FR]; simp only [ContinuousLinearMap.comp_apply]; ring

/-- Summability of the left-hand Casimir series on states with exponential energy decay. -/
theorem summable_commutesTensorCasimir_left (A : WedgeHilbert →L[ℂ] WedgeHilbert)
    {u₁ u₂ v₁ v₂ : WedgeHilbert} {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (hu₁ : HasExpEnergyDecay u₁ ρ₁) (hu₂ : HasExpEnergyDecay u₂ ρ₂)
    (hv₁ : HasExpEnergyDecay v₁ ρ₃) (hv₂ : HasExpEnergyDecay v₂ ρ₄) :
    Summable fun k : HalfInt ↦
      fockPairing (A (psiCLM k u₁)) v₁ * fockPairing (A (psiStarCLM k u₂)) v₂ := by
  obtain ⟨hFL, _, hL, _⟩ := commutesTensorCasimir_aux A hu₁ hu₂ hv₁ hv₂
  exact (((Equiv.sigmaEquivProd HalfInt _).hasSum_iff.mpr hFL.hasSum).sigma fun k ↦
    (hL k).symm ▸ (hFL.comp_injective (Prod.mk_right_injective k)).hasSum).summable

/-- Summability of the right-hand Casimir series on states with exponential energy decay. -/
theorem summable_commutesTensorCasimir_right (A : WedgeHilbert →L[ℂ] WedgeHilbert)
    {u₁ u₂ v₁ v₂ : WedgeHilbert} {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (hu₁ : HasExpEnergyDecay u₁ ρ₁) (hu₂ : HasExpEnergyDecay u₂ ρ₂)
    (hv₁ : HasExpEnergyDecay v₁ ρ₃) (hv₂ : HasExpEnergyDecay v₂ ρ₄) :
    Summable fun k : HalfInt ↦
      fockPairing (psiCLM k (A u₁)) v₁ * fockPairing (psiStarCLM k (A u₂)) v₂ := by
  obtain ⟨_, hFR, _, hR⟩ := commutesTensorCasimir_aux A hu₁ hu₂ hv₁ hv₂
  exact (((Equiv.sigmaEquivProd HalfInt _).hasSum_iff.mpr hFR.hasSum).sigma fun k ↦
    (hR k).symm ▸ (hFR.comp_injective (Prod.mk_right_injective k)).hasSum).summable

/-- Extension of `CommutesTensorCasimir A` from basis vectors to arbitrary vectors with
exponential energy decay. -/
theorem commutesTensorCasimir_ext (A : WedgeHilbert →L[ℂ] WedgeHilbert)
    (hA : CommutesTensorCasimir A) {u₁ u₂ v₁ v₂ : WedgeHilbert} {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (hu₁ : HasExpEnergyDecay u₁ ρ₁) (hu₂ : HasExpEnergyDecay u₂ ρ₂)
    (hv₁ : HasExpEnergyDecay v₁ ρ₃) (hv₂ : HasExpEnergyDecay v₂ ρ₄) :
    (∑' k : HalfInt, fockPairing (A (psiCLM k u₁)) v₁ * fockPairing (A (psiStarCLM k u₂)) v₂) =
      ∑' k : HalfInt,
        fockPairing (psiCLM k (A u₁)) v₁ * fockPairing (psiStarCLM k (A u₂)) v₂ := by
  let P := (LaurentSeries.MayaState × LaurentSeries.MayaState) ×
    (LaurentSeries.MayaState × LaurentSeries.MayaState)
  let FL : HalfInt × P → ℂ := fun q ↦
    (u₁ q.2.1.1 * v₁ q.2.1.2 * (u₂ q.2.2.1 * v₂ q.2.2.2)) *
      (fockPairing (A (psiCLM q.1 (wedgeBasis q.2.1.1))) (wedgeBasis q.2.1.2) *
        fockPairing (A (psiStarCLM q.1 (wedgeBasis q.2.2.1))) (wedgeBasis q.2.2.2))
  let FR : HalfInt × P → ℂ := fun q ↦
    (u₁ q.2.1.1 * v₁ q.2.1.2 * (u₂ q.2.2.1 * v₂ q.2.2.2)) *
      (fockPairing (psiCLM q.1 (A (wedgeBasis q.2.1.1))) (wedgeBasis q.2.1.2) *
        fockPairing (psiStarCLM q.1 (A (wedgeBasis q.2.2.1))) (wedgeBasis q.2.2.2))
  obtain ⟨hFL, hFR, hL, hR⟩ := commutesTensorCasimir_aux A hu₁ hu₂ hv₁ hv₂
  have hL_sum : (∑' k : HalfInt,
      fockPairing (A (psiCLM k u₁)) v₁ * fockPairing (A (psiStarCLM k u₂)) v₂) = ∑' q, FL q :=
    (((Equiv.sigmaEquivProd HalfInt P).hasSum_iff.mpr hFL.hasSum).sigma fun k ↦
      (hL k).symm ▸ (hFL.comp_injective (Prod.mk_right_injective k)).hasSum).tsum_eq
  have hR_sum : (∑' k : HalfInt,
      fockPairing (psiCLM k (A u₁)) v₁ * fockPairing (psiStarCLM k (A u₂)) v₂) = ∑' q, FR q :=
    (((Equiv.sigmaEquivProd HalfInt P).hasSum_iff.mpr hFR.hasSum).sigma fun k ↦
      (hR k).symm ▸ (hFR.comp_injective (Prod.mk_right_injective k)).hasSum).tsum_eq
  have hFL_sw : Summable fun q : P × HalfInt ↦ FL (q.2, q.1) :=
    ((Equiv.prodComm P HalfInt).summable_iff (f := FL)).mpr hFL
  have hFR_sw : Summable fun q : P × HalfInt ↦ FR (q.2, q.1) :=
    ((Equiv.prodComm P HalfInt).summable_iff (f := FR)).mpr hFR
  rw [hL_sum, hR_sum, ← (Equiv.prodComm P HalfInt).tsum_eq FL,
    ← (Equiv.prodComm P HalfInt).tsum_eq FR]
  simp only [Equiv.prodComm_apply, Prod.swap]
  rw [hFL_sw.tsum_prod' (fun p ↦ hFL_sw.comp_injective (Prod.mk_right_injective p)),
    hFR_sw.tsum_prod' (fun p ↦ hFR_sw.comp_injective (Prod.mk_right_injective p))]
  exact tsum_congr fun p ↦ by
    dsimp only [FL, FR]; rw [tsum_mul_left, tsum_mul_left, hA p.1.1 p.2.1 p.1.2 p.2.2]

/-! ### 2. Generating functions and Proposition 4.2 (`prop:schurtau`, `eq:hirotagene`) -/

/-- Left-hand generating symbol in Proposition 4.2 (`eq:hirotagene`):
$\gamma(z^{-1}, -2s') \tilde{\tau}_{m+1}(t + s, t' + s' + \{z\}; A)
\tilde{\tau}_l(t - s, t' - s' - \{z\}; A)$. -/
noncomputable def hirotaGenLHS (t t' s s' : ParamSeq) (m l : ℤ)
    (A : WedgeHilbert →L[ℂ] WedgeHilbert) (z : ℂ) : ℂ :=
  gammaFn z⁻¹ (-((2 : ℂ) • s')) *
    tildeTauFn (m + 1) (t + s) (t' + s' + shiftUnit z) A *
    tildeTauFn l (t - s) (t' - s' - shiftUnit z) A

/-- Definitional expansion of `hirotaGenLHS`. -/
lemma hirotaGenLHS_def (t t' s s' : ParamSeq) (m l : ℤ)
    (A : WedgeHilbert →L[ℂ] WedgeHilbert) (z : ℂ) :
    hirotaGenLHS t t' s s' m l A z =
      gammaFn z⁻¹ (-((2 : ℂ) • s')) *
        tildeTauFn (m + 1) (t + s) (t' + s' + shiftUnit z) A *
        tildeTauFn l (t - s) (t' - s' - shiftUnit z) A := by rfl

/-- Right-hand generating symbol in Proposition 4.2 (`eq:hirotagene`, corrected $t' \pm s'$):
$\gamma(z^{-1}, 2s) \tilde{\tau}_m(t + s - \{z\}, t' + s'; A)
\tilde{\tau}_{l+1}(t - s + \{z\}, t' - s'; A)$. -/
noncomputable def hirotaGenRHS (t t' s s' : ParamSeq) (m l : ℤ)
    (A : WedgeHilbert →L[ℂ] WedgeHilbert) (z : ℂ) : ℂ :=
  gammaFn z⁻¹ ((2 : ℂ) • s) *
    tildeTauFn m (t + s - shiftUnit z) (t' + s') A *
    tildeTauFn (l + 1) (t - s + shiftUnit z) (t' - s') A

/-- Definitional expansion of `hirotaGenRHS`. -/
lemma hirotaGenRHS_def (t t' s s' : ParamSeq) (m l : ℤ)
    (A : WedgeHilbert →L[ℂ] WedgeHilbert) (z : ℂ) :
    hirotaGenRHS t t' s s' m l A z =
      gammaFn z⁻¹ ((2 : ℂ) • s) *
        tildeTauFn m (t + s - shiftUnit z) (t' + s') A *
        tildeTauFn (l + 1) (t - s + shiftUnit z) (t' - s') A := by rfl

private lemma summable_param_mul_zpow {p : ParamSeq} {R : ℝ} (hp : HasAnalyticRadius p R)
    {w : ℂ} (hw : ‖w‖ < R) : Summable fun n : ℕ+ ↦ p n * w ^ (n : ℕ) := by
  refine .of_norm ((summable_nat_mul_norm_pow_of_hasAnalyticRadius hp
    (norm_nonneg w) hw).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  rw [norm_mul, norm_pow]
  have hn1 : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  calc ‖p n‖ * ‖w‖ ^ (n : ℕ) = 1 * ‖p n‖ * ‖w‖ ^ (n : ℕ) := by ring
    _ ≤ (n : ℝ) * ‖p n‖ * ‖w‖ ^ (n : ℕ) := by gcongr

private lemma circleLaurentCoeff_zero_mul_tsum {f₁ f₂ : ℂ → ℂ} {b₁ b₂ : ℤ → ℂ} {r : ℝ}
    (hr0 : 0 < r) (hb₁ : Summable fun k : ℤ ↦ ‖b₁ k‖ * r ^ k)
    (hb₂ : Summable fun j : ℤ ↦ ‖b₂ j‖ * r ^ (-j))
    (hf₁ : ∀ z ∈ Metric.sphere (0 : ℂ) r, HasSum (fun k : ℤ ↦ z ^ k * b₁ k) (f₁ z))
    (hf₂ : ∀ z ∈ Metric.sphere (0 : ℂ) r, HasSum (fun j : ℤ ↦ z ^ (-j) * b₂ j) (f₂ z)) :
    TauCeti.circleLaurentCoeff (fun z ↦ f₁ z * f₂ z) 0 r 0 = ∑' k : ℤ, b₁ k * b₂ k := by
  let a : ℤ → ℂ := fun n ↦ ∑' k : ℤ, b₁ k * b₂ (k - n)
  have hpair : Summable fun p : ℤ × ℤ ↦ ‖b₁ p.1 * b₂ p.2‖ * r ^ (p.1 - p.2) :=
    (hb₁.mul_of_nonneg hb₂ (fun _ ↦ by positivity) (fun _ ↦ by positivity)).congr fun p ↦ by
      rw [norm_mul, zpow_sub₀ hr0.ne', zpow_neg]; ring
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun q ↦ (q.2, q.2 - q.1), fun p ↦ (p.1 - p.2, p.1),
      fun q ↦ Prod.ext (by ring) rfl, fun p ↦ Prod.ext rfl (by ring)⟩
  have he_app (q : ℤ × ℤ) : e q = (q.2, q.2 - q.1) := rfl
  have he : Summable fun q : ℤ × ℤ ↦ ‖b₁ q.2 * b₂ (q.2 - q.1)‖ * r ^ q.1 :=
    ((e.summable_iff (f := fun p : ℤ × ℤ ↦ ‖b₁ p.1 * b₂ p.2‖ * r ^ (p.1 - p.2))).mpr hpair).congr
      fun q ↦ by dsimp only [Function.comp_apply]; rw [he_app]; ring_nf
  have hprod_e := (summable_prod_of_nonneg fun q ↦ mul_nonneg (norm_nonneg _)
    (zpow_nonneg hr0.le _)).mp he
  have ha_norm : Summable fun n : ℤ ↦ ‖a n‖ * r ^ n := by
    refine hprod_e.2.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hrn_pos : 0 < r ^ n := zpow_pos hr0 _
    have hrow : Summable fun k : ℤ ↦ ‖b₁ k * b₂ (k - n)‖ :=
      ((hprod_e.1 n).mul_right (r ^ n)⁻¹).congr fun k ↦ by
        rw [mul_assoc, mul_inv_cancel₀ hrn_pos.ne', mul_one]
    exact (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hrow) hrn_pos.le).trans_eq
      tsum_mul_right.symm
  have hs : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      HasSum (fun n : ℤ ↦ (z - 0) ^ n • a n) (f₁ z * f₂ z) := by
    intro z hz; rw [Metric.mem_sphere, dist_zero_right] at hz
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ hr0).ne'
    have h1 : Summable fun k : ℤ ↦ ‖z ^ k * b₁ k‖ :=
      hb₁.congr fun k ↦ by rw [norm_mul, norm_zpow, hz, mul_comm]
    have h2 : Summable fun j : ℤ ↦ ‖z ^ (-j) * b₂ j‖ :=
      hb₂.congr fun j ↦ by rw [norm_mul, norm_zpow, hz, mul_comm]
    have hprod_z : Summable fun p : ℤ × ℤ ↦ (z ^ p.1 * b₁ p.1) * (z ^ (-p.2) * b₂ p.2) :=
      .of_norm (hpair.congr fun p ↦ by
        simp only [norm_mul, norm_zpow, hz, norm_inv, zpow_sub₀ hr0.ne', zpow_neg]; ring)
    have hsum_z : HasSum (fun p : ℤ × ℤ ↦ (z ^ p.1 * b₁ p.1) * (z ^ (-p.2) * b₂ p.2))
        (f₁ z * f₂ z) := by
      have hts := (tsum_mul_tsum_of_summable_norm h1 h2).symm
      rw [(hf₁ z (Metric.mem_sphere.mpr (by simpa using hz))).tsum_eq,
        (hf₂ z (Metric.mem_sphere.mpr (by simpa using hz))).tsum_eq] at hts
      exact hts ▸ hprod_z.hasSum
    have he_z : HasSum (fun q : ℤ × ℤ ↦
        (z ^ q.2 * b₁ q.2) * (z ^ (-(q.2 - q.1)) * b₂ (q.2 - q.1))) (f₁ z * f₂ z) :=
      e.hasSum_iff.mpr hsum_z
    refine (((Equiv.sigmaEquivProd ℤ ℤ).hasSum_iff.mpr he_z).sigma fun n ↦
      (he_z.summable.comp_injective (Prod.mk_right_injective n)).hasSum).congr_fun fun n ↦ ?_
    dsimp only [Function.comp_apply, Equiv.sigmaEquivProd_apply, a]
    rw [sub_zero, smul_eq_mul, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    have hzpow : z ^ k * z ^ (-(k - n)) = z ^ n := by rw [← zpow_add₀ hz_ne]; congr 1; omega
    calc z ^ n * (b₁ k * b₂ (k - n)) = (z ^ k * z ^ (-(k - n))) * (b₁ k * b₂ (k - n)) := by
          rw [hzpow]
      _ = (z ^ k * b₁ k) * (z ^ (-(k - n)) * b₂ (k - n)) := by ring
  exact (TauCeti.circleLaurentCoeff_eq_of_hasSum_sphere hr0 hs ha_norm 0).trans
    (tsum_congr fun k ↦ by simp only [sub_zero])

private lemma fp_tildePsi_sphere (B : WedgeHilbert →L[ℂ] WedgeHilbert) {u v : WedgeHilbert}
    {ρ r : ℝ} (hu : HasExpEnergyDecay u ρ) (hρr : ρ⁻¹ < r) (hr1 : r < 1) (hr0 : 0 < r) :
    (Summable fun k : ℤ ↦ ‖fockPairing (B (psiCLM ⟨k⟩ u)) v‖ * r ^ k) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) r,
        HasSum (fun k : ℤ ↦ z ^ k * fockPairing (B (psiCLM ⟨k⟩ u)) v)
          (fockPairing (B (tildePsiVec z u)) v)) := by
  have hrc : ‖(r : ℂ)‖ = r := Complex.norm_of_nonneg hr0.le
  refine ⟨?_, fun z hz ↦ ?_⟩
  · refine ((summable_norm_tildePsiVec (z := (r : ℂ)) hu (by rw [hrc]; exact hρr)
      (by rw [hrc]; exact hr1)).mul_left (‖B‖ * ‖v‖)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ ?_
    have hbd := (norm_fockPairing_le (B (psiCLM ⟨k⟩ u)) v).trans
      (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))
    calc ‖fockPairing (B (psiCLM ⟨k⟩ u)) v‖ * r ^ k
        ≤ (‖B‖ * ‖psiCLM ⟨k⟩ u‖ * ‖v‖) * r ^ k := by gcongr
      _ = (‖B‖ * ‖v‖) * ‖(r : ℂ) ^ k • psiCLM ⟨k⟩ u‖ := by
          rw [norm_smul, norm_zpow, hrc]; ring
  · rw [Metric.mem_sphere, dist_zero_right] at hz
    have hs := ((summable_tildePsiVec (z := z) hu (hz ▸ hρr) (hz ▸ hr1)).hasSum.map
      ((fpRightCLM v).comp B) ((fpRightCLM v).comp B).continuous)
    rw [← tildePsiVec_def] at hs
    refine hs.congr_fun fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [ContinuousLinearMap.comp_apply, map_smul, fpRightCLM_apply, fp_smul_l]

private lemma fp_tildePsiStar_sphere (B : WedgeHilbert →L[ℂ] WedgeHilbert) {u v : WedgeHilbert}
    {ρ r : ℝ} (hu : HasExpEnergyDecay u ρ) (hρr : ρ⁻¹ < r) (hr1 : r < 1) (hr0 : 0 < r) :
    (Summable fun j : ℤ ↦ ‖fockPairing (B (psiStarCLM ⟨j⟩ u)) v‖ * r ^ (-j)) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) r,
        HasSum (fun j : ℤ ↦ z ^ (-j) * fockPairing (B (psiStarCLM ⟨j⟩ u)) v)
          (fockPairing (B (tildePsiStarVec z u)) v)) := by
  have hrc : ‖(r : ℂ)‖ = r := Complex.norm_of_nonneg hr0.le
  refine ⟨?_, fun z hz ↦ ?_⟩
  · refine ((summable_norm_tildePsiStarVec (w := (r : ℂ)) hu (by rw [hrc]; exact hρr)
      (by rw [hrc]; exact hr1)).mul_left (‖B‖ * ‖v‖)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun j ↦ ?_
    have hbd := (norm_fockPairing_le (B (psiStarCLM ⟨j⟩ u)) v).trans
      (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))
    calc ‖fockPairing (B (psiStarCLM ⟨j⟩ u)) v‖ * r ^ (-j)
        ≤ (‖B‖ * ‖psiStarCLM ⟨j⟩ u‖ * ‖v‖) * r ^ (-j) := by gcongr
      _ = (‖B‖ * ‖v‖) * ‖(r : ℂ) ^ (-j) • psiStarCLM ⟨j⟩ u‖ := by
          rw [norm_smul, norm_zpow, hrc]; ring
  · rw [Metric.mem_sphere, dist_zero_right] at hz
    have hs := ((summable_tildePsiStarVec (w := z) hu (hz ▸ hρr) (hz ▸ hr1)).hasSum.map
      ((fpRightCLM v).comp B) ((fpRightCLM v).comp B).continuous)
    rw [← tildePsiStarVec_def] at hs
    refine hs.congr_fun fun j ↦ ?_
    dsimp only [Function.comp_apply]
    rw [ContinuousLinearMap.comp_apply, map_smul, fpRightCLM_apply, fp_smul_l]

/-- Proposition 4.2 (`prop:schurtau`, `eq:hirotagene`): for any operator `A` commuting with the
fermionic Casimir (`CommutesTensorCasimir A`) and analytic parameter sequences `t, t', s, s'`
of radius `R > 1`, the dressed matrix elements `tildeTauFn` satisfy the bilinear Hirota identity
for every `m, l : ℤ` and `R⁻¹ < r < 1`. -/
theorem tildeTauFn_prop_schurtau (A : WedgeHilbert →L[ℂ] WedgeHilbert)
    (hA : CommutesTensorCasimir A) {t t' s s' : ParamSeq} {R r : ℝ}
    (ht : HasAnalyticRadius t R) (ht' : HasAnalyticRadius t' R)
    (hs : HasAnalyticRadius s R) (hs' : HasAnalyticRadius s' R)
    (hr_lo : R⁻¹ < r) (hr_hi : r < 1) (m l : ℤ) :
    TauCeti.circleLaurentCoeff (hirotaGenLHS t t' s s' m l A) 0 r (l - m) =
      TauCeti.circleLaurentCoeff (hirotaGenRHS t t' s s' m l A) 0 r (m - l) := by
  have hR1 : 1 < R := ht.1
  have hr0 : 0 < r := lt_trans (inv_pos.mpr (by linarith)) hr_lo
  have hrinv_lt_R : r⁻¹ < R := (inv_lt_comm₀ (by linarith) hr0).mp hr_lo
  have h1_lt_rinv : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr_hi
  let ρ : ℝ := (r⁻¹ + R) / 2
  have hρr : ρ⁻¹ < r := by rw [inv_lt_comm₀ (by dsimp [ρ]; linarith) hr0]; dsimp [ρ]; linarith
  have htps : HasAnalyticRadius (t + s) R := hasAnalyticRadius_add ht hs
  have htms : HasAnalyticRadius (t - s) R := hasAnalyticRadius_sub ht hs
  have htps' : HasAnalyticRadius (t' + s') R := hasAnalyticRadius_add ht' hs'
  have htms' : HasAnalyticRadius (t' - s') R := hasAnalyticRadius_sub ht' hs'
  let W₁ := gammaMinusVac (t' + s') m
  let W₂ := gammaMinusVac (t' - s') (l + 1)
  let Z₁ := gammaMinusVac (t + s) (m + 1)
  let Z₂ := gammaMinusVac (t - s) l
  have hW₁ := hasExpEnergyDecay_gammaMinusVac (ρ := ρ) htps'
    (by dsimp [ρ]; linarith) (by dsimp [ρ]; linarith) m
  have hW₂ := hasExpEnergyDecay_gammaMinusVac (ρ := ρ) htms'
    (by dsimp [ρ]; linarith) (by dsimp [ρ]; linarith) (l + 1)
  have hZ₁ := hasExpEnergyDecay_gammaMinusVac (ρ := ρ) htps
    (by dsimp [ρ]; linarith) (by dsimp [ρ]; linarith) (m + 1)
  have hZ₂ := hasExpEnergyDecay_gammaMinusVac (ρ := ρ) htms
    (by dsimp [ρ]; linarith) (by dsimp [ρ]; linarith) l
  let fL : ℂ → ℂ := fun z ↦
    fockPairing (A (tildePsiVec z W₁)) Z₁ * fockPairing (A (tildePsiStarVec z W₂)) Z₂
  let fR : ℂ → ℂ := fun z ↦
    fockPairing (A W₁) (tildePsiStarVec z Z₁) * fockPairing (A W₂) (tildePsiVec z Z₂)
  have hfL_eq : Set.EqOn fL
      (fun z ↦ (z - 0) ^ (m - l) • hirotaGenLHS t t' s s' m l A z)
      (Metric.sphere (0 : ℂ) r) := by
    intro z hz; rw [Metric.mem_sphere, dist_zero_right] at hz
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ hr0).ne'
    have hzi : ‖z⁻¹‖ < R := by rw [norm_inv, hz]; exact hrinv_lt_R
    have hgam : gammaFn z⁻¹ (-(t' + s')) * gammaFn z⁻¹ (t' - s') =
        gammaFn z⁻¹ (-((2 : ℂ) • s')) := by
      rw [← gammaFn_add z⁻¹ (summable_param_mul_zpow (hasAnalyticRadius_neg htps') hzi)
        (summable_param_mul_zpow htms' hzi)]
      congr 1; ext n
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    dsimp only [fL, W₁, W₂, Z₁, Z₂]
    rw [tildePsiVec_gammaMinusVac htps' (hz ▸ hr_lo) (hz ▸ hr_hi) m,
      tildePsiStarVec_gammaMinusVac htms' (hz ▸ hr_lo) (hz ▸ hr_hi) l,
      map_smul, map_smul, fp_smul_l, fp_smul_l, smul_eq_mul, sub_zero,
      ← tildeTauFn_def, ← tildeTauFn_def, hirotaGenLHS_def]
    rw [show (gammaFn z⁻¹ (-(t' + s')) * z ^ m *
          tildeTauFn (m + 1) (t + s) (t' + s' + shiftUnit z) A) *
        (gammaFn z⁻¹ (t' - s') * z ^ (-l) *
          tildeTauFn l (t - s) (t' - s' - shiftUnit z) A) =
        (z ^ m * z ^ (-l)) * ((gammaFn z⁻¹ (-(t' + s')) * gammaFn z⁻¹ (t' - s')) *
          tildeTauFn (m + 1) (t + s) (t' + s' + shiftUnit z) A *
          tildeTauFn l (t - s) (t' - s' - shiftUnit z) A) by ring,
      hgam, ← zpow_add₀ hz_ne, ← sub_eq_add_neg]
  have hfR_eq : Set.EqOn fR
      (fun z ↦ (z - 0) ^ (l - m) • hirotaGenRHS t t' s s' m l A z)
      (Metric.sphere (0 : ℂ) r) := by
    intro z hz; rw [Metric.mem_sphere, dist_zero_right] at hz
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ hr0).ne'
    have hzi : ‖z⁻¹‖ < R := by rw [norm_inv, hz]; exact hrinv_lt_R
    have hgam : gammaFn z⁻¹ (t + s) * gammaFn z⁻¹ (-(t - s)) = gammaFn z⁻¹ ((2 : ℂ) • s) := by
      rw [← gammaFn_add z⁻¹ (summable_param_mul_zpow htps hzi)
        (summable_param_mul_zpow (hasAnalyticRadius_neg htms) hzi)]
      congr 1; ext n
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    dsimp only [fR, W₁, W₂, Z₁, Z₂]
    rw [tildePsiStarVec_gammaMinusVac htps (hz ▸ hr_lo) (hz ▸ hr_hi) m,
      tildePsiVec_gammaMinusVac htms (hz ▸ hr_lo) (hz ▸ hr_hi) l,
      fp_smul_r, fp_smul_r, smul_eq_mul, sub_zero,
      ← tildeTauFn_def, ← tildeTauFn_def, hirotaGenRHS_def]
    rw [show (gammaFn z⁻¹ (t + s) * z ^ (-m) *
          tildeTauFn m (t + s - shiftUnit z) (t' + s') A) *
        (gammaFn z⁻¹ (-(t - s)) * z ^ l *
          tildeTauFn (l + 1) (t - s + shiftUnit z) (t' - s') A) =
        (z ^ (-m) * z ^ l) * ((gammaFn z⁻¹ (t + s) * gammaFn z⁻¹ (-(t - s))) *
          tildeTauFn m (t + s - shiftUnit z) (t' + s') A *
          tildeTauFn (l + 1) (t - s + shiftUnit z) (t' - s') A) by ring,
      hgam, ← zpow_add₀ hz_ne, neg_add_eq_sub]
  have hcoeffL : TauCeti.circleLaurentCoeff (hirotaGenLHS t t' s s' m l A) 0 r (l - m) =
      TauCeti.circleLaurentCoeff fL 0 r 0 := by
    rw [TauCeti.circleLaurentCoeff_congr hr0.le hfL_eq,
      TauCeti.circleLaurentCoeff_sub_zpow_smul_apply, zero_sub, neg_sub]
  have hcoeffR : TauCeti.circleLaurentCoeff (hirotaGenRHS t t' s s' m l A) 0 r (m - l) =
      TauCeti.circleLaurentCoeff fR 0 r 0 := by
    rw [TauCeti.circleLaurentCoeff_congr hr0.le hfR_eq,
      TauCeti.circleLaurentCoeff_sub_zpow_smul_apply, zero_sub, neg_sub]
  have h1 := fp_tildePsi_sphere A hW₁ hρr hr_hi hr0 (v := Z₁)
  have h2 := fp_tildePsiStar_sphere A hW₂ hρr hr_hi hr0 (v := Z₂)
  have hL_tsum : TauCeti.circleLaurentCoeff fL 0 r 0 =
      ∑' k : ℤ, fockPairing (A (psiCLM ⟨k⟩ W₁)) Z₁ * fockPairing (A (psiStarCLM ⟨k⟩ W₂)) Z₂ :=
    circleLaurentCoeff_zero_mul_tsum hr0 h1.1 h2.1 h1.2 h2.2
  have h3 := fp_tildePsi_sphere (ContinuousLinearMap.id ℂ WedgeHilbert) hZ₂ hρr hr_hi hr0
    (v := A W₂)
  have h4 := fp_tildePsiStar_sphere (ContinuousLinearMap.id ℂ WedgeHilbert) hZ₁ hρr hr_hi hr0
    (v := A W₁)
  simp only [ContinuousLinearMap.id_apply] at h3 h4
  have hR_tsum : TauCeti.circleLaurentCoeff fR 0 r 0 =
      ∑' k : ℤ, fockPairing (psiCLM ⟨k⟩ (A W₁)) Z₁ * fockPairing (psiStarCLM ⟨k⟩ (A W₂)) Z₂ := by
    have heq : fR = fun z ↦
        fockPairing (tildePsiVec z Z₂) (A W₂) * fockPairing (tildePsiStarVec z Z₁) (A W₁) := by
      ext z; dsimp only [fR]; rw [fockPairing_comm (A W₁), fockPairing_comm (A W₂), mul_comm]
    rw [heq]
    refine (circleLaurentCoeff_zero_mul_tsum hr0 h3.1 h4.1 h3.2 h4.2).trans (tsum_congr fun k ↦ ?_)
    rw [fockPairing_comm _ (A W₁), fockPairing_comm _ (A W₂), ← fockPairing_psiCLM_left,
      ← fockPairing_psiStarCLM_left, mul_comm]
  have hL_eq : (∑' k : ℤ, fockPairing (A (psiCLM ⟨k⟩ W₁)) Z₁ *
        fockPairing (A (psiStarCLM ⟨k⟩ W₂)) Z₂) =
      ∑' k : HalfInt, fockPairing (A (psiCLM k W₁)) Z₁ * fockPairing (A (psiStarCLM k W₂)) Z₂ :=
    halfIntEquiv.symm.tsum_eq fun k : HalfInt ↦
      fockPairing (A (psiCLM k W₁)) Z₁ * fockPairing (A (psiStarCLM k W₂)) Z₂
  have hR_eq : (∑' k : ℤ, fockPairing (psiCLM ⟨k⟩ (A W₁)) Z₁ *
        fockPairing (psiStarCLM ⟨k⟩ (A W₂)) Z₂) =
      ∑' k : HalfInt, fockPairing (psiCLM k (A W₁)) Z₁ * fockPairing (psiStarCLM k (A W₂)) Z₂ :=
    halfIntEquiv.symm.tsum_eq fun k : HalfInt ↦
      fockPairing (psiCLM k (A W₁)) Z₁ * fockPairing (psiStarCLM k (A W₂)) Z₂
  rw [hcoeffL, hcoeffR, hL_tsum, hR_tsum, hL_eq, hR_eq]
  exact commutesTensorCasimir_ext A hA hW₁ hW₂ hZ₁ hZ₂

end Papers.arxiv_2403_18141
