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

public import Papers.arxiv_2403_18141.VertexCommutation

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Generating Fermionic Fields and the Boson--Fermion Correspondence

This module formalizes the generating fermionic fields $\tilde{\psi}(z) = z^{-1/2}\psi(z)$ and
$\tilde{\psi}^*(w) = w^{1/2}\psi^*(w)$, their exponential-energy-decay preservation and pairing
duality, the vertex--fermion commutation relations `tildePsiVec_gammaMinusVec` and
`tildePsiStarVec_gammaMinusVec`, and the Boson--Fermion correspondence on charged vacua and
dressed states (`tildePsiVec_vacuumVec`, `tildePsiStarVec_vacuumVec`,
`tildePsiVec_gammaMinusVac`, `tildePsiStarVec_gammaMinusVac`) from Pierre Lazag's *The 2D Toda
lattice hierarchy for multiplicative statistics of Schur measures* (`arXiv:2403.18141v3`,
Section 4.2).

## Main declarations

* `Papers.«arxiv-2403.18141».hasExpEnergyDecay_gammaMinusVac`: exponential energy decay for
  `gammaMinusVac t' n`.
* `Papers.«arxiv-2403.18141».tildePsiVec`, `Papers.«arxiv-2403.18141».tildePsiStarVec`,
  `Papers.«arxiv-2403.18141».hasExpEnergyDecay_tildePsiVec`,
  `Papers.«arxiv-2403.18141».hasExpEnergyDecay_tildePsiStarVec`,
  `Papers.«arxiv-2403.18141».fockPairing_tildePsiVec`: generating fermionic field actions on
  `WedgeHilbert`, absolute convergence, exponential energy decay, and pairing transpose.
* `Papers.«arxiv-2403.18141».tildePsiVec_gammaMinusVec`,
  `Papers.«arxiv-2403.18141».tildePsiStarVec_gammaMinusVec`,
  `Papers.«arxiv-2403.18141».tildePsiVec_vacuumVec`,
  `Papers.«arxiv-2403.18141».tildePsiStarVec_vacuumVec`,
  `Papers.«arxiv-2403.18141».tildePsiVec_gammaMinusVac`,
  `Papers.«arxiv-2403.18141».tildePsiStarVec_gammaMinusVac`: vertex--fermion commutation and
  Boson--Fermion correspondence.

## Source correspondence

* Section 4.2 (`2D_Toda_mult._schur._main_1_.tex` lines 480--509): `tildePsiVec`,
  `tildePsiStarVec`, `tildePsiVec_gammaMinusVec`, `tildePsiStarVec_gammaMinusVec`
  (`eq:commutevertex`), `tildePsiVec_vacuumVec`, `tildePsiStarVec_vacuumVec`,
  `tildePsiVec_gammaMinusVac`, `tildePsiStarVec_gammaMinusVac` (`eq:bosonfermioncorres`).

## Source notes

* Sections 4.2--4.3 (`arXiv:2403.18141v3`, `2D_Toda_mult._schur._main_1_.tex:507--508, 557, 566`)
  write $z^{\pm C}$ in `eq:bosonfermioncorres` and its application ($z^{m+1}$ and $z^{-l-1}$);
  matching $\psi(z) = \sum_{k \in \mathbb{Z}'} \psi_k z^k$ and
  $\psi^*(z) = \sum_{k \in \mathbb{Z}'} \psi_k^* z^{-k}$ on charge-$m$ / $(l+1)$ vacua corresponds
  to $z^{\pm(C - 1/2)}$ (giving integer-shifted powers $z^m$ and $z^{-l}$ in `tildePsiVec` and
  `tildePsiStarVec`).
-/

public section

namespace Papers.arxiv_2403_18141

open Complex Filter Finset Topology
open scoped ENNReal NNReal InnerProductSpace lp

/-! ### 0. Internal energy, Fock-pairing, and analytic vertex helpers -/

private abbrev pn (j : ℕ) : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩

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

private lemma gammaMinusVec_smul {t' : ParamSeq} {R ρ : ℝ} (ht' : HasAnalyticRadius t' R)
    {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ) (c : ℂ) :
    gammaMinusVec t' (c • u) = c • gammaMinusVec t' u := by
  have hs : Summable fun S : LaurentSeries.MayaState ↦ u S • gammaMinusBasis t' S :=
    .of_norm (summable_norm_smul_gammaMinusBasis ht' hu)
  rw [gammaMinusVec_def, gammaMinusVec_def, ← (hs.hasSum.const_smul c).tsum_eq]
  exact tsum_congr fun S ↦ by simp [smul_smul]

private lemma gammaMinusVac_add {t₁ t₂ : ParamSeq} {R₁ R₂ : ℝ}
    (ht₁ : HasAnalyticRadius t₁ R₁) (ht₂ : HasAnalyticRadius t₂ R₂) (n : ℤ) :
    gammaMinusVac (t₁ + t₂) n = gammaMinusVec t₁ (gammaMinusVac t₂ n) := by
  rw [← gammaMinusVec_vacuumVec t₂ n, ← gammaMinusVec_vacuumVec (t₁ + t₂) n,
    gammaMinusVec_add ht₁ ht₂ (by
      rw [vacuumVec_def]; exact hasExpEnergyDecay_wedgeBasis (by norm_num : (1 : ℝ) < 2) _)]

/-- Exponential energy decay for `gammaMinusVac t' n` when `1 < ρ < R`. -/
theorem hasExpEnergyDecay_gammaMinusVac {t' : ParamSeq} {R ρ : ℝ}
    (ht' : HasAnalyticRadius t' R) (hρ1 : 1 < ρ) (hρR : ρ < R) (n : ℤ) :
    HasExpEnergyDecay (gammaMinusVac t' n) ρ := by
  rw [gammaMinusVac_def]; exact hasExpEnergyDecay_gammaMinusBasis ht' hρ1 hρR _

private lemma mayaEnergy_insertSite_eq {S : LaurentSeries.MayaState} {k : ℤ}
    (hk : mayaMem S ⟨k⟩ = false) :
    mayaEnergy (S.insertSite (-k - 1)) = mayaEnergy S + (k : ℝ) + 1 / 2 := by
  rw [mayaEnergy_def, mayaEnergy_def, LaurentSeries.MayaState.insertSite_def]
  by_cases hk0 : 0 ≤ k
  · have hlt : -k - 1 < 0 := by omega
    have hnot : (-k - 1 : ℤ) ∉ S.neg := by
      simpa [mayaMem_def, halfIntToSite_apply, S.occ_of_lt_zero hlt] using hk
    simp only [hlt, ↓reduceIte]
    rw [Finset.sum_insert hnot, HalfInt.toReal_def, halfIntToSite_symm_apply]
    simp only [sub_neg_eq_add, neg_sub]; push_cast; ring
  · have hge : ¬ (-k - 1 : ℤ) < 0 := by omega
    have hmem : (-k - 1 : ℤ) ∈ S.holes := by
      simpa [mayaMem_def, halfIntToSite_apply, S.occ_of_nonneg (by omega : 0 ≤ -k - 1)] using hk
    simp only [hge, ↓reduceIte]
    have hsp := Finset.add_sum_erase S.holes (fun m ↦ -(halfIntToSite.symm m).toReal) hmem
    rw [HalfInt.toReal_def, halfIntToSite_symm_apply] at hsp
    simp only [sub_neg_eq_add, neg_sub] at hsp; push_cast at hsp; linarith

private lemma mayaEnergy_eraseSite_eq {S : LaurentSeries.MayaState} {k : ℤ}
    (hk : mayaMem S ⟨k⟩ = true) :
    mayaEnergy (S.eraseSite (-k - 1)) = mayaEnergy S - (k : ℝ) - 1 / 2 := by
  have hk' : mayaMem (S.eraseSite (-k - 1)) ⟨k⟩ = false := by
    rw [mayaMem_def, halfIntToSite_apply]; exact LaurentSeries.MayaState.occ_eraseSite_self S _
  have hins : (S.eraseSite (-k - 1)).insertSite (-k - 1) = S := by
    change (S.eraseSite (halfIntToSite ⟨k⟩)).insertSite (halfIntToSite ⟨k⟩) = S
    exact S.insertSite_eraseSite_of_occ (by rwa [← mayaMem_def])
  have h := mayaEnergy_insertSite_eq hk'; rw [hins] at h; linarith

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
    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun _ hm ↦ halfInt_neg_ge hm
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
      rw [← HalfInt.isPos_iff, halfIntToSite_symm_isPos_iff]; have := S.holes_nonneg m hm; omega
    exact ⟨hm0, Or.inr ⟨hm0, by simpa using hm⟩⟩
  rw [hmap, Finset.card_map, mayaEnergy_def]
  have h1 : (S.holes.card : ℝ) * (1 / 2) ≤ ∑ m ∈ S.holes, -(halfIntToSite.symm m).toReal := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun _ hm ↦ halfInt_hole_ge hm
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

private lemma sum_range_pow_le {a : ℝ} (ha1 : 1 < a) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), a ^ n) ≤ a ^ (N + 1) * (a - 1)⁻¹ := by
  have hmul : (a - 1) * ∑ n ∈ Finset.range (N + 1), a ^ n = a ^ (N + 1) - 1 := by
    induction N with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  exact (le_mul_inv_iff₀ (sub_pos.mpr ha1)).mpr (by rw [mul_comm, hmul]; linarith)

/-! ### 1. Generating fermionic fields, exponential decay, and pairing duality -/

/-- Integer-shifted fermionic creation field
$\tilde{\psi}(z) u = z^{-1/2} \psi(z) u = \sum_{k \in \mathbb{Z}} z^k \psi_{k+1/2} u$. -/
noncomputable def tildePsiVec (z : ℂ) (u : WedgeHilbert) : WedgeHilbert :=
  ∑' k : ℤ, z ^ k • psiCLM ⟨k⟩ u

/-- Definitional expansion of `tildePsiVec`. -/
lemma tildePsiVec_def (z : ℂ) (u : WedgeHilbert) :
    tildePsiVec z u = ∑' k : ℤ, z ^ k • psiCLM ⟨k⟩ u := by rfl

/-- Integer-shifted fermionic annihilation field
$\tilde{\psi}^*(w) u = w^{1/2} \psi^*(w) u = \sum_{k \in \mathbb{Z}} w^{-k} \psi_{k+1/2}^* u$. -/
noncomputable def tildePsiStarVec (w : ℂ) (u : WedgeHilbert) : WedgeHilbert :=
  ∑' k : ℤ, w ^ (-k) • psiStarCLM ⟨k⟩ u

/-- Definitional expansion of `tildePsiStarVec`. -/
lemma tildePsiStarVec_def (w : ℂ) (u : WedgeHilbert) :
    tildePsiStarVec w u = ∑' k : ℤ, w ^ (-k) • psiStarCLM ⟨k⟩ u := by rfl

private lemma summable_geom_halfInt_energy {z : ℂ} {u : WedgeHilbert} {ρ ρ' : ℝ}
    (hu : HasExpEnergyDecay u ρ) (hρz : ρ⁻¹ < ‖z‖) (hρ'1 : 1 < ρ') (hρ'z : ρ' < ‖z‖⁻¹)
    (p : ℤ → LaurentSeries.MayaState → Bool)
    (hp_neg : ∀ S (n : ℕ), p (-((n : ℤ) + 1)) S = true → (n : ℝ) ≤ mayaEnergy S + 1) :
    Summable fun q : ℤ × LaurentSeries.MayaState ↦
      if p q.1 q.2 then ‖z‖ ^ q.1 * ‖u q.2‖ * ρ' ^ (mayaEnergy q.2 + (q.1 : ℝ) + 1 / 2)
      else 0 := by
  obtain ⟨hρ1, hu_sum⟩ := (hasExpEnergyDecay_iff u ρ).mp hu
  have hz0 : 0 < ‖z‖ := lt_trans (inv_pos.mpr (by linarith)) hρz
  have hρ'0 : 0 < ρ' := by linarith
  have hzρ : ‖z‖⁻¹ < ρ := (inv_lt_comm₀ (by linarith) hz0).mp hρz
  let T (k : ℤ) (S : LaurentSeries.MayaState) : ℝ :=
    if p k S then ‖z‖ ^ k * ‖u S‖ * ρ' ^ (mayaEnergy S + (k : ℝ) + 1 / 2) else 0
  have hT0 (k : ℤ) (S : LaurentSeries.MayaState) : 0 ≤ T k S := by
    dsimp [T]; split_ifs <;> positivity
  have hnat (S : LaurentSeries.MayaState) : Summable (fun n : ℕ ↦ T (n : ℤ) S) ∧
      (∑' n : ℕ, T (n : ℤ) S) ≤
        (1 - ‖z‖ * ρ')⁻¹ * ρ' ^ (1 / 2 : ℝ) * (‖u S‖ * ρ ^ (mayaEnergy S)) := by
    have hq : ‖z‖ * ρ' < 1 :=
      (mul_lt_mul_of_pos_left hρ'z hz0).trans_eq (mul_inv_cancel₀ hz0.ne')
    have hgeom : Summable fun n : ℕ ↦ ‖u S‖ * ρ' ^ (mayaEnergy S + 1 / 2) * (‖z‖ * ρ') ^ n :=
      (summable_geometric_of_lt_one (by positivity) hq).mul_left _
    have hle (n : ℕ) : T (n : ℤ) S ≤ ‖u S‖ * ρ' ^ (mayaEnergy S + 1 / 2) * (‖z‖ * ρ') ^ n := by
      dsimp [T]; split_ifs
      · rw [Int.cast_natCast, zpow_natCast, show mayaEnergy S + (n : ℝ) + 1 / 2 =
          (mayaEnergy S + 1 / 2) + (n : ℝ) by ring, Real.rpow_add hρ'0, Real.rpow_natCast, mul_pow]
        exact le_of_eq (by ring)
      · positivity
    have hs : Summable fun n : ℕ ↦ T (n : ℤ) S := hgeom.of_nonneg_of_le (fun _ ↦ hT0 _ S) hle
    refine ⟨hs, (hs.tsum_le_tsum hle hgeom).trans ?_⟩
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq, add_comm (mayaEnergy S),
      Real.rpow_add hρ'0]
    have hleρ : ρ' ^ (mayaEnergy S) ≤ ρ ^ (mayaEnergy S) :=
      Real.rpow_le_rpow hρ'0.le (hρ'z.trans hzρ).le (mayaEnergy_nonneg S)
    calc ‖u S‖ * (ρ' ^ (1 / 2 : ℝ) * ρ' ^ mayaEnergy S) * (1 - ‖z‖ * ρ')⁻¹
        ≤ ‖u S‖ * (ρ' ^ (1 / 2 : ℝ) * ρ ^ mayaEnergy S) * (1 - ‖z‖ * ρ')⁻¹ := by gcongr
      _ = _ := by ring
  let a : ℝ := ‖z‖⁻¹ / ρ'
  have ha1 : 1 < a := (one_lt_div hρ'0).mpr hρ'z
  let C_neg : ℝ := ‖z‖⁻¹ * ρ' ^ (-1 / 2 : ℝ) * a ^ 2 * (a - 1)⁻¹
  have hneg (S : LaurentSeries.MayaState) : Summable (fun n : ℕ ↦ T (-((n : ℤ) + 1)) S) ∧
      (∑' n : ℕ, T (-((n : ℤ) + 1)) S) ≤ C_neg * (‖u S‖ * ρ ^ (mayaEnergy S)) := by
    let N : ℕ := ⌊mayaEnergy S + 1⌋₊
    have hz0' (n : ℕ) (hn : n ∉ Finset.range (N + 1)) : T (-((n : ℤ) + 1)) S = 0 := by
      dsimp [T]; split_ifs with hp
      · exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hp_neg S n hp)))) hn
      · rfl
    have hs : Summable fun n : ℕ ↦ T (-((n : ℤ) + 1)) S := summable_of_ne_finset_zero hz0'
    have hsum_le : (∑' n : ℕ, T (-((n : ℤ) + 1)) S) ≤
        ∑ n ∈ Finset.range (N + 1), ‖z‖⁻¹ * ‖u S‖ * ρ' ^ (mayaEnergy S - 1 / 2) * a ^ n := by
      rw [tsum_eq_sum hz0']; refine Finset.sum_le_sum fun n _ ↦ ?_; dsimp [T]; split_ifs
      · rw [neg_add, zpow_add₀ hz0.ne', zpow_neg, zpow_neg, zpow_one, zpow_natCast]; push_cast
        rw [show mayaEnergy S + (-(n : ℝ) + -1) + 1 / 2 = (mayaEnergy S - 1 / 2) + (-(n : ℝ))
              by ring, Real.rpow_add hρ'0, Real.rpow_neg hρ'0.le, Real.rpow_natCast,
          show a ^ n = (‖z‖⁻¹) ^ n * (ρ' ^ n)⁻¹ by dsimp [a]; rw [div_pow, div_eq_mul_inv],
          ← inv_pow]; exact le_of_eq (by ring)
      · positivity
    have haN : a ^ (N + 1) ≤ a ^ 2 * a ^ (mayaEnergy S) := by
      rw [← Real.rpow_natCast a (N + 1), ← Real.rpow_natCast a 2, ← Real.rpow_add (by linarith)]
      refine Real.rpow_le_rpow_of_exponent_le ha1.le ?_
      push_cast; linarith [Nat.floor_le (by linarith [mayaEnergy_nonneg S] : 0 ≤ mayaEnergy S + 1)]
    have ha_mul : ρ' ^ (mayaEnergy S - 1 / 2) * a ^ (mayaEnergy S) ≤
        ρ' ^ (-1 / 2 : ℝ) * ρ ^ (mayaEnergy S) := by
      rw [show mayaEnergy S - 1 / 2 = (-1 / 2 : ℝ) + mayaEnergy S by ring, Real.rpow_add hρ'0,
        mul_assoc, ← Real.mul_rpow hρ'0.le (by positivity),
        show ρ' * a = ‖z‖⁻¹ by dsimp [a]; field_simp [hρ'0.ne']]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hzρ.le (mayaEnergy_nonneg S)) (by positivity)
    refine ⟨hs, hsum_le.trans ?_⟩; rw [← Finset.mul_sum]
    calc ‖z‖⁻¹ * ‖u S‖ * ρ' ^ (mayaEnergy S - 1 / 2) * ∑ n ∈ Finset.range (N + 1), a ^ n
        ≤ ‖z‖⁻¹ * ‖u S‖ * ρ' ^ (mayaEnergy S - 1 / 2) * (a ^ (N + 1) * (a - 1)⁻¹) := by
          gcongr; exact sum_range_pow_le ha1 N
      _ ≤ ‖z‖⁻¹ * ‖u S‖ * ρ' ^ (mayaEnergy S - 1 / 2) *
            ((a ^ 2 * a ^ (mayaEnergy S)) * (a - 1)⁻¹) := by gcongr
      _ = ‖z‖⁻¹ * ‖u S‖ * (ρ' ^ (mayaEnergy S - 1 / 2) * a ^ (mayaEnergy S)) * a ^ 2 *
            (a - 1)⁻¹ := by ring
      _ ≤ ‖z‖⁻¹ * ‖u S‖ * (ρ' ^ (-1 / 2 : ℝ) * ρ ^ (mayaEnergy S)) * a ^ 2 * (a - 1)⁻¹ := by
          gcongr
      _ = C_neg * (‖u S‖ * ρ ^ (mayaEnergy S)) := by dsimp [C_neg]; ring
  have hcol : Summable fun S : LaurentSeries.MayaState ↦ ∑' k : ℤ, T k S := by
    refine (hu_sum.mul_left ((1 - ‖z‖ * ρ')⁻¹ * ρ' ^ (1 / 2 : ℝ) + C_neg)).of_nonneg_of_le
      (fun S ↦ tsum_nonneg fun _ ↦ hT0 _ S) fun S ↦ ?_
    rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ ↦ T k S) (hnat S).1 (hneg S).1]
    exact (add_le_add (hnat S).2 (hneg S).2).trans_eq (add_mul _ _ _).symm
  exact ((Equiv.prodComm ℤ LaurentSeries.MayaState).summable_iff
    (f := fun q : LaurentSeries.MayaState × ℤ ↦ T q.2 q.1)).mpr
      ((summable_prod_of_nonneg fun q ↦ hT0 q.2 q.1).mpr
        ⟨fun S ↦ Summable.of_nat_of_neg_add_one (hnat S).1 (hneg S).1, hcol⟩)

private def toggleSite (k : ℤ) (S : LaurentSeries.MayaState) : LaurentSeries.MayaState :=
  if mayaMem S ⟨k⟩ then S.eraseSite (halfIntToSite ⟨k⟩) else S.insertSite (halfIntToSite ⟨k⟩)

private lemma toggleSite_involutive (k : ℤ) : Function.Involutive (toggleSite k) := by
  intro S; dsimp only [toggleSite]; cases h1 : mayaMem S ⟨k⟩
  · have hi : mayaMem (S.insertSite (halfIntToSite ⟨k⟩)) ⟨k⟩ = true := by
      rw [mayaMem_def]; exact LaurentSeries.MayaState.occ_insertSite_self S _
    simp only [Bool.false_eq_true, ↓reduceIte, hi]
    exact S.eraseSite_insertSite_of_occ_eq_false (by rw [← mayaMem_def]; exact h1)
  · have he : mayaMem (S.eraseSite (halfIntToSite ⟨k⟩)) ⟨k⟩ = false := by
      rw [mayaMem_def]; exact LaurentSeries.MayaState.occ_eraseSite_self S _
    simp only [↓reduceIte, he, Bool.false_eq_true]
    exact S.insertSite_eraseSite_of_occ (by rw [← mayaMem_def]; exact h1)

private lemma wedgeHilbert_norm_le_tsum (x : WedgeHilbert)
    (hx : Summable fun S : LaurentSeries.MayaState ↦ ‖x S‖) :
    ‖x‖ ≤ ∑' S : LaurentSeries.MayaState, ‖x S‖ := by
  have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
  have hx2 : Summable fun S ↦ ‖x S‖ ^ 2 := by
    have hnorm := lp.memℓp x; rw [memℓp_gen_iff (by norm_num)] at hnorm
    simpa [Real.rpow_two] using hnorm
  have hsq : ∑' S, ‖x S‖ ^ 2 ≤ (∑' T, ‖x T‖) ^ 2 := by
    have hle := hx2.tsum_le_tsum (fun S ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hx.le_tsum S fun _ _ ↦ norm_nonneg _)
        (norm_nonneg _)) (hx.mul_left _)
    rwa [tsum_mul_left, ← sq] at hle
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (tsum_nonneg fun _ ↦ norm_nonneg _)]
  exact Real.sqrt_le_sqrt (h2 ▸ hsq)

private lemma summable_norm_series_and_decay (X : ℤ → WedgeHilbert) (c : ℤ → ℂ) {ρ' : ℝ}
    (hρ'1 : 1 < ρ')
    (hpair : Summable fun p : ℤ × LaurentSeries.MayaState ↦
      ‖c p.1‖ * ‖X p.1 p.2‖ * ρ' ^ (mayaEnergy p.2)) :
    Summable (fun k : ℤ ↦ ‖c k • X k‖) ∧ HasExpEnergyDecay (∑' k : ℤ, c k • X k) ρ' := by
  have hpair0 : Summable fun p : ℤ × LaurentSeries.MayaState ↦ ‖c p.1‖ * ‖X p.1 p.2‖ :=
    hpair.of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ le_mul_of_one_le_right
      (by positivity) (Real.one_le_rpow hρ'1.le (mayaEnergy_nonneg p.2))
  have hcol := (summable_prod_of_nonneg fun _ ↦ by positivity).mp hpair0 |>.2
  have hnorm_sum : Summable fun k : ℤ ↦ ‖c k • X k‖ := by
    refine hcol.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    by_cases hck : c k = 0
    · simp [hck]
    · have hrow0 : Summable fun S : LaurentSeries.MayaState ↦ ‖X k S‖ :=
        ((hpair0.comp_injective (Prod.mk_right_injective k)).mul_left (‖c k‖)⁻¹).congr fun S ↦ by
          dsimp only [Function.comp_apply]
          rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hck), one_mul]
      calc ‖c k • X k‖ = ‖c k‖ * ‖X k‖ := norm_smul _ _
        _ ≤ ‖c k‖ * ∑' S, ‖X k S‖ :=
            mul_le_mul_of_nonneg_left (wedgeHilbert_norm_le_tsum _ hrow0) (norm_nonneg _)
        _ = ∑' S, ‖c k‖ * ‖X k S‖ := tsum_mul_left.symm
  have hcomm : Summable fun p : LaurentSeries.MayaState × ℤ ↦
      ‖c p.2‖ * ‖X p.2 p.1‖ * ρ' ^ (mayaEnergy p.1) :=
    ((Equiv.prodComm ℤ LaurentSeries.MayaState).summable_iff
      (f := fun p : LaurentSeries.MayaState × ℤ ↦
        ‖c p.2‖ * ‖X p.2 p.1‖ * ρ' ^ (mayaEnergy p.1))).mp hpair
  refine ⟨hnorm_sum, (hasExpEnergyDecay_iff _ ρ').mpr
    ⟨hρ'1, ((summable_prod_of_nonneg fun _ ↦ by positivity).mp hcomm |>.2).of_nonneg_of_le
      (fun _ ↦ by positivity) fun S ↦ ?_⟩⟩
  have heval : (∑' k : ℤ, c k • X k) S = ∑' k : ℤ, c k * X k S := by
    have hfp := ((Summable.of_norm hnorm_sum).hasSum.map (fpRightCLM (wedgeBasis S))
      (fpRightCLM (wedgeBasis S)).continuous).tsum_eq
    rw [← fockPairing_wedgeBasis_right (∑' k : ℤ, c k • X k) S, ← fpRightCLM_apply, ← hfp]
    exact tsum_congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [fpRightCLM_apply, fp_smul_l, fockPairing_wedgeBasis_right]
  have hpow_ne : ρ' ^ (mayaEnergy S) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  have hrow_k : Summable fun k : ℤ ↦ c k * X k S := .of_norm
    (((hcomm.comp_injective (Prod.mk_right_injective S)).mul_right
      (ρ' ^ (mayaEnergy S))⁻¹).congr fun k ↦ by
        dsimp only [Function.comp_apply]
        rw [norm_mul, mul_assoc, mul_inv_cancel₀ hpow_ne, mul_one])
  have hnorm_le : ‖(∑' k : ℤ, c k • X k) S‖ ≤ ∑' k : ℤ, ‖c k‖ * ‖X k S‖ := by
    rw [heval]
    exact (norm_tsum_le_tsum_norm hrow_k.norm).trans_eq (tsum_congr fun _ ↦ norm_mul _ _)
  exact (mul_le_mul_of_nonneg_right hnorm_le (Real.rpow_nonneg (by linarith) _)).trans_eq
    tsum_mul_right.symm

private lemma summable_psiCLM_energy_pair {z : ℂ} {u : WedgeHilbert} {ρ ρ' : ℝ}
    (hu : HasExpEnergyDecay u ρ) (hρz : ρ⁻¹ < ‖z‖) (hρ'1 : 1 < ρ') (hρ'z : ρ' < ‖z‖⁻¹) :
    Summable fun p : ℤ × LaurentSeries.MayaState ↦
      ‖z ^ p.1‖ * ‖psiCLM ⟨p.1⟩ u p.2‖ * ρ' ^ (mayaEnergy p.2) := by
  have hp_neg (S : LaurentSeries.MayaState) (n : ℕ)
      (hp : (!mayaMem S ⟨-((n : ℤ) + 1)⟩) = true) : (n : ℝ) ≤ mayaEnergy S + 1 := by
    have hk : mayaMem S ⟨-((n : ℤ) + 1)⟩ = false := by simpa using hp
    have hnn := mayaEnergy_nonneg (S.insertSite (halfIntToSite ⟨-((n : ℤ) + 1)⟩))
    rw [halfIntToSite_apply, mayaEnergy_insertSite_eq hk, Int.cast_neg, Int.cast_add,
      Int.cast_natCast, Int.cast_one] at hnn; linarith
  have hs := summable_geom_halfInt_energy hu hρz hρ'1 hρ'z (fun k S ↦ !mayaMem S ⟨k⟩) hp_neg
  let e : ℤ × LaurentSeries.MayaState ≃ ℤ × LaurentSeries.MayaState :=
    ⟨fun p ↦ (p.1, toggleSite p.1 p.2), fun p ↦ (p.1, toggleSite p.1 p.2),
      fun p ↦ Prod.ext rfl (toggleSite_involutive p.1 p.2),
      fun p ↦ Prod.ext rfl (toggleSite_involutive p.1 p.2)⟩
  have he_app (p : ℤ × LaurentSeries.MayaState) : e p = (p.1, toggleSite p.1 p.2) := rfl
  refine ((e.summable_iff (f := fun q : ℤ × LaurentSeries.MayaState ↦
      if (!mayaMem q.2 ⟨q.1⟩) = true then
        ‖z‖ ^ q.1 * ‖u q.2‖ * ρ' ^ (mayaEnergy q.2 + (q.1 : ℝ) + 1 / 2)
      else 0)).mpr hs).congr fun p ↦ ?_
  dsimp only [Function.comp_apply]; rw [he_app, psiCLM_apply_eval, norm_zpow]
  cases h1 : mayaMem p.2 ⟨p.1⟩
  · have hi : mayaMem (p.2.insertSite (halfIntToSite ⟨p.1⟩)) ⟨p.1⟩ = true := by
      rw [mayaMem_def]; exact LaurentSeries.MayaState.occ_insertSite_self p.2 _
    simp only [toggleSite, h1, Bool.false_eq_true, ↓reduceIte, hi, Bool.not_true, norm_zero,
      mul_zero, zero_mul]
  · have he : mayaMem (p.2.eraseSite (halfIntToSite ⟨p.1⟩)) ⟨p.1⟩ = false := by
      rw [mayaMem_def]; exact LaurentSeries.MayaState.occ_eraseSite_self p.2 _
    rw [halfIntToSite_apply] at he
    simp only [toggleSite, h1, ↓reduceIte, halfIntToSite_apply, he, Bool.not_false,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mayaEnergy_eraseSite_eq h1]
    congr 2; ring

private lemma summable_psiStarCLM_energy_pair {w : ℂ} {u : WedgeHilbert} {ρ ρ' : ℝ}
    (hu : HasExpEnergyDecay u ρ) (hρw : ρ⁻¹ < ‖w‖) (hρ'1 : 1 < ρ') (hρ'w : ρ' < ‖w‖⁻¹) :
    Summable fun p : ℤ × LaurentSeries.MayaState ↦
      ‖w ^ (-p.1)‖ * ‖psiStarCLM ⟨p.1⟩ u p.2‖ * ρ' ^ (mayaEnergy p.2) := by
  have hp_neg (S : LaurentSeries.MayaState) (n : ℕ)
      (hp : mayaMem S ⟨-(-((n : ℤ) + 1))⟩ = true) : (n : ℝ) ≤ mayaEnergy S + 1 := by
    rw [neg_neg] at hp
    have hnn := mayaEnergy_nonneg (S.eraseSite (halfIntToSite ⟨((n : ℤ) + 1)⟩))
    rw [halfIntToSite_apply, mayaEnergy_eraseSite_eq hp, Int.cast_add, Int.cast_natCast,
      Int.cast_one] at hnn; linarith
  have hs := summable_geom_halfInt_energy hu hρw hρ'1 hρ'w (fun k S ↦ mayaMem S ⟨-k⟩) hp_neg
  let e : ℤ × LaurentSeries.MayaState ≃ ℤ × LaurentSeries.MayaState :=
    ⟨fun p ↦ (-p.1, toggleSite p.1 p.2), fun q ↦ (-q.1, toggleSite (-q.1) q.2),
      fun p ↦ Prod.ext (neg_neg p.1) (by dsimp only; rw [neg_neg, toggleSite_involutive]),
      fun q ↦ Prod.ext (neg_neg q.1) (by dsimp only; rw [toggleSite_involutive])⟩
  have he_app (p : ℤ × LaurentSeries.MayaState) : e p = (-p.1, toggleSite p.1 p.2) := rfl
  have hs' := (e.summable_iff (f := fun q : ℤ × LaurentSeries.MayaState ↦
      if mayaMem q.2 ⟨-q.1⟩ = true then
        ‖w‖ ^ q.1 * ‖u q.2‖ * ρ' ^ (mayaEnergy q.2 + (q.1 : ℝ) + 1 / 2)
      else 0)).mpr hs
  refine hs'.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity)
    (Real.rpow_nonneg (by linarith) _)) fun p ↦ ?_
  dsimp only [Function.comp_apply]; rw [he_app, psiStarCLM_apply_eval, norm_zpow, neg_neg]
  cases h1 : mayaMem p.2 ⟨p.1⟩
  · have hi : mayaMem (p.2.insertSite (halfIntToSite ⟨p.1⟩)) ⟨p.1⟩ = true := by
      rw [mayaMem_def]; exact LaurentSeries.MayaState.occ_insertSite_self p.2 _
    rw [halfIntToSite_apply] at hi
    simp only [toggleSite, h1, Bool.false_eq_true, ↓reduceIte, halfIntToSite_apply, hi,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      mayaEnergy_insertSite_eq h1, Int.cast_neg]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hρ'1.le (by linarith))
      (mul_nonneg (zpow_nonneg (norm_nonneg _) _) (norm_nonneg _))
  · simp only [Bool.true_eq_false, ↓reduceIte, norm_zero, mul_zero, zero_mul]
    split_ifs <;> positivity

/-- Absolute summability of the generating creation series $\tilde{\psi}(z) u$. -/
theorem summable_norm_tildePsiVec {z : ℂ} {u : WedgeHilbert} {ρ : ℝ}
    (hu : HasExpEnergyDecay u ρ) (hρz : ρ⁻¹ < ‖z‖) (hz1 : ‖z‖ < 1) :
    Summable fun k : ℤ ↦ ‖z ^ k • psiCLM ⟨k⟩ u‖ := by
  have hρ1 := ((hasExpEnergyDecay_iff u ρ).mp hu).1
  have hz0 : 0 < ‖z‖ := lt_trans (inv_pos.mpr (by linarith)) hρz
  have hz_inv1 : 1 < ‖z‖⁻¹ := (one_lt_inv₀ hz0).mpr hz1
  exact (summable_norm_series_and_decay (fun k ↦ psiCLM ⟨k⟩ u) (fun k ↦ z ^ k) (by linarith)
    (summable_psiCLM_energy_pair hu hρz (by linarith : 1 < (1 + ‖z‖⁻¹) / 2) (by linarith))).1

/-- Summability of the generating creation series $\tilde{\psi}(z) u$. -/
theorem summable_tildePsiVec {z : ℂ} {u : WedgeHilbert} {ρ : ℝ}
    (hu : HasExpEnergyDecay u ρ) (hρz : ρ⁻¹ < ‖z‖) (hz1 : ‖z‖ < 1) :
    Summable fun k : ℤ ↦ z ^ k • psiCLM ⟨k⟩ u :=
  .of_norm (summable_norm_tildePsiVec hu hρz hz1)

/-- Preservation of exponential energy decay by $\tilde{\psi}(z)$. -/
theorem hasExpEnergyDecay_tildePsiVec {z : ℂ} {u : WedgeHilbert} {ρ ρ' : ℝ}
    (hu : HasExpEnergyDecay u ρ) (hρz : ρ⁻¹ < ‖z‖) (hρ'1 : 1 < ρ') (hρ'z : ρ' < ‖z‖⁻¹) :
    HasExpEnergyDecay (tildePsiVec z u) ρ' := by
  rw [tildePsiVec_def]; exact (summable_norm_series_and_decay (fun k ↦ psiCLM ⟨k⟩ u) (fun k ↦ z ^ k)
    hρ'1 (summable_psiCLM_energy_pair hu hρz hρ'1 hρ'z)).2

/-- Absolute summability of the generating annihilation series $\tilde{\psi}^*(w) u$. -/
theorem summable_norm_tildePsiStarVec {w : ℂ} {u : WedgeHilbert} {ρ : ℝ}
    (hu : HasExpEnergyDecay u ρ) (hρw : ρ⁻¹ < ‖w‖) (hw1 : ‖w‖ < 1) :
    Summable fun k : ℤ ↦ ‖w ^ (-k) • psiStarCLM ⟨k⟩ u‖ := by
  have hρ1 := ((hasExpEnergyDecay_iff u ρ).mp hu).1
  have hw0 : 0 < ‖w‖ := lt_trans (inv_pos.mpr (by linarith)) hρw
  have hw_inv1 : 1 < ‖w‖⁻¹ := (one_lt_inv₀ hw0).mpr hw1
  exact (summable_norm_series_and_decay (fun k ↦ psiStarCLM ⟨k⟩ u) (fun k ↦ w ^ (-k)) (by linarith)
    (summable_psiStarCLM_energy_pair hu hρw (by linarith : 1 < (1 + ‖w‖⁻¹) / 2) (by linarith))).1

/-- Summability of the generating annihilation series $\tilde{\psi}^*(w) u$. -/
theorem summable_tildePsiStarVec {w : ℂ} {u : WedgeHilbert} {ρ : ℝ}
    (hu : HasExpEnergyDecay u ρ) (hρw : ρ⁻¹ < ‖w‖) (hw1 : ‖w‖ < 1) :
    Summable fun k : ℤ ↦ w ^ (-k) • psiStarCLM ⟨k⟩ u :=
  .of_norm (summable_norm_tildePsiStarVec hu hρw hw1)

/-- Preservation of exponential energy decay by $\tilde{\psi}^*(w)$. -/
theorem hasExpEnergyDecay_tildePsiStarVec {w : ℂ} {u : WedgeHilbert} {ρ ρ' : ℝ}
    (hu : HasExpEnergyDecay u ρ) (hρw : ρ⁻¹ < ‖w‖) (hρ'1 : 1 < ρ') (hρ'w : ρ' < ‖w‖⁻¹) :
    HasExpEnergyDecay (tildePsiStarVec w u) ρ' := by
  rw [tildePsiStarVec_def]; exact (summable_norm_series_and_decay (fun k ↦ psiStarCLM ⟨k⟩ u)
    (fun k ↦ w ^ (-k)) hρ'1 (summable_psiStarCLM_energy_pair hu hρw hρ'1 hρ'w)).2

private lemma fockPairing_tildePsiVec_eq_tsum {z : ℂ} {u v : WedgeHilbert}
    (hu : Summable fun k : ℤ ↦ z ^ k • psiCLM ⟨k⟩ u) :
    fockPairing (tildePsiVec z u) v = ∑' k : ℤ, z ^ k * fockPairing (psiCLM ⟨k⟩ u) v := by
  have h := (hu.hasSum.map (fpRightCLM v) (fpRightCLM v).continuous).tsum_eq
  rw [← tildePsiVec_def, fpRightCLM_apply] at h; rw [← h]
  exact tsum_congr fun k ↦ by dsimp only [Function.comp_apply]; rw [fpRightCLM_apply, fp_smul_l]

private lemma fockPairing_tildePsiStarVec_eq_tsum {w : ℂ} {u v : WedgeHilbert}
    (hu : Summable fun k : ℤ ↦ w ^ (-k) • psiStarCLM ⟨k⟩ u) :
    fockPairing (tildePsiStarVec w u) v =
      ∑' k : ℤ, w ^ (-k) * fockPairing (psiStarCLM ⟨k⟩ u) v := by
  have h := (hu.hasSum.map (fpRightCLM v) (fpRightCLM v).continuous).tsum_eq
  rw [← tildePsiStarVec_def, fpRightCLM_apply] at h; rw [← h]
  exact tsum_congr fun k ↦ by dsimp only [Function.comp_apply]; rw [fpRightCLM_apply, fp_smul_l]

/-- Pairing transpose for $\tilde{\psi}(z)$:
$\langle \tilde{\psi}(z) u, v \rangle = \langle u, \tilde{\psi}^*(z^{-1}) v \rangle$. -/
theorem fockPairing_tildePsiVec {z : ℂ} {u v : WedgeHilbert}
    (hu : Summable fun k : ℤ ↦ z ^ k • psiCLM ⟨k⟩ u)
    (hv : Summable fun k : ℤ ↦ (z⁻¹) ^ (-k) • psiStarCLM ⟨k⟩ v) :
    fockPairing (tildePsiVec z u) v = fockPairing u (tildePsiStarVec z⁻¹ v) := by
  rw [fockPairing_tildePsiVec_eq_tsum hu, fockPairing_comm u,
    fockPairing_tildePsiStarVec_eq_tsum hv]
  exact tsum_congr fun k ↦ by rw [inv_zpow', neg_neg, fockPairing_psiCLM_left, fockPairing_comm]

/-- Pairing transpose for $\tilde{\psi}^*(w)$:
$\langle \tilde{\psi}^*(w) u, v \rangle = \langle u, \tilde{\psi}(w^{-1}) v \rangle$. -/
theorem fockPairing_tildePsiStarVec {w : ℂ} {u v : WedgeHilbert}
    (hu : Summable fun k : ℤ ↦ w ^ (-k) • psiStarCLM ⟨k⟩ u)
    (hv : Summable fun k : ℤ ↦ (w⁻¹) ^ k • psiCLM ⟨k⟩ v) :
    fockPairing (tildePsiStarVec w u) v = fockPairing u (tildePsiVec w⁻¹ v) := by
  rw [fockPairing_tildePsiStarVec_eq_tsum hu, fockPairing_comm u,
    fockPairing_tildePsiVec_eq_tsum hv]
  exact tsum_congr fun k ↦ by rw [inv_zpow', fockPairing_psiStarCLM_left, fockPairing_comm]

/-! ### 2. Vertex--fermion commutation and Boson--Fermion correspondence -/

private noncomputable def fpFock (u : WedgeHilbert) : LaurentSeries.FermionFock ℂ →ₗ[ℂ] ℂ :=
  (fpRightCLM u).toLinearMap.comp fockToHilbert

private lemma fpFock_apply (u : WedgeHilbert) (x : LaurentSeries.FermionFock ℂ) :
    fpFock u x = fockPairing u (fockToHilbert x) := by
  dsimp only [fpFock, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [fpRightCLM_apply, fockPairing_comm]

private lemma gammaPlusHomog_mul_shiftOp (t' : ParamSeq)
    (X : ℤ → Module.End ℂ (LaurentSeries.FermionFock ℂ)) (ε : ℂ) (σ : ℤ)
    (hcomm : ∀ (j : ℕ) (m : ℤ),
      alphaEnd (j + 1 : ℤ) * X m = X m * alphaEnd (j + 1 : ℤ) + ε • X (m + σ * (j + 1 : ℤ)))
    (d : ℕ) (m : ℤ) :
    gammaPlusHomog t' d * X m =
      ∑ s ∈ Finset.range (d + 1),
        gammaCoeff s (ε • t') • (X (m + σ * (s : ℤ)) * gammaPlusHomog t' (d - s)) := by
  induction d using Nat.strong_induction_on generalizing m with
  | _ d ih =>
    cases d with
    | zero => simp [gammaPlusHomog_zero, gammaCoeff_zero]
    | succ d =>
      rw [gammaPlusHomog_succ, smul_mul_assoc, Finset.sum_mul]
      let T1 (j s : ℕ) := (((j + 1 : ℂ) * t' (pn j)) * gammaCoeff s (ε • t')) •
        (X (m + σ * (s : ℤ)) * (alphaEnd (j + 1 : ℤ) * gammaPlusHomog t' (d - j - s)))
      let T2 (j s : ℕ) := (((j + 1 : ℂ) * (ε • t') (pn j)) * gammaCoeff s (ε • t')) •
        (X (m + σ * ((s + j + 1 : ℕ) : ℤ)) * gammaPlusHomog t' (d - j - s))
      have hstep : (∑ j ∈ Finset.range (d + 1),
          (((j + 1 : ℂ) * t' (pn j)) • (alphaEnd (j + 1 : ℤ) * gammaPlusHomog t' (d - j))) *
            X m) = (∑ j ∈ Finset.range (d + 1), ∑ s ∈ Finset.range (d - j + 1), T1 j s) +
            ∑ j ∈ Finset.range (d + 1), ∑ s ∈ Finset.range (d - j + 1), T2 j s := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < d + 1 := Finset.mem_range.mp hj
        rw [smul_mul_assoc, mul_assoc, ih (d - j) (by omega) m, Finset.mul_sum, Finset.smul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hidx : m + σ * (s : ℤ) + σ * (j + 1 : ℤ) = m + σ * ((s + j + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [mul_smul_comm, ← mul_assoc, hcomm j _, add_mul (X _ * _), hidx, smul_add, smul_add,
          smul_mul_assoc, smul_smul, smul_smul, smul_smul, mul_assoc (X _)]
        dsimp only [T1, T2]; congr 2; simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hT1 : (∑ j ∈ Finset.range (d + 1), ∑ s ∈ Finset.range (d - j + 1), T1 j s) =
          ∑ r ∈ Finset.range (d + 2),
            (if r ≤ d then ((d + 1 - r : ℕ) : ℂ) * gammaCoeff r (ε • t') else 0) •
              (X (m + σ * (r : ℤ)) * gammaPlusHomog t' (d + 1 - r)) := by
        have hswap : (∑ j ∈ Finset.range (d + 1), ∑ s ∈ Finset.range (d - j + 1), T1 j s) =
            ∑ s ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d - s + 1), T1 j s := by
          rw [Finset.sum_sigma', Finset.sum_sigma']
          exact Finset.sum_bij (fun ⟨j, s⟩ _ ↦ ⟨s, j⟩) (fun ⟨j, s⟩ h ↦ by simp at h ⊢; omega)
            (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
            (fun ⟨s, j⟩ h ↦ ⟨⟨j, s⟩, by simp at h ⊢; omega, rfl⟩) (fun ⟨_, _⟩ _ ↦ rfl)
        rw [hswap, Finset.sum_range_succ (fun r ↦
          (if r ≤ d then ((d + 1 - r : ℕ) : ℂ) * gammaCoeff r (ε • t') else 0) •
            (X (m + σ * (r : ℤ)) * gammaPlusHomog t' (d + 1 - r)))]
        simp only [Nat.not_succ_le_self, ↓reduceIte, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs_le : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_le h]
        have hsum_j : (∑ j ∈ Finset.range (d - s + 1), T1 j s) = gammaCoeff s (ε • t') •
            (X (m + σ * (s : ℤ)) * ∑ j ∈ Finset.range (d - s + 1),
              ((j + 1 : ℂ) * t' (pn j)) •
                (alphaEnd (j + 1 : ℤ) * gammaPlusHomog t' (d - s - j))) := by
          rw [Finset.mul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [T1]
          rw [Nat.sub_right_comm, mul_smul_comm, smul_smul, mul_comm (gammaCoeff _ _)]
        have hgp' : (∑ j ∈ Finset.range (d - s + 1),
            ((j + 1 : ℂ) * t' (pn j)) • (alphaEnd (j + 1 : ℤ) * gammaPlusHomog t' (d - s - j))) =
            ((d - s + 1 : ℕ) : ℂ) • gammaPlusHomog t' (d - s + 1) := by
          rw [gammaPlusHomog_succ t' (d - s), smul_smul]; push_cast
          rw [mul_inv_cancel₀ (Nat.cast_add_one_ne_zero _), one_smul]
        rw [hsum_j, hgp', mul_smul_comm, smul_smul, mul_comm (gammaCoeff s _),
          show d - s + 1 = d + 1 - s by omega]
      have hT2 : (∑ j ∈ Finset.range (d + 1), ∑ s ∈ Finset.range (d - j + 1), T2 j s) =
          ∑ r ∈ Finset.range (d + 2),
            (if r = 0 then (0 : ℂ) else (r : ℂ) * gammaCoeff r (ε • t')) •
              (X (m + σ * (r : ℤ)) * gammaPlusHomog t' (d + 1 - r)) := by
        have hre : (∑ j ∈ Finset.range (d + 1), ∑ s ∈ Finset.range (d - j + 1), T2 j s) =
            ∑ r ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (r + 1),
              (((j + 1 : ℂ) * (ε • t') (pn j)) * gammaCoeff (r - j) (ε • t')) •
                (X (m + σ * ((r + 1 : ℕ) : ℤ)) * gammaPlusHomog t' (d - r)) := by
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_bij (fun ⟨j, s⟩ _ ↦ ⟨j + s, j⟩) (fun ⟨j, s⟩ h ↦ by simp at h ⊢; omega)
            (fun ⟨j₁, s₁⟩ _ ⟨j₂, s₂⟩ _ h ↦ by
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
              have hj : j₁ = j₂ := h.2; subst hj
              have hs : s₁ = s₂ := by omega
              subst hs; rfl)
            (fun ⟨r, j⟩ h ↦ ⟨⟨j, r - j⟩, by simp at h ⊢; omega, by
              simp only [Finset.mem_sigma, Finset.mem_range] at h
              exact Sigma.ext (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp h.2)) (heq_of_eq rfl)⟩)
            (fun ⟨j, s⟩ _ ↦ by
              dsimp only [T2]
              rw [Nat.add_sub_cancel_left, show s + j + 1 = j + s + 1 by ring, Nat.sub_sub])
        rw [hre, Finset.sum_range_succ' (fun r ↦
          (if r = 0 then (0 : ℂ) else (r : ℂ) * gammaCoeff r (ε • t')) •
            (X (m + σ * (r : ℤ)) * gammaPlusHomog t' (d + 1 - r)))]
        simp only [↓reduceIte, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Nat.succ_ne_zero, ↓reduceIte, ← Finset.sum_smul, gammaCoeff_succ r (ε • t')]
        push_cast; rw [mul_inv_cancel_left₀ (Nat.cast_add_one_ne_zero r)]
      rw [hstep, hT1, hT2, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_le : r ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [← add_smul, smul_smul]; refine congrArg (· • _) ?_
      have hcoeff : (if r ≤ d then ((d + 1 - r : ℕ) : ℂ) * gammaCoeff r (ε • t') else 0) +
          (if r = 0 then (0 : ℂ) else (r : ℂ) * gammaCoeff r (ε • t')) =
          (d + 1 : ℂ) * gammaCoeff r (ε • t') := by
        split_ifs with h1 h2 <;> try omega
        · subst h2; simp
        · rw [← add_mul]; exact congrArg (· * _) (by exact_mod_cast Nat.sub_add_cancel hr_le)
        · rw [show r = d + 1 by omega]; push_cast; simp
      rw [hcoeff, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero d), one_mul]

private lemma gammaPlusEnd_shiftOp_fermBasis (t' : ParamSeq)
    (X : ℤ → Module.End ℂ (LaurentSeries.FermionFock ℂ)) (ε : ℂ) (σ : ℤ) (hσ_sq : σ * σ = 1)
    (hcomm : ∀ (j : ℕ) (m : ℤ),
      alphaEnd (j + 1 : ℤ) * X m = X m * alphaEnd (j + 1 : ℤ) + ε • X (m + σ * (j + 1 : ℤ)))
    (hE : ∀ (S : LaurentSeries.MayaState) (m : ℤ) (S' : LaurentSeries.MayaState),
      S' ∈ (X m (Finsupp.single S 1)).support →
        mayaEnergy S' = mayaEnergy S - (σ : ℝ) * (m : ℝ) - (σ : ℝ) / 2)
    (k : ℤ) (T : LaurentSeries.MayaState) :
    let N : ℕ := 2 * ⌊mayaEnergy T⌋₊ + k.natAbs + 2
    gammaPlusEnd t' (X k (LaurentSeries.fermBasis ℂ T)) =
      ∑ s ∈ Finset.range (N + 1), gammaCoeff s (ε • t') •
        X (k + σ * (s : ℤ)) (gammaPlusEnd t' (LaurentSeries.fermBasis ℂ T)) ∧
      (∀ s : ℕ, N < s →
        X (k + σ * (s : ℤ)) (gammaPlusEnd t' (LaurentSeries.fermBasis ℂ T)) = 0) := by
  intro N
  have hσ_cases : σ = 1 ∨ σ = -1 := by
    rcases mul_eq_zero.mp (by linear_combination hσ_sq : (σ - 1) * (σ + 1) = 0) with h | h <;>
      [left; right] <;> omega
  have hka : -((σ : ℝ) * (k : ℝ)) ≤ (k.natAbs : ℝ) := by
    have hk_abs : -(σ * k) ≤ (k.natAbs : ℤ) := by
      rcases hσ_cases with rfl | rfl
      · simpa [Int.natAbs_neg] using Int.le_natAbs (a := -k)
      · simpa using Int.le_natAbs (a := k)
    simpa using (Int.cast_le (R := ℝ)).mpr hk_abs
  have hσ_bd : -((σ : ℝ) / 2) ≤ 1 / 2 := by rcases hσ_cases with rfl | rfl <;> norm_num
  have hT_bd : ∀ S' ∈ (LaurentSeries.fermBasis ℂ T).support, ⌊mayaEnergy S'⌋₊ ≤ N := by
    intro S' hS'; rw [LaurentSeries.fermBasis_def] at hS'
    have hT := Finsupp.support_single_subset hS'; rw [Finset.mem_singleton] at hT; subst hT; omega
  have hX_bd : ∀ S' ∈ (X k (LaurentSeries.fermBasis ℂ T)).support, ⌊mayaEnergy S'⌋₊ ≤ N := by
    intro S' hS'; rw [LaurentSeries.fermBasis_def] at hS'; rw [hE T k S' hS']
    exact Nat.floor_le_of_le (by
      have hfl := Nat.lt_floor_add_one (mayaEnergy T); push_cast [N]; linarith)
  have hvanish_op (s r : ℕ) (hsr : N < s + r) :
      X (k + σ * (s : ℤ)) (gammaPlusHomog t' r (LaurentSeries.fermBasis ℂ T)) = 0 := by
    rw [LaurentSeries.fermBasis_def]
    by_cases hr : ⌊mayaEnergy T⌋₊ < r
    · rw [gammaPlusHomog_eq_zero_of_floor_lt t' hr, map_zero]
    · have hr_le : r ≤ ⌊mayaEnergy T⌋₊ := Nat.le_of_not_lt hr
      have hsupp : ∀ S' ∈ (gammaPlusHomog t' r (Finsupp.single T 1)).support,
          X (k + σ * (s : ℤ)) (Finsupp.single S' 1) = 0 := by
        intro S' hS'; by_contra hne
        obtain ⟨S'', hS''⟩ := Finsupp.support_nonempty_iff.mpr hne
        have he1 := mayaEnergy_of_mem_support_gammaPlusHomog t' r hS'
        have he2 := hE S' (k + σ * (s : ℤ)) S'' hS''
        have hnn := mayaEnergy_nonneg S''
        rw [he2, he1] at hnn; push_cast at hnn
        have hσ_r : (σ : ℝ) * (σ : ℝ) = 1 := by exact_mod_cast hσ_sq
        have hfl := Nat.lt_floor_add_one (mayaEnergy T)
        have hsr_r : (N : ℝ) + 1 ≤ (s : ℝ) + (r : ℝ) := by exact_mod_cast hsr
        push_cast [N] at hsr_r
        have hmul : (σ : ℝ) * ((k : ℝ) + (σ : ℝ) * (s : ℝ)) = (σ : ℝ) * (k : ℝ) + (s : ℝ) := by
          calc (σ : ℝ) * ((k : ℝ) + (σ : ℝ) * (s : ℝ))
              = (σ : ℝ) * (k : ℝ) + ((σ : ℝ) * (σ : ℝ)) * (s : ℝ) := by ring
            _ = (σ : ℝ) * (k : ℝ) + (s : ℝ) := by rw [hσ_r, one_mul]
        linarith
      rw [← Finsupp.sum_single (gammaPlusHomog t' r (Finsupp.single T 1)), map_finsuppSum]
      refine Finset.sum_eq_zero fun S' hS' ↦ ?_
      have hs1 : Finsupp.single S' ((gammaPlusHomog t' r (Finsupp.single T 1)) S') =
          (gammaPlusHomog t' r (Finsupp.single T 1)) S' • Finsupp.single S' (1 : ℂ) := by simp
      dsimp only; rw [hs1, map_smul, hsupp S' hS', smul_zero]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [gammaPlusEnd_eq_sum_range t' _ hX_bd, gammaPlusEnd_eq_sum_range t' _ hT_bd]
    simp_rw [← mul_apply_eq_comp, gammaPlusHomog_mul_shiftOp t' X ε σ hcomm,
      LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp, map_sum, Finset.smul_sum]
    have hsplit : (∑ s ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (N + 1),
        gammaCoeff s (ε • t') •
          X (k + σ * (s : ℤ)) (gammaPlusHomog t' r (LaurentSeries.fermBasis ℂ T))) =
        ∑ s ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (N - s + 1),
          gammaCoeff s (ε • t') •
            X (k + σ * (s : ℤ)) (gammaPlusHomog t' r (LaurentSeries.fermBasis ℂ T)) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_lt : s < N + 1 := Finset.mem_range.mp hs
      rw [← Finset.sum_subset (Finset.range_mono (by omega : N - s + 1 ≤ N + 1))]
      intro r hr1 hr2; rw [Finset.mem_range] at hr1 hr2; rw [hvanish_op s r (by omega), smul_zero]
    rw [hsplit, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun ⟨r, s⟩ _ ↦ ⟨s, r - s⟩)
      (fun ⟨r, s⟩ h ↦ by simp at h ⊢; omega)
      (fun ⟨r₁, s₁⟩ h₁ ⟨r₂, s₂⟩ h₂ h ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        have hs : s₁ = s₂ := h.1; subst hs
        have hr : r₁ = r₂ := by have := h.2; omega
        subst hr; rfl)
      (fun ⟨s, r⟩ h ↦ ⟨⟨s + r, s⟩, by simp at h ⊢; omega, by
        simp only [Finset.mem_sigma, Finset.mem_range] at h
        exact Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left s r))⟩)
      (fun ⟨_, _⟩ _ ↦ rfl)
  · rw [gammaPlusEnd_eq_sum_range t' _ hT_bd, map_sum]
    exact Finset.sum_eq_zero fun r hr ↦ hvanish_op s r (by rw [Finset.mem_range] at hr; omega)

private lemma gammaPlusEnd_psiStarEnd_fp (u : WedgeHilbert) (t' : ParamSeq) (k : ℤ)
    (T : LaurentSeries.MayaState) :
    fpFock u (gammaPlusEnd t' (psiStarEnd ⟨k⟩ (LaurentSeries.fermBasis ℂ T))) =
      ∑' s : ℕ, gammaCoeff s (-t') *
        fockPairing (psiCLM ⟨k + (s : ℤ)⟩ u)
          (fockToHilbert (gammaPlusEnd t' (LaurentSeries.fermBasis ℂ T))) := by
  have hcomm (j : ℕ) (m : ℤ) : alphaEnd (j + 1 : ℤ) * psiStarEnd ⟨m⟩ =
      psiStarEnd ⟨m⟩ * alphaEnd (j + 1 : ℤ) + (-1 : ℂ) • psiStarEnd ⟨m + 1 * (j + 1 : ℤ)⟩ := by
    have hlie := lie_alphaEnd_psiStarEnd (j + 1 : ℤ) ⟨m⟩
    have had : (⟨m⟩ : HalfInt).addInt (j + 1 : ℤ) = ⟨m + 1 * (j + 1 : ℤ)⟩ :=
      HalfInt.ext (by simp)
    rw [Ring.lie_def, sub_eq_iff_eq_add] at hlie; rw [hlie, add_comm, had, neg_one_smul]
  have hE (S : LaurentSeries.MayaState) (m : ℤ) (S' : LaurentSeries.MayaState)
      (hS' : S' ∈ (psiStarEnd ⟨m⟩ (Finsupp.single S 1)).support) :
      mayaEnergy S' = mayaEnergy S - ((1 : ℤ) : ℝ) * (m : ℝ) - ((1 : ℤ) : ℝ) / 2 := by
    rw [psiStarEnd_single] at hS'; split_ifs at hS' with hm
    · rw [Finsupp.smul_single] at hS'
      have hS := Finset.mem_singleton.mp (Finsupp.support_single_subset hS'); subst hS
      rw [halfIntToSite_apply, mayaEnergy_eraseSite_eq hm]; push_cast; ring
    · simp at hS'
  have hres := gammaPlusEnd_shiftOp_fermBasis t' (fun m ↦ psiStarEnd ⟨m⟩) (-1) 1 rfl hcomm hE k T
  dsimp only at hres; rw [hres.1, map_sum, neg_one_smul, tsum_eq_sum]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, smul_eq_mul, fpFock_apply, fockToHilbert_psiStarEnd, fockPairing_psiCLM_left,
      one_mul]
  · intro s hs; rw [Finset.mem_range, not_lt] at hs
    have h0 := hres.2 s (by omega); rw [one_mul] at h0
    rw [fockPairing_psiCLM_left, ← fockToHilbert_psiStarEnd, h0, map_zero, fockPairing_comm,
      ← fpRightCLM_apply, map_zero, mul_zero]

private lemma gammaPlusEnd_psiEnd_fp (u : WedgeHilbert) (t' : ParamSeq) (k : ℤ)
    (T : LaurentSeries.MayaState) :
    fpFock u (gammaPlusEnd t' (psiEnd ⟨k⟩ (LaurentSeries.fermBasis ℂ T))) =
      ∑' s : ℕ, gammaCoeff s t' *
        fockPairing (psiStarCLM ⟨k - (s : ℤ)⟩ u)
          (fockToHilbert (gammaPlusEnd t' (LaurentSeries.fermBasis ℂ T))) := by
  have hcomm (j : ℕ) (m : ℤ) : alphaEnd (j + 1 : ℤ) * psiEnd ⟨m⟩ =
      psiEnd ⟨m⟩ * alphaEnd (j + 1 : ℤ) + (1 : ℂ) • psiEnd ⟨m + (-1) * (j + 1 : ℤ)⟩ := by
    have hlie := lie_alphaEnd_psiEnd (j + 1 : ℤ) ⟨m⟩
    have had : (⟨m⟩ : HalfInt).addInt (-(j + 1 : ℤ)) = ⟨m + (-1) * (j + 1 : ℤ)⟩ :=
      HalfInt.ext (by simp)
    rw [Ring.lie_def, sub_eq_iff_eq_add] at hlie; rw [hlie, add_comm, had, one_smul]
  have hE (S : LaurentSeries.MayaState) (m : ℤ) (S' : LaurentSeries.MayaState)
      (hS' : S' ∈ (psiEnd ⟨m⟩ (Finsupp.single S 1)).support) :
      mayaEnergy S' = mayaEnergy S - ((-1 : ℤ) : ℝ) * (m : ℝ) - ((-1 : ℤ) : ℝ) / 2 := by
    rw [psiEnd_single] at hS'; split_ifs at hS' with hm
    · rw [Finsupp.smul_single] at hS'
      have hS := Finset.mem_singleton.mp (Finsupp.support_single_subset hS'); subst hS
      rw [halfIntToSite_apply, mayaEnergy_insertSite_eq hm]; push_cast; ring
    · simp at hS'
  have hres := gammaPlusEnd_shiftOp_fermBasis t' (fun m ↦ psiEnd ⟨m⟩) 1 (-1) rfl hcomm hE k T
  dsimp only at hres; rw [hres.1, map_sum, one_smul, tsum_eq_sum]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, smul_eq_mul, fpFock_apply, fockToHilbert_psiEnd, fockPairing_psiStarCLM_left,
      neg_one_mul, ← sub_eq_add_neg]
  · intro s hs; rw [Finset.mem_range, not_lt] at hs
    have h0 := hres.2 s (by omega); rw [neg_one_mul, ← sub_eq_add_neg] at h0
    rw [fockPairing_psiStarCLM_left, ← fockToHilbert_psiEnd, h0, map_zero, fockPairing_comm,
      ← fpRightCLM_apply, map_zero, mul_zero]

private lemma tsum_zpow_mul_gammaCoeff {s' : ParamSeq} {R : ℝ} {z : ℂ}
    (hs' : HasAnalyticRadius s' R) (hR : R⁻¹ < ‖z‖) (hz1 : ‖z‖ < 1) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) (a : ℤ → ℂ) (ha : Summable fun m : ℤ ↦ ‖z ^ (σ * m) * a m‖) :
    (∑' k : ℤ, z ^ (σ * k) * ∑' s : ℕ, gammaCoeff s s' * a (k + σ * (s : ℤ))) =
      gammaFn z⁻¹ s' * ∑' m : ℤ, z ^ (σ * m) * a m := by
  obtain ⟨hR1, _⟩ := (hasAnalyticRadius_def s' R).mp hs'
  have hz0 : 0 < ‖z‖ := lt_trans (inv_pos.mpr (by linarith)) hR
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz0.ne'
  have hz_inv_lt_R : ‖z‖⁻¹ < R := (inv_lt_comm₀ (by linarith) hz0).mp hR
  have h1_lt_inv : 1 < ‖z‖⁻¹ := (one_lt_inv₀ hz0).mpr hz1
  let r_t : ℝ := (‖z‖⁻¹ + R) / 2
  obtain ⟨C, _, hgc⟩ :=
    norm_gammaCoeff_le hs' (ρ := r_t) (by dsimp [r_t]; linarith) (by dsimp [r_t]; linarith)
  have hgamma : HasSum (fun s : ℕ ↦ gammaCoeff s s' * (z⁻¹) ^ s) (gammaFn z⁻¹ s') :=
    hasSum_gammaCoeff hs' (by simpa [norm_inv] using hz_inv_lt_R)
  have hgamma_norm : Summable fun s : ℕ ↦ ‖gammaCoeff s s' * (z⁻¹) ^ s‖ := by
    have hq : ‖z‖⁻¹ / r_t < 1 :=
      (div_lt_one (by dsimp [r_t]; linarith)).mpr (by dsimp [r_t]; linarith)
    refine ((summable_geometric_of_lt_one (by positivity) hq).mul_left C).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    calc ‖gammaCoeff s s' * (z⁻¹) ^ s‖
        = ‖gammaCoeff s s'‖ * (‖z‖⁻¹) ^ s := by rw [norm_mul, norm_pow, norm_inv]
      _ ≤ (C * r_t ^ (-(s : ℤ))) * (‖z‖⁻¹) ^ s := mul_le_mul_of_nonneg_right (hgc s) (by positivity)
      _ = C * (‖z‖⁻¹ / r_t) ^ s := by
          rw [zpow_neg, zpow_natCast, div_pow (‖z‖⁻¹) r_t s, div_eq_mul_inv (‖z‖⁻¹ ^ s),
            mul_assoc, mul_comm (r_t ^ s)⁻¹]
  let F : ℤ × ℕ → ℂ := fun p ↦ (z ^ (σ * p.1) * a p.1) * (gammaCoeff p.2 s' * (z⁻¹) ^ p.2)
  have hF_norm : Summable fun p : ℤ × ℕ ↦ ‖F p‖ :=
    (ha.mul_of_nonneg hgamma_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
      fun p ↦ (norm_mul _ _).symm
  let e : ℤ × ℕ ≃ ℤ × ℕ :=
    ⟨fun p ↦ (p.1 + σ * (p.2 : ℤ), p.2), fun p ↦ (p.1 - σ * (p.2 : ℤ), p.2),
      fun p ↦ Prod.ext (by ring) rfl, fun p ↦ Prod.ext (by ring) rfl⟩
  have he_app (k : ℤ) (s : ℕ) : e (k, s) = (k + σ * (s : ℤ), s) := rfl
  have hG : Summable fun p : ℤ × ℕ ↦ F (e p) := .of_norm ((e.summable_iff).mpr hF_norm)
  calc (∑' k : ℤ, z ^ (σ * k) * ∑' s : ℕ, gammaCoeff s s' * a (k + σ * (s : ℤ)))
      = ∑' k : ℤ, ∑' s : ℕ, F (e (k, s)) := by
        refine tsum_congr fun k ↦ ?_; rw [← tsum_mul_left]; refine tsum_congr fun s ↦ ?_
        rw [he_app]; dsimp only [F]
        have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> rfl
        have hexp : σ * (k + σ * (s : ℤ)) = σ * k + (s : ℤ) := by
          calc σ * (k + σ * (s : ℤ)) = σ * k + (σ * σ) * (s : ℤ) := by ring
            _ = σ * k + (s : ℤ) := by rw [hσ2, one_mul]
        have hzpow : z ^ (σ * (k + σ * (s : ℤ))) * (z⁻¹) ^ s = z ^ (σ * k) := by
          rw [hexp, zpow_add₀ hz_ne, zpow_natCast, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz_ne,
            one_pow, mul_one]
        rw [← hzpow]; ring
    _ = ∑' p : ℤ × ℕ, F (e p) :=
        (hG.tsum_prod' (fun k ↦ hG.comp_injective (Prod.mk_right_injective k))).symm
    _ = ∑' p : ℤ × ℕ, F p := e.tsum_eq F
    _ = (∑' m : ℤ, z ^ (σ * m) * a m) * ∑' s : ℕ, gammaCoeff s s' * (z⁻¹) ^ s :=
        (tsum_mul_tsum_of_summable_norm ha hgamma_norm).symm
    _ = gammaFn z⁻¹ s' * ∑' m : ℤ, z ^ (σ * m) * a m := by rw [hgamma.tsum_eq, mul_comm]

private lemma gammaMinus_comm_radii {t' : ParamSeq} {R ρ : ℝ} {z : ℂ} {u : WedgeHilbert}
    (ht' : HasAnalyticRadius t' R) (hu : HasExpEnergyDecay u ρ)
    (hR : R⁻¹ < ‖z‖) (hρ : (Real.sqrt ρ)⁻¹ < ‖z‖) (hz1 : ‖z‖ < 1) :
    ρ⁻¹ < ‖z‖ ∧ ∃ ρ' : ℝ, ρ'⁻¹ < ‖z‖ ∧ HasExpEnergyDecay (gammaMinusVec t' u) ρ' := by
  have hR1 := ((hasAnalyticRadius_def t' R).mp ht').1
  have hρ1 := ((hasExpEnergyDecay_iff u ρ).mp hu).1
  have hz0 : 0 < ‖z‖ := lt_trans (inv_pos.mpr (by linarith)) hR
  have hz_inv_lt_sq : ‖z‖⁻¹ < Real.sqrt ρ :=
    (inv_lt_comm₀ (Real.sqrt_pos.mpr (by linarith)) hz0).mp hρ
  have hsq_le : Real.sqrt ρ ≤ ρ :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
  have hρz : ρ⁻¹ < ‖z‖ := (inv_lt_comm₀ (by linarith) hz0).mpr (hz_inv_lt_sq.trans_le hsq_le)
  have hmin : ‖z‖⁻¹ < min (Real.sqrt ρ) R :=
    lt_min hz_inv_lt_sq ((inv_lt_comm₀ (by linarith) hz0).mp hR)
  let ρ' : ℝ := (‖z‖⁻¹ + min (Real.sqrt ρ) R) / 2
  have h1_lt_inv : 1 < ‖z‖⁻¹ := (one_lt_inv₀ hz0).mpr hz1
  have hρ'z : ρ'⁻¹ < ‖z‖ := by
    rw [inv_lt_comm₀ (by dsimp [ρ']; linarith) hz0]; dsimp [ρ']; linarith
  exact ⟨hρz, ρ', hρ'z, hasExpEnergyDecay_gammaMinusVec ht' hu
    (by dsimp [ρ']; linarith) (by dsimp [ρ']; linarith)⟩

/-- Vertex--fermion commutation for $\tilde{\psi}(z)$:
$\tilde{\psi}(z) \Gamma_-(t') u = \Gamma(z^{-1}; -t') \Gamma_-(t') \tilde{\psi}(z) u$. -/
theorem tildePsiVec_gammaMinusVec {t' : ParamSeq} {R ρ : ℝ} {z : ℂ} {u : WedgeHilbert}
    (ht' : HasAnalyticRadius t' R) (hu : HasExpEnergyDecay u ρ)
    (hR : R⁻¹ < ‖z‖) (hρ : (Real.sqrt ρ)⁻¹ < ‖z‖) (hz1 : ‖z‖ < 1) :
    tildePsiVec z (gammaMinusVec t' u) =
      gammaFn z⁻¹ (-t') • gammaMinusVec t' (tildePsiVec z u) := by
  obtain ⟨hρz, ρ', hρ'z, hdec_gu⟩ := gammaMinus_comm_radii ht' hu hR hρ hz1
  have hρ1 := ((hasExpEnergyDecay_iff u ρ).mp hu).1
  have hz0 : 0 < ‖z‖ := lt_trans (inv_pos.mpr (by linarith)) hρz
  have h1_lt_inv : 1 < ‖z‖⁻¹ := (one_lt_inv₀ hz0).mpr hz1
  have hdec_pu := hasExpEnergyDecay_tildePsiVec hu hρz
    (by linarith : 1 < (1 + ‖z‖⁻¹) / 2) (by linarith : (1 + ‖z‖⁻¹) / 2 < ‖z‖⁻¹)
  ext T
  rw [← fockPairing_wedgeBasis_right _ T,
    fockPairing_tildePsiVec_eq_tsum (summable_tildePsiVec hdec_gu hρ'z hz1),
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    ← fockPairing_wedgeBasis_right (gammaMinusVec t' (tildePsiVec z u)) T,
    ← fockToHilbert_fermBasis T, fockPairing_gammaMinusVec_gammaPlusEnd ht' hdec_pu,
    fockPairing_tildePsiVec_eq_tsum (summable_tildePsiVec hu hρz hz1)]
  let y_T := fockToHilbert (gammaPlusEnd t' (LaurentSeries.fermBasis ℂ T))
  have hm : Summable fun m : ℤ ↦ ‖z ^ ((1 : ℤ) * m) * fockPairing (psiCLM ⟨m⟩ u) y_T‖ := by
    refine ((summable_norm_tildePsiVec hu hρz hz1).mul_right ‖y_T‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [one_mul, ← fp_smul_l]; exact norm_fockPairing_le _ _
  calc (∑' k : ℤ, z ^ k * fockPairing (psiCLM ⟨k⟩ (gammaMinusVec t' u))
          (fockToHilbert (LaurentSeries.fermBasis ℂ T)))
      = ∑' k : ℤ, z ^ ((1 : ℤ) * k) * ∑' s : ℕ, gammaCoeff s (-t') *
          fockPairing (psiCLM ⟨k + (1 : ℤ) * (s : ℤ)⟩ u) y_T := by
        refine tsum_congr fun k ↦ ?_
        rw [one_mul, fockPairing_psiCLM_left, ← fockToHilbert_psiStarEnd,
          fockPairing_gammaMinusVec_gammaPlusEnd ht' hu, ← fpFock_apply,
          gammaPlusEnd_psiStarEnd_fp]
        simp only [one_mul]; rfl
    _ = gammaFn z⁻¹ (-t') * ∑' m : ℤ, z ^ m * fockPairing (psiCLM ⟨m⟩ u) y_T := by
        simpa only [one_mul] using tsum_zpow_mul_gammaCoeff (hasAnalyticRadius_neg ht') hR hz1
          1 (Or.inl rfl) (fun m ↦ fockPairing (psiCLM ⟨m⟩ u) y_T) hm

/-- Vertex--fermion commutation for $\tilde{\psi}^*(w)$:
$\tilde{\psi}^*(w) \Gamma_-(t') u = \Gamma(w^{-1}; t') \Gamma_-(t') \tilde{\psi}^*(w) u$. -/
theorem tildePsiStarVec_gammaMinusVec {t' : ParamSeq} {R ρ : ℝ} {w : ℂ} {u : WedgeHilbert}
    (ht' : HasAnalyticRadius t' R) (hu : HasExpEnergyDecay u ρ)
    (hR : R⁻¹ < ‖w‖) (hρ : (Real.sqrt ρ)⁻¹ < ‖w‖) (hw1 : ‖w‖ < 1) :
    tildePsiStarVec w (gammaMinusVec t' u) =
      gammaFn w⁻¹ t' • gammaMinusVec t' (tildePsiStarVec w u) := by
  obtain ⟨hρw, ρ', hρ'w, hdec_gu⟩ := gammaMinus_comm_radii ht' hu hR hρ hw1
  have hρ1 := ((hasExpEnergyDecay_iff u ρ).mp hu).1
  have hw0 : 0 < ‖w‖ := lt_trans (inv_pos.mpr (by linarith)) hρw
  have h1_lt_inv : 1 < ‖w‖⁻¹ := (one_lt_inv₀ hw0).mpr hw1
  have hdec_pu := hasExpEnergyDecay_tildePsiStarVec hu hρw
    (by linarith : 1 < (1 + ‖w‖⁻¹) / 2) (by linarith : (1 + ‖w‖⁻¹) / 2 < ‖w‖⁻¹)
  ext T
  rw [← fockPairing_wedgeBasis_right _ T,
    fockPairing_tildePsiStarVec_eq_tsum (summable_tildePsiStarVec hdec_gu hρ'w hw1),
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    ← fockPairing_wedgeBasis_right (gammaMinusVec t' (tildePsiStarVec w u)) T,
    ← fockToHilbert_fermBasis T, fockPairing_gammaMinusVec_gammaPlusEnd ht' hdec_pu,
    fockPairing_tildePsiStarVec_eq_tsum (summable_tildePsiStarVec hu hρw hw1)]
  let y_T := fockToHilbert (gammaPlusEnd t' (LaurentSeries.fermBasis ℂ T))
  have hm : Summable fun m : ℤ ↦
      ‖w ^ ((-1 : ℤ) * m) * fockPairing (psiStarCLM ⟨m⟩ u) y_T‖ := by
    refine ((summable_norm_tildePsiStarVec hu hρw hw1).mul_right ‖y_T‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [neg_one_mul, ← fp_smul_l]; exact norm_fockPairing_le _ _
  calc (∑' k : ℤ, w ^ (-k) * fockPairing (psiStarCLM ⟨k⟩ (gammaMinusVec t' u))
          (fockToHilbert (LaurentSeries.fermBasis ℂ T)))
      = ∑' k : ℤ, w ^ ((-1 : ℤ) * k) * ∑' s : ℕ, gammaCoeff s t' *
          fockPairing (psiStarCLM ⟨k + (-1 : ℤ) * (s : ℤ)⟩ u) y_T := by
        refine tsum_congr fun k ↦ ?_
        rw [neg_one_mul, fockPairing_psiStarCLM_left, ← fockToHilbert_psiEnd,
          fockPairing_gammaMinusVec_gammaPlusEnd ht' hu, ← fpFock_apply,
          gammaPlusEnd_psiEnd_fp]
        simp only [neg_one_mul, ← sub_eq_add_neg]; rfl
    _ = gammaFn w⁻¹ t' * ∑' m : ℤ, w ^ (-m) * fockPairing (psiStarCLM ⟨m⟩ u) y_T := by
        simpa only [neg_one_mul] using tsum_zpow_mul_gammaCoeff ht' hR hw1 (-1) (Or.inr rfl)
          (fun m ↦ fockPairing (psiStarCLM ⟨m⟩ u) y_T) hm

private noncomputable def oneRow (d : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun _ : Fin 1 ↦ d) (fun _ _ _ ↦ le_rfl)

private noncomputable def oneCol (d : ℕ) : YoungDiagram := (oneRow d).transpose

private lemma oneRow_rowLen (d j : ℕ) : (oneRow d).rowLen j = if j = 0 then d else 0 := by
  rcases j with _ | j
  · exact YoungDiagram.rowLen_ofRowLensFin _ _ 0
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero j))]
    exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)

private lemma oneRow_colLen_le (d : ℕ) : (oneRow d).colLen 0 ≤ 1 :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

private lemma oneRow_card (d : ℕ) : (oneRow d).card = d :=
  (YoungDiagram.card_ofRowLensFin _ _).trans (Fin.sum_univ_one _)

private lemma eq_oneRow_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) :
    μ = oneRow μ.card := by
  refine YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ ↦ ?_)
  change (i, j) ∈ μ ↔ (i, j) ∈ oneRow μ.card
  rw [YoungDiagram.mem_iff_of_colLen_le_one h,
    YoungDiagram.mem_iff_of_colLen_le_one (oneRow_colLen_le μ.card), oneRow_rowLen,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), YoungDiagram.card_eq_rowLen_of_colLen_le_one h]

private lemma oneCol_rowLen (d j : ℕ) : (oneCol d).rowLen j = if j < d then 1 else 0 := by
  have hmem (k : ℕ) : (j, k) ∈ oneCol d ↔ k = 0 ∧ j < d := by
    rw [oneCol, YoungDiagram.mem_transpose, Prod.swap_prod_mk,
      YoungDiagram.mem_iff_of_colLen_le_one (oneRow_colLen_le d), oneRow_rowLen,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  split_ifs with hj
  · have h0 : 0 < (oneCol d).rowLen j := YoungDiagram.mem_iff_lt_rowLen.mp ((hmem 0).mpr ⟨rfl, hj⟩)
    have h1 : ¬1 < (oneCol d).rowLen j := fun h ↦ by
      have := (hmem 1).mp (YoungDiagram.mem_iff_lt_rowLen.mpr h); omega
    omega
  · by_contra hne
    have := (hmem 0).mp (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)); omega

private lemma oneCol_card (d : ℕ) : (oneCol d).card = d := by
  rw [oneCol, YoungDiagram.card_transpose, oneRow_card]

private lemma eq_oneCol_of_rowLen_le_one {μ : YoungDiagram} (h : μ.rowLen 0 ≤ 1) :
    μ = oneCol μ.card := by
  have hc := μ.card_transpose
  have h1 := eq_oneRow_of_colLen_le_one (by rw [μ.colLen_transpose 0]; exact h)
  calc μ = μ.transpose.transpose := μ.transpose_transpose.symm
    _ = (oneRow μ.transpose.card).transpose := congrArg YoungDiagram.transpose h1
    _ = oneCol μ.card := by rw [hc]; rfl

private lemma mayaState_ext_mayaMem {S₁ S₂ : LaurentSeries.MayaState}
    (h : ∀ x : HalfInt, mayaMem S₁ x = true ↔ mayaMem S₂ x = true) : S₁ = S₂ := by
  refine LaurentSeries.MayaState.ext_occ fun n ↦ ?_
  have hx := h (halfIntToSite.symm n)
  rw [mayaMem_def, mayaMem_def, Equiv.apply_symm_apply] at hx; exact Bool.eq_iff_iff.mpr hx

private lemma gammaCoeff_neg_shiftUnit (r : ℕ) (z : ℂ) :
    gammaCoeff r (-shiftUnit z) = if r = 0 then 1 else if r = 1 then -z else 0 := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases r with _ | _ | m
    · simp
    · simp [gammaCoeff_succ, shiftUnit_apply]
    · rw [gammaCoeff_succ, ite_eq_right_iff.mpr (fun _ ↦ by omega),
        ite_eq_right_iff.mpr (fun _ ↦ by omega)]
      have hterm : (∑ j ∈ Finset.range (m + 2),
          ((j : ℂ) + 1) * (-shiftUnit z) (pn j) *
            gammaCoeff (m + 1 - j) (-shiftUnit z)) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
        · have h1c : gammaCoeff (m + 1 - m) (-shiftUnit z) = -z := by
            rw [show m + 1 - m = 1 by omega, ih 1 (by omega)]; norm_num
          have h1s : (-shiftUnit z) (pn m) = -(z ^ (m + 1) / ((m : ℂ) + 1)) := by
            rw [Pi.neg_apply, shiftUnit_apply]; simp [pn]
          have h1 : ((m : ℂ) + 1) * (-shiftUnit z) (pn m) *
              gammaCoeff (m + 1 - m) (-shiftUnit z) = z ^ (m + 2) := by
            rw [h1c, h1s]; simp only [mul_neg, neg_mul, neg_neg]
            rw [mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero m)]
            ring
          have h0s : (-shiftUnit z) (pn (m + 1)) = -(z ^ (m + 2) / ((↑(m + 1) : ℂ) + 1)) := by
            rw [Pi.neg_apply, shiftUnit_apply]; simp [pn]
          have h0 : ((↑(m + 1) : ℂ) + 1) * (-shiftUnit z) (pn (m + 1)) *
              gammaCoeff (m + 1 - (m + 1)) (-shiftUnit z) = -(z ^ (m + 2)) := by
            rw [Nat.sub_self, gammaCoeff_zero, mul_one, h0s, mul_neg,
              mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero (m + 1))]
          rw [zero_add, h1, h0, add_neg_cancel]
        · intro j hj; have hj_lt : j < m := Finset.mem_range.mp hj
          rw [ih (m + 1 - j) (by omega), ite_eq_right_iff.mpr (fun _ ↦ by omega),
            ite_eq_right_iff.mpr (fun _ ↦ by omega), mul_zero]
      rw [hterm, mul_zero]

private lemma schurSpec_neg_shiftUnit (μ : YoungDiagram) (z : ℂ) :
    schurSpec μ (-shiftUnit z) = if μ.rowLen 0 ≤ 1 then (-z) ^ μ.card else 0 := by
  split_ifs with hrow
  · rcases eq_or_ne μ.card 0 with h0 | hpos
    · have : μ = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.mp h0)
      subst this; have hbot : (⊥ : YoungDiagram).card = 0 := rfl; simp [hbot]
    · have hcol_eq : μ.colLen 0 = μ.card := (YoungDiagram.card_eq_colLen_of_rowLen_le_one hrow).symm
      rw [schurSpec_eq_det_hsymmSpec hcol_eq.le]
      let M : Matrix (Fin μ.card) (Fin μ.card) ℂ := Matrix.of fun i j : Fin μ.card ↦
        hsymmSpec ((μ.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)) (-shiftUnit z)
      have hrow1 (i : Fin μ.card) : μ.rowLen i = 1 := by
        have hi : ((i : ℕ), 0) ∈ μ :=
          YoungDiagram.mem_iff_lt_colLen.mpr (by rw [hcol_eq]; exact i.2)
        have := YoungDiagram.mem_iff_lt_rowLen.mp hi
        have := (μ.rowLen_anti 0 i (Nat.zero_le _)).trans hrow; omega
      have hlt : M.IsLowerTriangular := fun i j hij ↦ by
        have hij' : (i : ℕ) < (j : ℕ) := hij
        dsimp only [M, Matrix.of_apply]
        rw [show (μ.rowLen i : ℤ) - (i : ℤ) + (j : ℤ) =
            ((1 + ((j : ℕ) - (i : ℕ)) : ℕ) : ℤ) by rw [hrow1 i]; omega,
          hsymmSpec_natCast_eq_gammaCoeff, gammaCoeff_neg_shiftUnit,
          ite_eq_right_iff.mpr (fun _ ↦ by omega), ite_eq_right_iff.mpr (fun _ ↦ by omega)]
      rw [Matrix.det_of_isLowerTriangular M hlt]
      have hdiag (i : Fin μ.card) : M i i = -z := by
        dsimp only [M, Matrix.of_apply]
        rw [hrow1 i, show ((1 : ℕ) : ℤ) - (i : ℤ) + (i : ℤ) = ((1 : ℕ) : ℤ) by omega,
          hsymmSpec_natCast_eq_gammaCoeff, gammaCoeff_neg_shiftUnit,
          ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      simp_rw [hdiag, Finset.prod_const, Finset.card_fin]
  · have hrow2 : 2 ≤ μ.rowLen 0 := by omega
    have hcol_pos : 0 < μ.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    rw [schurSpec_eq_det_hsymmSpec le_rfl]
    refine Matrix.det_eq_zero_of_row_eq_zero ⟨0, hcol_pos⟩ fun j ↦ ?_
    dsimp only [Matrix.of_apply]; simp only [Nat.cast_zero, sub_zero]
    rw [show (μ.rowLen 0 : ℤ) + (j : ℤ) = ((μ.rowLen 0 + (j : ℕ) : ℕ) : ℤ) by omega,
      hsymmSpec_natCast_eq_gammaCoeff, gammaCoeff_neg_shiftUnit,
      ite_eq_right_iff.mpr (fun _ ↦ by omega), ite_eq_right_iff.mpr (fun _ ↦ by omega)]

private lemma hasAnalyticRadius_shiftUnit_half {z : ℂ} (hz0 : 0 < ‖z‖) (hz1 : ‖z‖ < 1) :
    HasAnalyticRadius (shiftUnit z) ((1 + ‖z‖⁻¹) / 2) := by
  have h1_inv : 1 < ‖z‖⁻¹ := (one_lt_inv₀ hz0).mpr hz1
  exact hasAnalyticRadius_shiftUnit (by linarith) (by
    rw [mul_div_assoc', mul_add, mul_one, mul_inv_cancel₀ hz0.ne']; linarith)

/-- Boson--Fermion correspondence for $\tilde{\psi}(z)$ on charged vacua (`0 < ‖z‖ < 1`):
$\tilde{\psi}(z) v_m = z^m \Gamma_-(\{z\}) v_{m+1}$. -/
theorem tildePsiVec_vacuumVec {z : ℂ} (hz0 : 0 < ‖z‖) (hz1 : ‖z‖ < 1) (m : ℤ) :
    tildePsiVec z (vacuumVec m) = z ^ m • gammaMinusVac (shiftUnit z) (m + 1) := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz0.ne'
  have hR_sh := hasAnalyticRadius_shiftUnit_half hz0 hz1
  have hρz : (2 * ‖z‖⁻¹)⁻¹ < ‖z‖ := by
    rw [inv_lt_comm₀ (by linarith [inv_pos.mpr hz0]) hz0]; linarith [inv_pos.mpr hz0]
  have hvac : HasExpEnergyDecay (vacuumVec m) (2 * ‖z‖⁻¹) := by
    have h1_inv : 1 < ‖z‖⁻¹ := (one_lt_inv₀ hz0).mpr hz1
    rw [vacuumVec_def]; exact hasExpEnergyDecay_wedgeBasis (by linarith) _
  have hs := summable_tildePsiVec hvac hρz hz1
  ext S; obtain ⟨⟨c, μ⟩, rfl⟩ := mayaStateEquivIntProdYoung.symm.surjective S
  rw [mayaStateEquivIntProdYoung_symm_apply]; dsimp only [Prod.fst, Prod.snd]
  rw [← fockPairing_wedgeBasis_right _ _, fockPairing_tildePsiVec_eq_tsum hs, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, gammaMinusVac_apply hR_sh, schurSpec_shiftUnit]
  have hpsi (k : ℤ) : psiCLM ⟨k⟩ (vacuumVec m) =
      if m ≤ k then wedgeBasis (mayaOfShiftedYoung (m + 1) (oneRow (k - m).toNat)) else 0 := by
    rw [vacuumVec_def, psiCLM_wedgeBasis, mayaMem_chargeVacuum]
    split_ifs with hk hm
    · have hm' : m ≤ k := not_lt.mp (decide_eq_false_iff_not.mp hk)
      have hcnt : (chargeVacuum m).countLt (halfIntToSite ⟨k⟩) = 0 := by
        rw [← zero_add m, ← shiftMaya_chargeVacuum, chargeVacuum_zero, countLt_shiftMaya,
          LaurentSeries.MayaState.vacuum_countLt, halfIntToSite_apply]
        exact Int.toNat_of_nonpos (by dsimp; omega)
      have hst : (chargeVacuum m).insertSite (halfIntToSite ⟨k⟩) =
          mayaOfShiftedYoung (m + 1) (oneRow (k - m).toNat) := by
        refine mayaState_ext_mayaMem fun x ↦ ?_
        rw [mayaMem_def, LaurentSeries.MayaState.occ_insertSite, ← mayaMem_def,
          mayaMem_chargeVacuum, mayaMem_mayaOfShiftedYoung_iff, mem_shiftedSchurConfig_iff]
        simp only [halfIntToSite.apply_eq_iff_eq, HalfInt.ext_iff]
        by_cases hxk : x.toInt = k
        · simp only [hxk, ↓reduceIte, true_iff]
          exact ⟨0, by rw [oneRow_rowLen, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; omega⟩
        · simp only [hxk, ↓reduceIte, decide_eq_true_eq]
          refine ⟨fun hx ↦ ⟨(m - x.toInt).toNat, ?_⟩, ?_⟩
          · rw [oneRow_rowLen, ite_eq_right_iff.mpr (fun _ ↦ by omega)]; omega
          · rintro ⟨j, hj⟩; rw [oneRow_rowLen] at hj; split_ifs at hj <;> omega
      rw [hcnt, pow_zero, one_smul, hst]
    · have hk' : ¬ k < m := decide_eq_false_iff_not.mp hk; omega
    · have hk' : k < m := of_decide_eq_true (Bool.eq_true_of_not_eq_false hk); omega
    · rfl
  by_cases hcm : c = m + 1 ∧ μ.colLen 0 ≤ 1
  · rcases hcm with ⟨rfl, hcol⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_left_iff.mpr (fun h ↦ absurd hcol h)]
    have hμ : μ = oneRow μ.card := eq_oneRow_of_colLen_le_one hcol
    rw [tsum_eq_single (m + (μ.card : ℤ))]
    · rw [hpsi, ite_eq_left_iff.mpr (fun _ ↦ by omega),
        show (m + (μ.card : ℤ) - m).toNat = μ.card by omega, ← hμ, fockPairing_wedgeBasis_left,
        wedgeBasis_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, zpow_add₀ hz_ne,
        zpow_natCast]
    · intro k hk; rw [hpsi]; split_ifs with hmk
      · rw [fockPairing_wedgeBasis_left, wedgeBasis_apply, ite_eq_right (fun heq ↦ by
          apply hk
          have hc := congrArg YoungDiagram.card (mayaOfShiftedYoung_inj.mp heq).2
          rw [oneRow_card] at hc; omega), mul_zero]
      · rw [fockPairing_def]; simp
  · have hrhs0 : (if c = m + 1 then if μ.colLen 0 ≤ 1 then z ^ μ.card else 0 else 0) = 0 := by
      split_ifs with h1 h2 <;> [exact absurd ⟨h1, h2⟩ hcm; rfl; rfl]
    rw [hrhs0, mul_zero]; refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    rw [hpsi]; split_ifs with hmk
    · rw [fockPairing_wedgeBasis_left, wedgeBasis_apply, ite_eq_right (fun heq ↦ by
        obtain ⟨hc, hμ⟩ := mayaOfShiftedYoung_inj.mp heq
        exact hcm ⟨hc.symm, hμ ▸ oneRow_colLen_le _⟩), mul_zero]
    · rw [fockPairing_def]; simp

/-- Boson--Fermion correspondence for $\tilde{\psi}^*(z)$ on charged vacua (`0 < ‖z‖ < 1`):
$\tilde{\psi}^*(z) v_{l+1} = z^{-l} \Gamma_-(-\{z\}) v_l$. -/
theorem tildePsiStarVec_vacuumVec {z : ℂ} (hz0 : 0 < ‖z‖) (hz1 : ‖z‖ < 1) (l : ℤ) :
    tildePsiStarVec z (vacuumVec (l + 1)) = z ^ (-l) • gammaMinusVac (-shiftUnit z) l := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz0.ne'
  have hR_sh := hasAnalyticRadius_neg (hasAnalyticRadius_shiftUnit_half hz0 hz1)
  have hρz : (2 * ‖z‖⁻¹)⁻¹ < ‖z‖ := by
    rw [inv_lt_comm₀ (by linarith [inv_pos.mpr hz0]) hz0]; linarith [inv_pos.mpr hz0]
  have hvac : HasExpEnergyDecay (vacuumVec (l + 1)) (2 * ‖z‖⁻¹) := by
    have h1_inv : 1 < ‖z‖⁻¹ := (one_lt_inv₀ hz0).mpr hz1
    rw [vacuumVec_def]; exact hasExpEnergyDecay_wedgeBasis (by linarith) _
  have hs := summable_tildePsiStarVec hvac hρz hz1
  ext S; obtain ⟨⟨c, μ⟩, rfl⟩ := mayaStateEquivIntProdYoung.symm.surjective S
  rw [mayaStateEquivIntProdYoung_symm_apply]; dsimp only [Prod.fst, Prod.snd]
  rw [← fockPairing_wedgeBasis_right _ _, fockPairing_tildePsiStarVec_eq_tsum hs, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, gammaMinusVac_apply hR_sh, schurSpec_neg_shiftUnit]
  have hpsi (k : ℤ) : psiStarCLM ⟨k⟩ (vacuumVec (l + 1)) =
      if k ≤ l then
        ((-1 : ℂ) ^ (l - k).toNat) • wedgeBasis (mayaOfShiftedYoung l (oneCol (l - k).toNat))
      else 0 := by
    rw [vacuumVec_def, psiStarCLM_wedgeBasis, mayaMem_chargeVacuum]
    split_ifs with hk hl
    · have hl' : k < l + 1 := of_decide_eq_true hk
      have hcnt : (chargeVacuum (l + 1)).countLt (halfIntToSite ⟨k⟩) = (l - k).toNat := by
        rw [← zero_add (l + 1), ← shiftMaya_chargeVacuum, chargeVacuum_zero, countLt_shiftMaya,
          LaurentSeries.MayaState.vacuum_countLt, halfIntToSite_apply]; congr 1; dsimp; omega
      have hst : (chargeVacuum (l + 1)).eraseSite (halfIntToSite ⟨k⟩) =
          mayaOfShiftedYoung l (oneCol (l - k).toNat) := by
        refine mayaState_ext_mayaMem fun x ↦ ?_
        rw [mayaMem_def, LaurentSeries.MayaState.occ_eraseSite, ← mayaMem_def,
          mayaMem_chargeVacuum, mayaMem_mayaOfShiftedYoung_iff, mem_shiftedSchurConfig_iff]
        simp only [halfIntToSite.apply_eq_iff_eq, HalfInt.ext_iff]
        by_cases hxk : x.toInt = k
        · simp only [hxk, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
          intro j hj; rw [oneCol_rowLen] at hj; split_ifs at hj <;> omega
        · simp only [hxk, ↓reduceIte, decide_eq_true_eq]
          refine ⟨fun hxl ↦ ?_, ?_⟩
          · rcases lt_or_gt_of_ne hxk with hlt | hgt
            · by_cases hge : l - (l - k).toNat < x.toInt
              · exact ⟨(l - x.toInt).toNat,
                  by rw [oneCol_rowLen, ite_eq_left_iff.mpr (fun _ ↦ by omega)]; omega⟩
              · exact ⟨(l - x.toInt - 1).toNat,
                  by rw [oneCol_rowLen, ite_eq_right_iff.mpr (fun _ ↦ by omega)]; omega⟩
            · exact ⟨(l - x.toInt).toNat,
                by rw [oneCol_rowLen, ite_eq_left_iff.mpr (fun _ ↦ by omega)]; omega⟩
          · rintro ⟨j, hj⟩; rw [oneCol_rowLen] at hj; split_ifs at hj <;> omega
      rw [hcnt, hst]
    · have hk' : k < l + 1 := of_decide_eq_true hk; omega
    · have hk' : ¬ k < l + 1 := fun h ↦ hk (decide_eq_true h); omega
    · rfl
  by_cases hcl : c = l ∧ μ.rowLen 0 ≤ 1
  · rcases hcl with ⟨hc_eq, hrow⟩; subst c
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_left_iff.mpr (fun h ↦ absurd hrow h)]
    have hμ : μ = oneCol μ.card := eq_oneCol_of_rowLen_le_one hrow
    rw [tsum_eq_single (l - (μ.card : ℤ))]
    · rw [hpsi, ite_eq_left_iff.mpr (fun _ ↦ by omega),
        show (l - (l - (μ.card : ℤ))).toNat = μ.card by omega, ← hμ, fp_smul_l,
        fockPairing_wedgeBasis_left, wedgeBasis_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        mul_one, neg_sub, sub_eq_add_neg, zpow_add₀ hz_ne, zpow_natCast, mul_assoc,
        mul_left_comm (z ^ _), ← mul_pow, mul_neg_one]
    · intro k hk; rw [hpsi]; split_ifs with hkl
      · rw [fp_smul_l, fockPairing_wedgeBasis_left, wedgeBasis_apply, ite_eq_right (fun heq ↦ by
          apply hk
          have hc := congrArg YoungDiagram.card (mayaOfShiftedYoung_inj.mp heq).2
          rw [oneCol_card] at hc; omega), mul_zero, mul_zero]
      · rw [fockPairing_def]; simp
  · have hrhs0 : (if c = l then if μ.rowLen 0 ≤ 1 then (-z) ^ μ.card else 0 else 0) = 0 := by
      split_ifs with h1 h2 <;> [exact absurd ⟨h1, h2⟩ hcl; rfl; rfl]
    rw [hrhs0, mul_zero]; refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    rw [hpsi]; split_ifs with hkl
    · rw [fp_smul_l, fockPairing_wedgeBasis_left, wedgeBasis_apply, ite_eq_right (fun heq ↦ by
        obtain ⟨hc, hμ⟩ := mayaOfShiftedYoung_inj.mp heq
        refine hcl ⟨hc.symm, ?_⟩
        rw [← hμ, oneCol_rowLen]; split_ifs <;> omega), mul_zero, mul_zero]
    · rw [fockPairing_def]; simp

/-- Boson--Fermion correspondence for $\tilde{\psi}(z)$ on dressed charged vacua
(`R⁻¹ < ‖z‖ < 1`):
$\tilde{\psi}(z) \Gamma_-(s') v_m = \Gamma(z^{-1}; -s') z^m \Gamma_-(s' + \{z\}) v_{m+1}$. -/
theorem tildePsiVec_gammaMinusVac {s' : ParamSeq} {R : ℝ} {z : ℂ}
    (hs' : HasAnalyticRadius s' R) (hR : R⁻¹ < ‖z‖) (hz1 : ‖z‖ < 1) (m : ℤ) :
    tildePsiVec z (gammaMinusVac s' m) =
      (gammaFn z⁻¹ (-s') * z ^ m) • gammaMinusVac (s' + shiftUnit z) (m + 1) := by
  have hR1 := ((hasAnalyticRadius_def s' R).mp hs').1
  have hz0 : 0 < ‖z‖ := lt_trans (inv_pos.mpr (by linarith)) hR
  have h1_inv : 1 < ‖z‖⁻¹ := (one_lt_inv₀ hz0).mpr hz1
  let ρ : ℝ := (‖z‖⁻¹ + 1) ^ 2
  have hρ_sq : (Real.sqrt ρ)⁻¹ < ‖z‖ := by
    rw [Real.sqrt_sq (by positivity), inv_lt_comm₀ (by positivity) hz0]; linarith
  have hvac : HasExpEnergyDecay (vacuumVec m) ρ := by
    rw [vacuumVec_def]; exact hasExpEnergyDecay_wedgeBasis (by dsimp [ρ]; nlinarith) _
  have hRz_sh := hasAnalyticRadius_shiftUnit_half hz0 hz1
  have hgm := hasExpEnergyDecay_gammaMinusVac hRz_sh
    (by linarith : 1 < (1 + (1 + ‖z‖⁻¹) / 2) / 2) (by linarith) (m + 1)
  rw [← gammaMinusVec_vacuumVec s' m, tildePsiVec_gammaMinusVec hs' hvac hR hρ_sq hz1,
    tildePsiVec_vacuumVec hz0 hz1 m, gammaMinusVec_smul hs' hgm, smul_smul,
    gammaMinusVac_add hs' hRz_sh]

/-- Boson--Fermion correspondence for $\tilde{\psi}^*(z)$ on dressed charged vacua
(`R⁻¹ < ‖z‖ < 1`):
$\tilde{\psi}^*(z) \Gamma_-(s') v_{l+1} = \Gamma(z^{-1}; s') z^{-l} \Gamma_-(s' - \{z\}) v_l$. -/
theorem tildePsiStarVec_gammaMinusVac {s' : ParamSeq} {R : ℝ} {z : ℂ}
    (hs' : HasAnalyticRadius s' R) (hR : R⁻¹ < ‖z‖) (hz1 : ‖z‖ < 1) (l : ℤ) :
    tildePsiStarVec z (gammaMinusVac s' (l + 1)) =
      (gammaFn z⁻¹ s' * z ^ (-l)) • gammaMinusVac (s' - shiftUnit z) l := by
  have hR1 := ((hasAnalyticRadius_def s' R).mp hs').1
  have hz0 : 0 < ‖z‖ := lt_trans (inv_pos.mpr (by linarith)) hR
  have h1_inv : 1 < ‖z‖⁻¹ := (one_lt_inv₀ hz0).mpr hz1
  let ρ : ℝ := (‖z‖⁻¹ + 1) ^ 2
  have hρ_sq : (Real.sqrt ρ)⁻¹ < ‖z‖ := by
    rw [Real.sqrt_sq (by positivity), inv_lt_comm₀ (by positivity) hz0]; linarith
  have hvac : HasExpEnergyDecay (vacuumVec (l + 1)) ρ := by
    rw [vacuumVec_def]; exact hasExpEnergyDecay_wedgeBasis (by dsimp [ρ]; nlinarith) _
  have hRz_sh := hasAnalyticRadius_neg (hasAnalyticRadius_shiftUnit_half hz0 hz1)
  have hgm := hasExpEnergyDecay_gammaMinusVac hRz_sh
    (by linarith : 1 < (1 + (1 + ‖z‖⁻¹) / 2) / 2) (by linarith) l
  rw [← gammaMinusVec_vacuumVec s' (l + 1),
    tildePsiStarVec_gammaMinusVec hs' hvac hR hρ_sq hz1,
    tildePsiStarVec_vacuumVec hz0 hz1 l, gammaMinusVec_smul hs' hgm, smul_smul,
    ← gammaMinusVac_add hs' hRz_sh, ← sub_eq_add_neg]

end Papers.arxiv_2403_18141
