module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Broderius, Alastair Fletcher, "An
   analogue of Green's Functions for Quasiregular Maps", arXiv:2408.11256v1,
   https://arxiv.org/abs/2408.11256v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11256.EquipotentialTopology

import PaperLib.Topology.JordanCurve.Enclosure
import PaperLib.Topology.JordanCurve.JordanDomainCover
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Continuum
import TauCeti.Topology.Frontier

/-!
# Disconnected Equipotentials Below the Critical Level (Lemma 4.6, Second Part)

Formalization of the sub-critical regime $0 < t < t_0 = G_{K,\theta,c}(0)$ of Lemma 4.6
(`\label{lem:notmandel}`) of Broderius and Fletcher, *An analogue of Green's functions for
quasiregular maps* (`arXiv:2408.11256`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_11256

open Set Filter Topology Metric OnePoint TauCeti
open scoped BigOperators

private noncomputable def equivConnectedComponentsOfHomeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk,
      e.symm_apply_apply]
  right_inv c := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk,
      e.apply_symm_apply]

private lemma card_connectedComponents_of_homeomorph {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) {k : ℕ}
    (hfin : Finite (ConnectedComponents A))
    (hcard : @Nat.card (ConnectedComponents A) = k) :
    ∃ (_ : Finite (ConnectedComponents B)), @Nat.card (ConnectedComponents B) = k := by
  let eqv := equivConnectedComponentsOfHomeomorph e
  exact ⟨Finite.of_equiv _ eqv, (Nat.card_congr eqv.symm).trans hcard⟩

private lemma card_connectedComponents_iUnion_of_closed_disjoint {X : Type*} [TopologicalSpace X]
    {n : ℕ} {F : Fin n → Set X} (hclosed : ∀ i, IsClosed (F i))
    (hdisj : Pairwise (Function.onFun Disjoint F)) (hconn : ∀ i, IsConnected (F i)) :
    ∃ (_ : Finite (ConnectedComponents ↥(⋃ i : Fin n, F i))),
      @Nat.card (ConnectedComponents ↥(⋃ i : Fin n, F i)) = n := by
  let Y := ↥(⋃ i : Fin n, F i)
  let U : Fin n → Set Y := fun i ↦ Subtype.val ⁻¹' (F i)
  have hU_closed : ∀ i, IsClosed (U i) := fun i ↦ (hclosed i).preimage continuous_subtype_val
  have hU_disj : Pairwise (Function.onFun Disjoint U) := fun i j hij ↦
    disjoint_left.mpr fun x hx₁ hx₂ ↦ disjoint_left.mp (hdisj hij) hx₁ hx₂
  have hU_union : ⋃ i, U i = univ := by
    ext x; simp only [U, mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact mem_iUnion.mp x.2
  have hU_conn : ∀ i, IsConnected (U i) := by
    intro i
    obtain ⟨x₀, hx₀⟩ := (hconn i).nonempty
    refine ⟨⟨⟨x₀, mem_iUnion.mpr ⟨i, hx₀⟩⟩, hx₀⟩, ?_⟩
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.mpr (subset_iUnion F i)]
    exact (hconn i).isPreconnected
  have hclopen : ∀ i, IsClopen (U i) :=
    TauCeti.isClopen_of_finite_pairwiseDisjoint_closed_cover hU_closed hU_disj hU_union
  let eqv : ConnectedComponents Y ≃ Fin n :=
    ConnectedComponents.equivOfIsClopenOfIsConnected hclopen hU_disj hU_union hU_conn
  exact ⟨Finite.of_equiv (Fin n) eqv.symm, (Nat.card_congr eqv).trans (Nat.card_fin n)⟩

private noncomputable def homeomorphComplSuperlevelSetSpherical (K θ : ℝ) (c : ℂ) (s : ℝ) :
    ↥(superlevelSet K θ c s)ᶜ ≃ₜ ↥(sphericalSuperlevelSet K θ c s)ᶜ :=
  (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage
    (superlevelSet K θ c s)ᶜ).trans
    (Homeomorph.setCongr (compl_sphericalSuperlevelSet_eq K θ c s).symm)

private lemma card_connectedComponents_compl_of_isFiniteJordanDomain {K θ : ℝ} {c : ℂ} {s : ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hD : Topology.IsFiniteJordanDomain (sphericalSuperlevelSet K θ c s) k) :
    ∃ (_ : Finite (ConnectedComponents ↥(sphericalSuperlevelSet K θ c s)ᶜ))
        (_ : Finite (ConnectedComponents ↥(superlevelSet K θ c s)ᶜ)),
      @Nat.card (ConnectedComponents ↥(sphericalSuperlevelSet K θ c s)ᶜ) = k ∧
      @Nat.card (ConnectedComponents ↥(superlevelSet K θ c s)ᶜ) = k := by
  let D := sphericalSuperlevelSet K θ c s
  rcases Topology.isFiniteJordanDomain_iff.mp hD with
    ⟨hk0, _⟩ | ⟨φ, C, _, hC_jc, _, hC_hull_disj, hcompl_eq⟩
  · omega
  · let F : Fin k → Set (OnePoint ℂ) := fun i ↦ OnePoint.some '' filledHull (C i)
    have hF_eq : (φ '' D)ᶜ = ⋃ i : Fin k, F i := by
      rw [hcompl_eq, Set.image_iUnion]
    have hF_closed : ∀ i, IsClosed (F i) := fun i ↦
      ((hC_jc i).isCompact_filledHull.image OnePoint.continuous_coe).isClosed
    have hF_disj : Pairwise (Function.onFun Disjoint F) := fun i j hij ↦
      Set.disjoint_image_of_injective OnePoint.coe_injective (hC_hull_disj hij)
    have hF_conn : ∀ i, IsConnected (F i) := fun i ↦ by
      dsimp only [F]
      rw [← (hC_jc i).closure_jordanInside]
      exact (hC_jc i).isConnected_jordanInside.closure.image
        OnePoint.some OnePoint.continuous_coe.continuousOn
    obtain ⟨hfin_img, hcard_img⟩ :=
      card_connectedComponents_iUnion_of_closed_disjoint hF_closed hF_disj hF_conn
    rw [← hF_eq] at hfin_img hcard_img
    let eφ : ↥(φ '' D)ᶜ ≃ₜ ↥Dᶜ :=
      ((φ.image Dᶜ).trans (Homeomorph.setCongr (Set.image_compl_eq φ.bijective))).symm
    obtain ⟨hfin_sph, hcard_sph⟩ :=
      card_connectedComponents_of_homeomorph eφ hfin_img hcard_img
    obtain ⟨hfin_pl, hcard_pl⟩ :=
      card_connectedComponents_of_homeomorph
        (homeomorphComplSuperlevelSetSpherical K θ c s).symm hfin_sph hcard_sph
    exact ⟨hfin_sph, hfin_pl, hcard_sph, hcard_pl⟩

/-- **Lemma 4.6 (second part, $0 < t < t_0$)** (`\label{lem:notmandel}`): If
$c \notin \mathcal{M}_{K,\theta}$, $t_0 = G_{K,\theta,c}(0) > 0$, $0 < t < t_0$, and
$m = \lceil \ln(t_0/t)/\ln 2 \rceil \in \mathbb{N}$ (`escapeExponent K θ c t`), then:
1. $U_{K,\theta,c}(t) \cup \{\infty\}$ is open and connected in $\mathbb{C}_\infty$,
   $E_{K,\theta,c}(t)$ has $2^m$ connected components, and both
   $\mathbb{C}_\infty \setminus (U_{K,\theta,c}(t) \cup \{\infty\})$ and
   $\mathbb{C} \setminus U_{K,\theta,c}(t)$ have $2^m$ connected components (so
   $U_{K,\theta,c}(t)$ is $2^m$-connected for every $0 < t < t_0$, including $t = t_0 / 2^m$);
2. whenever $t_0 < 2^m t$ (i.e. $t \ne t_0 / 2^m$), every connected component of $E_{K,\theta,c}(t)$
   is a Jordan curve and $U_{K,\theta,c}(t) \cup \{\infty\}$ is a finite-Jordan-boundary domain of
   connectivity $2^m$. -/
theorem lemma_notmandel_lt {K : ℝ} (hK : 1 < K) (θ : ℝ) {c : ℂ} (hc : c ∉ mandelbrotQR K θ)
    {t : ℝ} (ht : 0 < t) (hlt : t < qrGreen K θ c 0) :
    IsOpen (sphericalSuperlevelSet K θ c t) ∧
      IsConnected (sphericalSuperlevelSet K θ c t) ∧
      (∃ (_ : Finite (ConnectedComponents ↥(equipotentialSet K θ c t)))
          (_ : Finite (ConnectedComponents ↥(sphericalSuperlevelSet K θ c t)ᶜ))
          (_ : Finite (ConnectedComponents ↥(superlevelSet K θ c t)ᶜ)),
        @Nat.card (ConnectedComponents ↥(equipotentialSet K θ c t)) =
          2 ^ escapeExponent K θ c t ∧
        @Nat.card (ConnectedComponents ↥(sphericalSuperlevelSet K θ c t)ᶜ) =
          2 ^ escapeExponent K θ c t ∧
        @Nat.card (ConnectedComponents ↥(superlevelSet K θ c t)ᶜ) =
          2 ^ escapeExponent K θ c t) ∧
      (qrGreen K θ c 0 < (2 : ℝ) ^ escapeExponent K θ c t * t →
        (∀ cc : ConnectedComponents ↥(equipotentialSet K θ c t),
          IsJordanCurve (Subtype.val '' (ConnectedComponents.mk ⁻¹' {cc}))) ∧
        Topology.IsFiniteJordanDomain (sphericalSuperlevelSet K θ c t)
          (2 ^ escapeExponent K θ c t)) := by
  classical
  let t₀ := qrGreen K θ c 0
  have ht₀_pos : 0 < t₀ := lt_trans ht hlt
  have hnonper : ∀ k ≥ 1, (qrQuad K θ c)^[k] 0 ≠ 0 := by
    intro k hk heq
    have hG := qrGreen_iterate_qrQuad' hK θ c k 0
    rw [heq] at hG
    have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ k := one_lt_pow₀ (by norm_num) (by omega)
    nlinarith
  have hstrict_case : ∀ {s : ℝ} (hs : 0 < s) (m : ℕ),
      1 ≤ m → (2 : ℝ) ^ (m - 1) * s < t₀ → t₀ < (2 : ℝ) ^ m * s →
      ∃ (hfin_s : Finite (ConnectedComponents ↥(equipotentialSet K θ c s))),
        @Nat.card (ConnectedComponents ↥(equipotentialSet K θ c s)) = 2 ^ m ∧
        (∀ cc : ConnectedComponents ↥(equipotentialSet K θ c s),
          IsJordanCurve (Subtype.val '' (ConnectedComponents.mk ⁻¹' {cc}))) ∧
        Topology.IsFiniteJordanDomain (sphericalSuperlevelSet K θ c s) (2 ^ m) := by
    intro s hs m hm1 hm_lo hm_hi
    have h2ms_pos : 0 < (2 : ℝ) ^ m * s := mul_pos (by positivity) hs
    obtain ⟨hC, _, _⟩ := equipotentialSet_isJordanCurve_of_crit_lt hK θ c h2ms_pos hm_hi
    have hcrit_avoid : ∀ j < m,
        (qrQuad K θ c)^[j + 1] 0 ∉ equipotentialSet K θ c ((2 : ℝ) ^ m * s) := by
      intro j hj hmem
      change qrGreen K θ c ((qrQuad K θ c)^[j + 1] 0) = (2 : ℝ) ^ m * s at hmem
      rw [qrGreen_iterate_qrQuad' hK θ c] at hmem
      have hpow_ge : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (j + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : (2 : ℝ) * t₀ ≤ (2 : ℝ) ^ (j + 1) * t₀ := by nlinarith
      have h2 : (2 : ℝ) ^ m * s = 2 * ((2 : ℝ) ^ (m - 1) * s) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm_eq, pow_succ']
        ac_rfl
      linarith
    obtain ⟨hfin_s, hcomp_s, hfjd_s, hbranch_s, hrh_s⟩ :=
      equipotential_preimage_riemannHurwitz hK θ c hs m hC hcrit_avoid (Or.inr hnonper)
    let D₁ := sphericalSuperlevelSet K θ c s
    let D₂ := sphericalSuperlevelSet K θ c ((2 : ℝ) ^ m * s)
    have hmaps : MapsTo (onePointQrQuadIterate K θ c m) D₁ D₂ := by
      intro x hx; induction x using OnePoint.rec with
      | infty => simp [D₂]
      | coe w =>
        simp only [D₁, mem_sphericalSuperlevelSet_coe_iff, mem_superlevelSet_iff] at hx
        simp only [D₂, onePointQrQuadIterate_coe, mem_sphericalSuperlevelSet_coe_iff,
          mem_superlevelSet_iff, qrGreen_iterate_qrQuad' hK θ c]
        exact mul_lt_mul_of_pos_left hx (by positivity)
    let f : ↥D₁ → ↥D₂ := fun z ↦ ⟨onePointQrQuadIterate K θ c m z.1, hmaps z.2⟩
    let B_inf : Finset ↥D₁ := {⟨∞, by simp [D₁]⟩}
    let P_j : ℕ → Finset ↥D₁ := fun j ↦
      (preimage_iterate_qrQuad_finite hK θ c j 0).toFinset.image fun u ↦
        if hu : (OnePoint.some u : OnePoint ℂ) ∈ D₁ then
          (⟨OnePoint.some u, hu⟩ : ↥D₁)
        else ⟨∞, by simp [D₁]⟩
    have hPj_mem : ∀ j < m, ∀ u ∈ ((qrQuad K θ c)^[j]) ⁻¹' {0},
        (OnePoint.some u : OnePoint ℂ) ∈ D₁ := by
      intro j hj u hu
      rw [mem_preimage, mem_singleton_iff] at hu
      simp only [D₁, mem_sphericalSuperlevelSet_coe_iff, mem_superlevelSet_iff]
      have hG : (2 : ℝ) ^ j * qrGreen K θ c u = t₀ := by
        rw [← qrGreen_iterate_qrQuad' hK θ c, hu]
      have hpow_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (m - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : (2 : ℝ) ^ j * s ≤ (2 : ℝ) ^ (m - 1) * s :=
        mul_le_mul_of_nonneg_right hpow_le hs.le
      have h2 : (2 : ℝ) ^ j * s < (2 : ℝ) ^ j * qrGreen K θ c u := by linarith
      exact lt_of_mul_lt_mul_left h2 (by positivity)
    have hbranch_eq : hbranch_s.toFinset = B_inf ∪ (Finset.range m).biUnion P_j := by
      ext z
      rw [hbranch_s.mem_toFinset]
      simp only [B_inf, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
        Finset.mem_range, P_j, Finset.mem_image, Finite.mem_toFinset]
      rcases z with ⟨x, hx⟩
      induction x using OnePoint.rec with
      | infty =>
        simp only [true_or, iff_true]
        have hD₁_open : IsOpen D₁ := isOpen_sphericalSuperlevelSet hK θ c s
        have hD₂_open : IsOpen D₂ := isOpen_sphericalSuperlevelSet hK θ c ((2 : ℝ) ^ m * s)
        have hpm : IsLocalPowerAt f ⟨∞, hx⟩ (2 ^ m) :=
          isLocalPowerAt_restrict_open hD₁_open hD₂_open hmaps
            (isLocalPowerAt_onePointQrQuadIterate_infty hK θ c (Nat.pos_of_ne_zero (by omega)))
        change 1 < Topology.localDegreeAt f ⟨∞, hx⟩
        rw [Topology.localDegreeAt_eq_of_isLocalPowerAt hpm]
        exact Nat.one_lt_two_pow (by omega)
      | coe w =>
        simp only [Subtype.mk.injEq, OnePoint.coe_ne_infty, false_or]
        constructor
        · intro hz
          change 1 < Topology.localDegreeAt f ⟨OnePoint.some w, hx⟩ at hz
          have hex0 : ∃ j < m, (qrQuad K θ c)^[j] w = 0 := by
            by_contra hno0; push Not at hno0
            have hpow1 : IsLocalPowerAt ((qrQuad K θ c)^[m]) w 1 :=
              (isLocalPowerAt_iterate_qrQuad hK θ c m w).1 hno0
            have hD₁_open : IsOpen D₁ := isOpen_sphericalSuperlevelSet hK θ c s
            have hD₂_open : IsOpen D₂ := isOpen_sphericalSuperlevelSet hK θ c ((2 : ℝ) ^ m * s)
            have hf1 : IsLocalPowerAt f ⟨OnePoint.some w, hx⟩ 1 :=
              isLocalPowerAt_restrict_open hD₁_open hD₂_open hmaps
                (isLocalPowerAt_onePointQrQuadIterate_coe hK θ c m hpow1)
            rw [Topology.localDegreeAt_eq_of_isLocalPowerAt hf1] at hz
            omega
          obtain ⟨j, hj, hjw⟩ := hex0
          have hx_some : (OnePoint.some w : OnePoint ℂ) ∈ D₁ := hx
          exact ⟨j, hj, w, hjw, by simp [hx_some]⟩
        · rintro ⟨j, hj, u, hu, hwu⟩
          have huU := hPj_mem j hj u hu
          simp only [huU, dite_true, Subtype.mk.injEq, OnePoint.coe_eq_coe] at hwu
          subst hwu
          have hpow2 : IsLocalPowerAt ((qrQuad K θ c)^[m]) u 2 :=
            (isLocalPowerAt_iterate_qrQuad hK θ c m u).2 hnonper ⟨j, hj, hu⟩
          have hD₁_open : IsOpen D₁ := isOpen_sphericalSuperlevelSet hK θ c s
          have hD₂_open : IsOpen D₂ := isOpen_sphericalSuperlevelSet hK θ c ((2 : ℝ) ^ m * s)
          have hf2 : IsLocalPowerAt f ⟨OnePoint.some u, hx⟩ 2 :=
            isLocalPowerAt_restrict_open hD₁_open hD₂_open hmaps
              (isLocalPowerAt_onePointQrQuadIterate_coe hK θ c m hpow2)
          change 1 < Topology.localDegreeAt f ⟨OnePoint.some u, hx⟩
          rw [Topology.localDegreeAt_eq_of_isLocalPowerAt hf2]; norm_num
    have hdisj_B : Disjoint B_inf ((Finset.range m).biUnion P_j) := by
      rw [Finset.disjoint_left]; intro z hzB hzU
      rw [Finset.mem_singleton] at hzB; subst hzB
      rcases Finset.mem_biUnion.mp hzU with ⟨j, hj, hzP⟩
      dsimp [P_j] at hzP
      rcases Finset.mem_image.mp hzP with ⟨u, hu, hzu⟩
      have huU := hPj_mem j (Finset.mem_range.mp hj) u (by simpa using hu)
      simp [huU] at hzu
    have hdisj_P : ∀ j₁ ∈ Finset.range m, ∀ j₂ ∈ Finset.range m, j₁ ≠ j₂ →
        Disjoint (P_j j₁) (P_j j₂) := by
      intro j₁ hj₁ j₂ hj₂ hne
      rw [Finset.disjoint_left]; intro z hz1 hz2
      dsimp [P_j] at hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨u₂, hu₂, heq⟩
      have hu₁U := hPj_mem j₁ (Finset.mem_range.mp hj₁) u₁ (by simpa using hu₁)
      have hu₂U := hPj_mem j₂ (Finset.mem_range.mp hj₂) u₂ (by simpa using hu₂)
      simp only [hu₁U, hu₂U, dite_true, Subtype.mk.injEq, OnePoint.coe_eq_coe] at heq
      obtain rfl := heq.symm
      have hG1 : (2 : ℝ) ^ j₁ * qrGreen K θ c u₁ = t₀ := by
        rw [← qrGreen_iterate_qrQuad' hK θ c, show (qrQuad K θ c)^[j₁] u₁ = 0 by simpa using hu₁]
      have hG2 : (2 : ℝ) ^ j₂ * qrGreen K θ c u₁ = t₀ := by
        rw [← qrGreen_iterate_qrQuad' hK θ c, show (qrQuad K θ c)^[j₂] u₁ = 0 by simpa using hu₂]
      have hpow_eq : (2 : ℝ) ^ j₁ = (2 : ℝ) ^ j₂ := by
        have hGu_pos : 0 < qrGreen K θ c u₁ := by
          have hs_lt : s < qrGreen K θ c u₁ := by simpa [D₁] using hu₁U
          exact lt_trans hs hs_lt
        exact mul_right_cancel₀ hGu_pos.ne' (hG1.trans hG2.symm)
      have hj_eq : j₁ = j₂ := (Nat.pow_right_injective (by norm_num : 1 < 2))
        (by exact_mod_cast hpow_eq)
      exact hne hj_eq
    have hsum_L : ∑ z ∈ hbranch_s.toFinset, (Topology.localDegreeAt f z - 1) =
        2 * (2 ^ m - 1) := by
      rw [hbranch_eq, Finset.sum_union hdisj_B, Finset.sum_biUnion hdisj_P]
      have hB_sum : ∑ z ∈ B_inf, (Topology.localDegreeAt f z - 1) = 2 ^ m - 1 := by
        dsimp [B_inf]; rw [Finset.sum_singleton]
        have hD₁_open : IsOpen D₁ := isOpen_sphericalSuperlevelSet hK θ c s
        have hD₂_open : IsOpen D₂ := isOpen_sphericalSuperlevelSet hK θ c ((2 : ℝ) ^ m * s)
        have hpm : IsLocalPowerAt f ⟨∞, by simp [D₁]⟩ (2 ^ m) :=
          isLocalPowerAt_restrict_open hD₁_open hD₂_open hmaps
            (isLocalPowerAt_onePointQrQuadIterate_infty hK θ c (Nat.pos_of_ne_zero (by omega)))
        rw [Topology.localDegreeAt_eq_of_isLocalPowerAt hpm]
      have hP_sum : ∀ j ∈ Finset.range m,
          ∑ z ∈ P_j j, (Topology.localDegreeAt f z - 1) = 2 ^ j := by
        intro j hj
        have hj_lt : j < m := Finset.mem_range.mp hj
        let φ_u : ℂ → ↥D₁ := fun u ↦
          if hu : (OnePoint.some u : OnePoint ℂ) ∈ D₁ then (⟨OnePoint.some u, hu⟩ : ↥D₁)
          else ⟨∞, by simp [D₁]⟩
        have hinj : Set.InjOn φ_u (preimage_iterate_qrQuad_finite hK θ c j 0).toFinset := by
          intro u₁ hu₁ u₂ hu₂ heq
          have hu₁U := hPj_mem j hj_lt u₁ (by simpa using hu₁)
          have hu₂U := hPj_mem j hj_lt u₂ (by simpa using hu₂)
          simp only [φ_u, hu₁U, hu₂U, dite_true, Subtype.mk.injEq, OnePoint.coe_eq_coe] at heq
          exact heq
        dsimp [P_j]
        rw [Finset.sum_image hinj]
        have hcongr : ∑ u ∈ (preimage_iterate_qrQuad_finite hK θ c j 0).toFinset,
            (Topology.localDegreeAt f (φ_u u) - 1) =
            ∑ _u ∈ (preimage_iterate_qrQuad_finite hK θ c j 0).toFinset, 1 := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have huU := hPj_mem j hj_lt u (by simpa using hu)
          simp only [φ_u, huU, dite_true]
          have hpow2 : IsLocalPowerAt ((qrQuad K θ c)^[m]) u 2 :=
            (isLocalPowerAt_iterate_qrQuad hK θ c m u).2 hnonper
              ⟨j, hj_lt, by simpa using hu⟩
          have hD₁_open : IsOpen D₁ := isOpen_sphericalSuperlevelSet hK θ c s
          have hD₂_open : IsOpen D₂ := isOpen_sphericalSuperlevelSet hK θ c ((2 : ℝ) ^ m * s)
          have hf2 : IsLocalPowerAt f ⟨OnePoint.some u, huU⟩ 2 :=
            isLocalPowerAt_restrict_open hD₁_open hD₂_open hmaps
              (isLocalPowerAt_onePointQrQuadIterate_coe hK θ c m hpow2)
          rw [Topology.localDegreeAt_eq_of_isLocalPowerAt hf2]
        rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one,
          ← Set.ncard_eq_toFinset_card _ (preimage_iterate_qrQuad_finite hK θ c j 0)]
        have hnc : (((qrQuad K θ c)^[j]) ⁻¹' {0}).ncard = 2 ^ j := by
          have hsum_j := sum_localDegreeAt_iterate_qrQuad hK θ c j 0 (Or.inr hnonper)
          have h1s : ∑ z ∈ (preimage_iterate_qrQuad_finite hK θ c j 0).toFinset,
              Topology.localDegreeAt ((qrQuad K θ c)^[j]) z =
              ∑ _z ∈ (preimage_iterate_qrQuad_finite hK θ c j 0).toFinset, 1 := by
            refine Finset.sum_congr rfl fun z hz ↦ ?_
            have hz0 : (qrQuad K θ c)^[j] z = 0 := by simpa using hz
            have hno_prev : ∀ i < j, (qrQuad K θ c)^[i] z ≠ 0 := by
              intro i hi heq
              have hper := hnonper (j - i) (by omega)
              have hiter : (qrQuad K θ c)^[j] z = (qrQuad K θ c)^[j - i] 0 := by
                rw [← heq, ← Function.iterate_add_apply, show j - i + i = j by omega]
              exact hper (hiter.symm.trans hz0)
            exact Topology.localDegreeAt_eq_of_isLocalPowerAt
              ((isLocalPowerAt_iterate_qrQuad hK θ c j z).1 hno_prev)
          rw [h1s, Finset.sum_const, smul_eq_mul, mul_one,
            ← Set.ncard_eq_toFinset_card _ (preimage_iterate_qrQuad_finite hK θ c j 0)] at hsum_j
          exact hsum_j
        exact hnc
      rw [hB_sum, Finset.sum_congr rfl hP_sum]
      have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, 2 ^ j = 2 ^ n - 1 := by
        intro n; induction n with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, ihk]
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          rw [pow_succ']; omega
      rw [hgeom m]; omega
    rw [hsum_L] at hrh_s
    have hd₁_eq : @Nat.card (ConnectedComponents ↥(equipotentialSet K θ c s)) = 2 ^ m := by
      have h1 : (1 : ℤ) ≤ ((2 ^ m : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
      have hcast_sub : ((2 * (2 ^ m - 1) : ℕ) : ℤ) = 2 * (((2 ^ m : ℕ) : ℤ) - 1) := by
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
      rw [hcast_sub] at hrh_s
      omega
    exact ⟨hfin_s, hd₁_eq, hcomp_s, hd₁_eq ▸ hfjd_s⟩
  set m := escapeExponent K θ c t
  obtain ⟨hm1, hm_lo, hm_hi⟩ := escapeExponent_spec hK θ hc ht hlt
  refine ⟨isOpen_sphericalSuperlevelSet hK θ c t, isConnected_sphericalSuperlevelSet hK θ c ht, ?_⟩
  rcases lt_or_eq_of_le hm_hi with hstrict | heq_crit
  · obtain ⟨hfin_t, hcard_t, hcomp_t, hfjd_t⟩ := hstrict_case ht m hm1 hm_lo hstrict
    obtain ⟨hfin_sph, hfin_pl, hcard_sph, hcard_pl⟩ :=
      card_connectedComponents_compl_of_isFiniteJordanDomain Nat.one_le_two_pow hfjd_t
    exact ⟨⟨hfin_t, hfin_sph, hfin_pl, hcard_t, hcard_sph, hcard_pl⟩,
      fun _ ↦ ⟨hcomp_t, hfjd_t⟩⟩
  · let r : ℝ := (3 / 2 : ℝ) * t
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hm_r_lo : (2 : ℝ) ^ (m - 1) * r < t₀ := by
      have hm_eq : m = (m - 1) + 1 := by omega
      have h2m : (2 : ℝ) ^ m * t = 2 * ((2 : ℝ) ^ (m - 1) * t) := by
        conv_lhs => rw [hm_eq, pow_succ']
        ac_rfl
      dsimp [r]; nlinarith
    have hm_r_hi : t₀ < (2 : ℝ) ^ m * r := by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      dsimp [r]; nlinarith
    obtain ⟨hfin_r, hcard_r, hcomp_r, _⟩ := hstrict_case hr_pos m hm1 hm_r_lo hm_r_hi
    let e_r : Fin (2 ^ m) ≃ ConnectedComponents ↥(equipotentialSet K θ c r) :=
      (@Finite.equivFinOfCardEq _ hfin_r (2 ^ m) hcard_r).symm
    let J : Fin (2 ^ m) → Set ℂ := fun i ↦
      Subtype.val '' (ConnectedComponents.mk ⁻¹' {e_r i})
    have hJ_jc : ∀ i, IsJordanCurve (J i) := fun i ↦ hcomp_r (e_r i)
    have hJ_sub_Er : ∀ i, J i ⊆ equipotentialSet K θ c r := by
      rintro i _ ⟨x, _, rfl⟩; exact x.2
    have hJ_in_map : ∀ i,
        ((qrQuad K θ c)^[m]) '' jordanInside (J i) =
          jordanInside (equipotentialSet K θ c ((2 : ℝ) ^ m * r)) := by
      intro i
      obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe (e_r i)
      let z₀ : ℂ := x₀.1
      have hz₀ : z₀ ∈ equipotentialSet K θ c r := x₀.2
      have hJe : J i = connectedComponentIn
          (((qrQuad K θ c)^[m]) ⁻¹' equipotentialSet K θ c ((2 : ℝ) ^ m * r)) z₀ := by
        rw [preimage_iterate_equipotentialSet hK θ c m r]
        ext z; simp only [J, mem_image, mem_preimage, mem_singleton_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hcc : ConnectedComponents.mk x = ConnectedComponents.mk x₀ := hx.trans hx₀.symm
          rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq x.2 hz₀] at hcc
          exact hcc ▸ mem_connectedComponentIn x.2
        · intro hz
          have hzE : z ∈ equipotentialSet K θ c r :=
            connectedComponentIn_subset (equipotentialSet K θ c r) z₀ hz
          refine ⟨⟨z, hzE⟩, ?_, rfl⟩
          rw [← hx₀, ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hzE hz₀]
          exact (connectedComponentIn_eq hz).symm
      have hC_r : IsJordanCurve (equipotentialSet K θ c ((2 : ℝ) ^ m * r)) :=
        (equipotentialSet_isJordanCurve_of_crit_lt hK θ c
          (mul_pos (by positivity) hr_pos) hm_r_hi).1
      have hcrit_r : ∀ j < m,
          (qrQuad K θ c)^[j + 1] 0 ∉ equipotentialSet K θ c ((2 : ℝ) ^ m * r) := by
        intro j hj hmem
        change qrGreen K θ c ((qrQuad K θ c)^[j + 1] 0) = (2 : ℝ) ^ m * r at hmem
        rw [qrGreen_iterate_qrQuad' hK θ c] at hmem
        have hpow_ge : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (j + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h1 : (2 : ℝ) * t₀ ≤ (2 : ℝ) ^ (j + 1) * t₀ := by nlinarith
        have h_mr : (2 : ℝ) ^ m * r = 3 / 2 * t₀ := by
          calc (2 : ℝ) ^ m * r = 3 / 2 * ((2 : ℝ) ^ m * t) := by dsimp [r]; ring
            _ = 3 / 2 * t₀ := by rw [← heq_crit]
        linarith
      have hz₀_pre : z₀ ∈ ((qrQuad K θ c)^[m]) ⁻¹' equipotentialSet K θ c ((2 : ℝ) ^ m * r) := by
        rw [preimage_iterate_equipotentialSet hK θ c m r]; exact hz₀
      rw [hJe]
      exact (isJordanCurve_component_preimage_jordanCurve hK θ c m hC_r hcrit_r hz₀_pre).2.2
    have hJ_hull_disj : Pairwise fun i j : Fin (2 ^ m) ↦
        Disjoint (filledHull (J i)) (filledHull (J j)) := by
      intro i j hij
      have hne_cc : e_r i ≠ e_r j := e_r.injective.ne hij
      have hdisj_J : Disjoint (J i) (J j) := by
        rw [disjoint_left]; rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hxeq⟩
        have hx₁' : ConnectedComponents.mk x₁ = e_r i := hx₁
        have hx₂' : ConnectedComponents.mk x₂ = e_r j := hx₂
        exact hne_cc
          (hx₁'.symm.trans (((congrArg ConnectedComponents.mk (Subtype.ext hxeq)).symm).trans hx₂'))
      have hin_lt_r : ∀ (k : Fin (2 ^ m)) (w : ℂ),
          w ∈ jordanInside (J k) → qrGreen K θ c w < r := by
        intro k w hw
        have hfw : (qrQuad K θ c)^[m] w ∈ jordanInside (equipotentialSet K θ c ((2 : ℝ) ^ m * r)) :=
          hJ_in_map k ▸ ⟨w, hw, rfl⟩
        have hC_r := (equipotentialSet_isJordanCurve_of_crit_lt hK θ c
          (mul_pos (by positivity) hr_pos) hm_r_hi).1
        have hnot_out : (qrQuad K θ c)^[m] w ∉
            jordanOutside (equipotentialSet K θ c ((2 : ℝ) ^ m * r)) := by
          rw [TauCeti.jordanOutside_def, mem_compl_iff, not_not]
          exact TauCeti.jordanInside_subset_filledHull _ hfw
        rw [← superlevelSet_eq_jordanOutside_of_isJordanCurve hK θ c
          (mul_pos (by positivity) hr_pos) hC_r] at hnot_out
        have hle : qrGreen K θ c ((qrQuad K θ c)^[m] w) ≤ (2 : ℝ) ^ m * r := not_lt.mp hnot_out
        have hne : qrGreen K θ c ((qrQuad K θ c)^[m] w) ≠ (2 : ℝ) ^ m * r := by
          intro heq
          have hw_u : (qrQuad K θ c)^[m] w ∈
              jordanInside (equipotentialSet K θ c ((2 : ℝ) ^ m * r)) ∪
              jordanOutside (equipotentialSet K θ c ((2 : ℝ) ^ m * r)) := Or.inl hfw
          rw [TauCeti.jordanInside_union_jordanOutside] at hw_u
          exact hw_u heq
        have hlt_r := lt_of_le_of_ne hle hne
        rw [qrGreen_iterate_qrQuad' hK θ c] at hlt_r
        exact lt_of_mul_lt_mul_left hlt_r (by positivity)
      have hj_out_i : J j ⊆ jordanOutside (J i) := fun z hz ↦ by
        have hzc : z ∈ jordanInside (J i) ∪ jordanOutside (J i) := by
          rw [TauCeti.jordanInside_union_jordanOutside]; exact disjoint_left.mp hdisj_J.symm hz
        refine hzc.resolve_left fun hzin ↦ ?_
        have h1 := hin_lt_r i z hzin; have h2 : qrGreen K θ c z = r := hJ_sub_Er j hz; linarith
      have hi_out_j : J i ⊆ jordanOutside (J j) := fun z hz ↦ by
        have hzc : z ∈ jordanInside (J j) ∪ jordanOutside (J j) := by
          rw [TauCeti.jordanInside_union_jordanOutside]; exact disjoint_left.mp hdisj_J hz
        refine hzc.resolve_left fun hzin ↦ ?_
        have h1 := hin_lt_r j z hzin; have h2 : qrGreen K θ c z = r := hJ_sub_Er i hz; linarith
      have hinj_out_i : jordanInside (J j) ⊆ jordanOutside (J i) := by
        have hdisj_fr : Disjoint (jordanInside (J j)) (frontier (jordanOutside (J i))) := by
          rw [(hJ_jc i).frontier_jordanOutside]
          exact disjoint_left.mpr fun z hzin hzi ↦ by
            have hz_out : z ∈ jordanOutside (J j) := hi_out_j hzi
            rw [TauCeti.jordanOutside_def] at hz_out
            exact hz_out (TauCeti.jordanInside_subset_filledHull _ hzin)
        rcases IsPreconnected.subset_interior_or_subset_compl_closure
          (hJ_jc j).isConnected_jordanInside.isPreconnected hdisj_fr with h_in | h_out
        · exact h_in.trans interior_subset
        · exfalso
          obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe (e_r j)
          have hx₀_mem : x₀.1 ∈ J j := ⟨x₀, hx₀, rfl⟩
          have hx₀_cl : x₀.1 ∈ closure (jordanInside (J j)) := by
            rw [(hJ_jc j).closure_jordanInside]
            exact (TauCeti.jordanInside_union_self (J j)).subset (Or.inr hx₀_mem)
          obtain ⟨w, hw_out, hw_in⟩ := _root_.mem_closure_iff.mp hx₀_cl
            (jordanOutside (J i)) (hJ_jc i).isOpen_jordanOutside (hj_out_i hx₀_mem)
          exact h_out hw_in (subset_closure hw_out)
      rw [disjoint_left]; intro z hzi hzj
      rw [← TauCeti.jordanInside_union_self (J j)] at hzj
      have hz_out := hzj.elim (fun h ↦ hinj_out_i h) (fun h ↦ hj_out_i h)
      rw [TauCeti.jordanOutside_def] at hz_out; exact hz_out hzi
    have hcomp_union_eq : ∀ {s : ℝ} (hs : 0 < s) (m' : ℕ)
        (hfin_s : Finite (ConnectedComponents ↥(equipotentialSet K θ c s)))
        (hcard_s : @Nat.card (ConnectedComponents ↥(equipotentialSet K θ c s)) = 2 ^ m')
        (hcomp_s : ∀ cc : ConnectedComponents ↥(equipotentialSet K θ c s),
          IsJordanCurve (Subtype.val '' (ConnectedComponents.mk ⁻¹' {cc}))),
        let es : Fin (2 ^ m') ≃ ConnectedComponents ↥(equipotentialSet K θ c s) :=
          (@Finite.equivFinOfCardEq _ hfin_s (2 ^ m') hcard_s).symm
        let Cs : Fin (2 ^ m') → Set ℂ := fun l ↦
          Subtype.val '' (ConnectedComponents.mk ⁻¹' {es l})
        Pairwise (fun l₁ l₂ ↦ Disjoint (filledHull (Cs l₁)) (filledHull (Cs l₂))) →
        (superlevelSet K θ c s)ᶜ = ⋃ l : Fin (2 ^ m'), filledHull (Cs l) := by
      intro s hs m' hfin_s hcard_s hcomp_s es Cs hCs_hull_disj
      let U_h : Set ℂ := (⋃ l : Fin (2 ^ m'), filledHull (Cs l))ᶜ
      have hUh_open : IsOpen U_h := by
        rw [← isClosed_compl_iff, compl_compl]
        exact isClosed_iUnion_of_finite fun l ↦ (hcomp_s (es l)).isCompact_filledHull.isClosed
      have hUh_conn : IsConnected U_h := by
        let D_s := (OnePoint.some '' ⋃ l : Fin (2 ^ m'), filledHull (Cs l))ᶜ
        have hDs_fjd : Topology.IsFiniteJordanDomain D_s (2 ^ m') := by
          refine Topology.isFiniteJordanDomain_iff.mpr (Or.inr ⟨Homeomorph.refl (OnePoint ℂ),
            Cs, ⟨∞, by simp [D_s], rfl⟩, fun l ↦ hcomp_s (es l),
            fun l₁ l₂ hne ↦ by
              rw [Function.onFun, disjoint_left]; rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hxeq⟩
              have hx₁' : ConnectedComponents.mk x₁ = es l₁ := hx₁
              have hx₂' : ConnectedComponents.mk x₂ = es l₂ := hx₂
              exact es.injective.ne hne
                (hx₁'.symm.trans
                  (((congrArg ConnectedComponents.mk (Subtype.ext hxeq)).symm).trans hx₂')),
            hCs_hull_disj, ?_⟩)
          simp [D_s]
        obtain ⟨R_h, hRh⟩ := (isCompact_iUnion fun l : Fin (2 ^ m') ↦
          (hcomp_s (es l)).isCompact_filledHull).isBounded.subset_closedBall 0
        let Ext_h : Set ℂ := {z : ℂ | max R_h 0 + 1 < ‖z‖}
        have hExth_sub : Ext_h ⊆ U_h := fun z hz hmem ↦ by
          have hle := hRh hmem; rw [Metric.mem_closedBall, dist_zero_right] at hle
          have hz' : max R_h 0 + 1 < ‖z‖ := hz; linarith [le_max_left R_h 0]
        have hExth_conn : IsConnected Ext_h := by
          have heq : Ext_h = jordanOutside (Metric.sphere (0 : ℂ) (max R_h 0 + 1)) := by
            rw [TauCeti.jordanOutside_sphere 0 (by positivity)]
            ext z; simp [Ext_h, Metric.mem_closedBall, dist_zero_right]
          rw [heq]; exact (TauCeti.isJordanCurve_sphere 0 (by positivity)).isConnected_jordanOutside
        refine ⟨hExth_conn.nonempty.mono hExth_sub, fun A B hA hB hsub hneA hneB ↦ ?_⟩
        by_contra hdisj; rw [not_nonempty_iff_eq_empty] at hdisj
        have hdisj_AB : Disjoint (U_h ∩ A) (U_h ∩ B) := disjoint_left.mpr fun z hzA hzB ↦
          (eq_empty_iff_forall_notMem.mp hdisj z (⟨hzA.1, hzA.2, hzB.2⟩ : z ∈ U_h ∩ (A ∩ B))).elim
        have hunion_AB : (U_h ∩ A) ∪ (U_h ∩ B) = U_h := by
          ext z; simp only [mem_union, mem_inter_iff]
          exact ⟨fun h ↦ h.elim And.left And.left,
            fun hz ↦ (hsub hz).elim (fun h ↦ Or.inl ⟨hz, h⟩) fun h ↦ Or.inr ⟨hz, h⟩⟩
        have hstep : ∀ (W₁ W₂ : Set ℂ), IsOpen W₁ → IsOpen W₂ → Disjoint W₁ W₂ →
            W₁ ∪ W₂ = U_h → Ext_h ⊆ W₁ → W₂.Nonempty → False := by
          intro W₁ W₂ hW₁ hW₂ hWd hWu hExtW₁ ⟨w₂, hw₂⟩
          let O₁ : Set (OnePoint ℂ) := OnePoint.some '' W₁ ∪ {∞}
          let O₂ : Set (OnePoint ℂ) := OnePoint.some '' W₂
          have hO₁_open : IsOpen O₁ := by
            have h1 : O₁ = (OnePoint.some '' W₁) ∪
                (OnePoint.some '' Metric.closedBall 0 (max R_h 0 + 1))ᶜ := by
              ext x; induction x using OnePoint.rec with
              | infty => simp [O₁]
              | coe z =>
                simp only [O₁, mem_union, coe_injective.mem_set_image, mem_singleton_iff,
                  OnePoint.coe_ne_infty, or_false, mem_compl_iff, Metric.mem_closedBall,
                  dist_zero_right, not_le]
                exact ⟨Or.inl, fun h ↦ h.elim id fun hgt ↦ hExtW₁ hgt⟩
            rw [h1]
            exact (OnePoint.isOpenEmbedding_coe.isOpenMap W₁ hW₁).union
              ((isCompact_closedBall (0 : ℂ) (max R_h 0 + 1)).image
                OnePoint.continuous_coe).isClosed.isOpen_compl
          have hO₂_open : IsOpen O₂ := OnePoint.isOpenEmbedding_coe.isOpenMap W₂ hW₂
          have hO_disj : Disjoint O₁ O₂ := by
            rw [disjoint_left]; rintro x (⟨z, hz1, rfl⟩ | rfl) ⟨w, hz2, hzw⟩
            · obtain rfl := coe_injective hzw; exact disjoint_left.mp hWd hz1 hz2
            · exact OnePoint.coe_ne_infty w hzw
          have hDs_sub : D_s ⊆ O₁ ∪ O₂ := by
            intro x hx; induction x using OnePoint.rec with
            | infty => exact Or.inl (Or.inr rfl)
            | coe z =>
              have hzUh : z ∈ U_h := by simpa [D_s, U_h] using hx
              rcases (hWu ▸ hzUh : z ∈ W₁ ∪ W₂) with hz1 | hz2
              · exact Or.inl (Or.inl ⟨z, hz1, rfl⟩)
              · exact Or.inr ⟨z, hz2, rfl⟩
          obtain ⟨y, _, hy1, hy2⟩ := hDs_fjd.isConnected.isPreconnected O₁ O₂ hO₁_open hO₂_open
            hDs_sub ⟨∞, by simp [D_s], Or.inr rfl⟩
            ⟨OnePoint.some w₂, by
              have hw₂U : w₂ ∈ U_h := hWu ▸ Or.inr hw₂; simpa [D_s, U_h] using hw₂U,
              ⟨w₂, hw₂, rfl⟩⟩
          exact disjoint_left.mp hO_disj hy1 hy2
        rcases hExth_conn.isPreconnected.subset_or_subset (hUh_open.inter hA)
          (hUh_open.inter hB) hdisj_AB (hunion_AB.symm ▸ hExth_sub) with hExtA | hExtB
        · exact hstep _ _ (hUh_open.inter hA) (hUh_open.inter hB) hdisj_AB hunion_AB hExtA hneB
        · exact hstep _ _ (hUh_open.inter hB) (hUh_open.inter hA) hdisj_AB.symm
            (union_comm _ _ ▸ hunion_AB) hExtB hneA
      have hEs_union : equipotentialSet K θ c s = ⋃ l : Fin (2 ^ m'), Cs l := by
        ext z; simp only [mem_iUnion]
        constructor
        · intro hz
          refine ⟨es.symm (ConnectedComponents.mk ⟨z, hz⟩), ?_⟩
          refine ⟨(⟨z, hz⟩ : ↥(equipotentialSet K θ c s)), ?_, rfl⟩
          simp
        · rintro ⟨l, ⟨x, _, rfl⟩⟩; exact x.2
      have hfr_Uh : frontier U_h = equipotentialSet K θ c s := by
        have hcl_F : IsClosed (⋃ l : Fin (2 ^ m'), filledHull (Cs l)) :=
          isClosed_iUnion_of_finite fun l ↦ (hcomp_s (es l)).isCompact_filledHull.isClosed
        have hint_F : interior (⋃ l : Fin (2 ^ m'), filledHull (Cs l)) =
            ⋃ l : Fin (2 ^ m'), jordanInside (Cs l) := by
          refine Subset.antisymm (fun z hz ↦ ?_) (interior_maximal
            (iUnion_mono fun l ↦ TauCeti.jordanInside_subset_filledHull _)
            (isOpen_iUnion fun l ↦ (hcomp_s (es l)).isOpen_jordanInside))
          have hzF : z ∈ ⋃ l : Fin (2 ^ m'), filledHull (Cs l) := interior_subset hz
          rcases mem_iUnion.mp hzF with ⟨l, hzl⟩
          rw [← TauCeti.jordanInside_union_self (Cs l)] at hzl
          rcases hzl with hzlin | hzlc
          · exact mem_iUnion.mpr ⟨l, hzlin⟩
          · exfalso
            have hfr_l : z ∈ frontier (jordanOutside (Cs l)) :=
              (hcomp_s (es l)).frontier_jordanOutside.symm ▸ hzlc
            let U_nbhd : Set ℂ := interior (⋃ k : Fin (2 ^ m'), filledHull (Cs k)) ∩
              ⋂ j : {j : Fin (2 ^ m') // j ≠ l}, (filledHull (Cs j.1))ᶜ
            have hU_nbhd_open : IsOpen U_nbhd := isOpen_interior.inter
              (isOpen_iInter_of_finite fun j ↦
                (hcomp_s (es j.1)).isCompact_filledHull.isClosed.isOpen_compl)
            have hz_nbhd : z ∈ U_nbhd := ⟨hz, mem_iInter.mpr fun j hzj ↦
              disjoint_left.mp (hCs_hull_disj j.2) hzj
                ((TauCeti.jordanInside_union_self (Cs l)).subset (Or.inr hzlc))⟩
            obtain ⟨w, ⟨hw_int, hw_not_other⟩, hw_out⟩ :=
              _root_.mem_closure_iff.mp hfr_l.1 U_nbhd hU_nbhd_open hz_nbhd
            have hwF : w ∈ ⋃ j : Fin (2 ^ m'), filledHull (Cs j) := interior_subset hw_int
            rcases mem_iUnion.mp hwF with ⟨j, hwj⟩
            by_cases hjl : j = l
            · subst hjl; rw [TauCeti.jordanOutside_def] at hw_out; exact hw_out hwj
            · exact mem_iInter.mp hw_not_other ⟨j, hjl⟩ hwj
        rw [frontier_compl, frontier, hcl_F.closure_eq, hint_F, hEs_union]
        ext z; simp only [Set.mem_sdiff, mem_iUnion]
        constructor
        · rintro ⟨⟨l, hzl⟩, hnot_in⟩
          refine ⟨l, ?_⟩
          rw [← TauCeti.jordanInside_union_self (Cs l)] at hzl
          exact hzl.resolve_left fun hzlin ↦ hnot_in ⟨l, hzlin⟩
        · rintro ⟨l, hzlc⟩
          refine ⟨⟨l, (TauCeti.jordanInside_union_self (Cs l)).subset (Or.inr hzlc)⟩, ?_⟩
          rintro ⟨j, hwj⟩
          by_cases hjl : j = l
          · subst hjl; exact disjoint_left.mp (TauCeti.disjoint_jordanInside_self (Cs j)) hwj hzlc
          · exact disjoint_left.mp (hCs_hull_disj hjl)
              (TauCeti.jordanInside_subset_filledHull _ hwj)
              ((TauCeti.jordanInside_union_self (Cs l)).subset (Or.inr hzlc))
      have hdisj_UhE : Disjoint U_h (equipotentialSet K θ c s) :=
        disjoint_left.mpr fun z hzUh hzE ↦ by
        rw [hEs_union] at hzE; rcases mem_iUnion.mp hzE with ⟨l, hzl⟩
        exact hzUh (mem_iUnion.mpr ⟨l, (TauCeti.jordanInside_union_self _).subset (Or.inr hzl)⟩)
      have hdisj_UE : Disjoint (superlevelSet K θ c s) (equipotentialSet K θ c s) :=
        disjoint_left.mpr fun z hzU hzE ↦ by
          change s < qrGreen K θ c z at hzU; change qrGreen K θ c z = s at hzE; linarith
      obtain ⟨R_s, _, hRs_sub⟩ := exists_radius_subset_superlevelSet hK θ c s
      obtain ⟨R_h, hRh⟩ := (isCompact_iUnion fun l : Fin (2 ^ m') ↦
        (hcomp_s (es l)).isCompact_filledHull).isBounded.subset_closedBall 0
      let R_big : ℝ := max (max R_s R_h) 0 + 1
      let z_big : ℂ := ((R_big : ℝ) : ℂ)
      have hz_norm : ‖z_big‖ = R_big := by
        dsimp [z_big]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hsub_gen : ∀ (W₁ W₂ : Set ℂ), IsOpen W₁ → IsConnected W₂ → Disjoint W₂ (frontier W₁) →
          (W₂ ∩ W₁).Nonempty → W₂ ⊆ W₁ := by
        intro W₁ W₂ hW₁ hW₂ hdisj_fr hne
        have hdecomp : W₂ ⊆ W₁ ∪ interior W₁ᶜ := fun x hx ↦ by
          by_cases hx1 : x ∈ W₁
          · exact Or.inl hx1
          · refine Or.inr ?_
            have hnot_fr : x ∉ frontier W₁ := disjoint_left.mp hdisj_fr hx
            rw [frontier_eq_closure_inter_closure, mem_inter_iff, not_and] at hnot_fr
            rw [← compl_compl W₁, interior_compl, mem_compl_iff]
            intro hcl; rw [compl_compl] at hcl; exact hnot_fr hcl (subset_closure hx1)
        by_contra hnot_sub; obtain ⟨w, hw2, hwn1⟩ := not_subset.mp hnot_sub
        obtain ⟨y, _, hy1, hy_int⟩ := hW₂.isPreconnected W₁ (interior W₁ᶜ) hW₁ isOpen_interior
          hdecomp hne ⟨w, hw2, (hdecomp hw2).resolve_left hwn1⟩
        exact interior_subset hy_int hy1
      have hUh_eq_Us : U_h = superlevelSet K θ c s := Subset.antisymm
        (hsub_gen (superlevelSet K θ c s) U_h (isOpen_superlevelSet hK θ c s) hUh_conn
          ((frontier_superlevelSet_eq hK θ c hs) ▸ hdisj_UhE)
          ⟨z_big, fun hmem ↦ by
            have hle := hRh hmem; rw [Metric.mem_closedBall, dist_zero_right, hz_norm] at hle
            dsimp [R_big] at hle; linarith [le_max_right R_s R_h, le_max_left (max R_s R_h) 0],
            hRs_sub (by
              change R_s < ‖z_big‖; rw [hz_norm]; dsimp [R_big]
              linarith [le_max_left R_s R_h, le_max_left (max R_s R_h) 0])⟩)
        (hsub_gen U_h (superlevelSet K θ c s) hUh_open (isConnected_superlevelSet hK θ c hs)
          (hfr_Uh ▸ hdisj_UE)
          ⟨z_big, hRs_sub (by
              change R_s < ‖z_big‖; rw [hz_norm]; dsimp [R_big]
              linarith [le_max_left R_s R_h, le_max_left (max R_s R_h) 0]),
            fun hmem ↦ by
              have hle := hRh hmem; rw [Metric.mem_closedBall, dist_zero_right, hz_norm] at hle
              dsimp [R_big] at hle; linarith [le_max_right R_s R_h, le_max_left (max R_s R_h) 0]⟩)
      rw [← hUh_eq_Us, compl_compl]
    have hUr_compl : (superlevelSet K θ c r)ᶜ = ⋃ i : Fin (2 ^ m), filledHull (J i) :=
      hcomp_union_eq hr_pos m hfin_r hcard_r hcomp_r hJ_hull_disj
    let P : Fin (2 ^ m) → Set ℂ := fun i ↦ equipotentialSet K θ c t ∩ jordanInside (J i)
    have hP_union : equipotentialSet K θ c t = ⋃ i : Fin (2 ^ m), P i := by
      ext z; simp only [P, mem_iUnion, mem_inter_iff]
      constructor
      · intro hz
        have hz_compl : z ∈ (superlevelSet K θ c r)ᶜ := by
          rw [mem_compl_iff, mem_superlevelSet_iff, not_lt]
          have hGz : qrGreen K θ c z = t := hz
          have htr : t ≤ r := by dsimp [r]; linarith
          exact hGz ▸ htr
        rw [hUr_compl] at hz_compl
        rcases mem_iUnion.mp hz_compl with ⟨i, hzi⟩
        rw [← TauCeti.jordanInside_union_self (J i)] at hzi
        refine ⟨i, hz, hzi.resolve_right fun hzJi ↦ ?_⟩
        have hGz : qrGreen K θ c z = t := hz
        have hGz' : qrGreen K θ c z = r := hJ_sub_Er i hzJi
        have htr : t < r := by dsimp [r]; linarith
        linarith
      · rintro ⟨_, hz, _⟩; exact hz
    have hP_disj : Pairwise fun i j ↦ Disjoint (P i) (P j) := fun i j hij ↦
      (hJ_hull_disj hij).mono
        (inter_subset_right.trans (TauCeti.jordanInside_subset_filledHull _))
        (inter_subset_right.trans (TauCeti.jordanInside_subset_filledHull _))
    have h0_in : (0 : ℂ) ∈ jordanInside (equipotentialSet K θ c ((2 : ℝ) ^ m * r)) := by
      have hC_r := (equipotentialSet_isJordanCurve_of_crit_lt hK θ c
        (mul_pos (by positivity) hr_pos) hm_r_hi).1
      have h0_compl : (0 : ℂ) ∈ (superlevelSet K θ c ((2 : ℝ) ^ m * r))ᶜ := by
        rw [mem_compl_iff, mem_superlevelSet_iff, not_lt]; exact hm_r_hi.le
      rw [superlevelSet_eq_jordanOutside_of_isJordanCurve hK θ c
        (mul_pos (by positivity) hr_pos) hC_r, TauCeti.jordanOutside_def, compl_compl,
        ← TauCeti.jordanInside_union_self] at h0_compl
      refine h0_compl.resolve_right fun h0E ↦ ?_
      change qrGreen K θ c 0 = (2 : ℝ) ^ m * r at h0E; linarith
    have hq_ex : ∀ j : Fin (2 ^ m), ∃ q ∈ jordanInside (J j), qrGreen K θ c q = t := by
      intro j
      obtain ⟨q_j, hqj_in, hqj_eq⟩ : ∃ q ∈ jordanInside (J j), (qrQuad K θ c)^[m] q = 0 := by
        have h := hJ_in_map j ▸ h0_in; exact h
      refine ⟨q_j, hqj_in, ?_⟩
      have hG := qrGreen_iterate_qrQuad' hK θ c m q_j; rw [hqj_eq] at hG
      exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ m ≠ 0) (hG.symm.trans heq_crit)
    choose q_pt hq_in hq_G using hq_ex
    let sk : ℕ → ℝ := fun k ↦ t + (r - t) / ((k : ℝ) + 2)
    have hsk_gt_t : ∀ k : ℕ, t < sk k := fun k ↦ by
      dsimp [sk, r]
      have hnum_pos : 0 < (3 / 2 : ℝ) * t - t := by linarith
      have : 0 < ((3 / 2 : ℝ) * t - t) / ((k : ℝ) + 2) := div_pos hnum_pos (by positivity)
      linarith
    have hsk_lt_r : ∀ k : ℕ, sk k < r := fun k ↦ by
      dsimp [sk, r]
      have hnum_pos : 0 < (3 / 2 : ℝ) * t - t := by linarith
      have hden_gt : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv : ((3 / 2 : ℝ) * t - t) / ((k : ℝ) + 2) < (3 / 2 : ℝ) * t - t :=
        div_lt_self hnum_pos hden_gt
      linarith
    have hsk_anti : Antitone sk := fun a b hab ↦ by
      dsimp [sk, r]
      have hnum_nn : 0 ≤ (3 / 2 : ℝ) * t - t := by linarith
      have hcast : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hab 2
      have hdiv := div_le_div_of_nonneg_left hnum_nn (by positivity : (0 : ℝ) < (a : ℝ) + 2) hcast
      linarith
    let Fi_fam : Fin (2 ^ m) → Set ℂ := fun i ↦
      ⋂ k : ℕ, filledHull (J i) ∩ (superlevelSet K θ c (sk k))ᶜ
    have hFi_spec : ∀ i : Fin (2 ^ m),
        Fi_fam i = {z ∈ filledHull (J i) | qrGreen K θ c z ≤ t} ∧
          IsConnected (Fi_fam i) ∧ IsCompact (Fi_fam i) := by
      intro i
      let Fk : ℕ → Set ℂ := fun k ↦ filledHull (J i) ∩ (superlevelSet K θ c (sk k))ᶜ
      have hFk_conn : ∀ k : ℕ, IsConnected (Fk k) := by
        intro k
        have hsk_lo : (2 : ℝ) ^ (m - 1) * sk k < t₀ :=
          lt_trans (mul_lt_mul_of_pos_left (hsk_lt_r k) (by positivity)) hm_r_lo
        have hsk_hi : t₀ < (2 : ℝ) ^ m * sk k :=
          lt_of_le_of_lt hm_hi (mul_lt_mul_of_pos_left (hsk_gt_t k) (by positivity))
        obtain ⟨hfin_sk, hcard_sk, hcomp_sk, _⟩ :=
          hstrict_case (lt_trans ht (hsk_gt_t k)) m hm1 hsk_lo hsk_hi
        let e_sk : Fin (2 ^ m) ≃ ConnectedComponents ↥(equipotentialSet K θ c (sk k)) :=
          (@Finite.equivFinOfCardEq _ hfin_sk (2 ^ m) hcard_sk).symm
        let C_sk : Fin (2 ^ m) → Set ℂ := fun l ↦
          Subtype.val '' (ConnectedComponents.mk ⁻¹' {e_sk l})
        have hCsk_sub : ∀ l, ∃ j : Fin (2 ^ m), C_sk l ⊆ jordanInside (J j) := by
          intro l
          obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe (e_sk l)
          have hx₀_Er : x₀.1 ∈ (superlevelSet K θ c r)ᶜ := by
            rw [mem_compl_iff, mem_superlevelSet_iff, not_lt]
            have hG : qrGreen K θ c x₀.1 = sk k := x₀.2
            rw [hG]; exact (hsk_lt_r k).le
          rw [hUr_compl] at hx₀_Er
          rcases mem_iUnion.mp hx₀_Er with ⟨j, hxj⟩
          rw [← TauCeti.jordanInside_union_self (J j)] at hxj
          have hxj_in : x₀.1 ∈ jordanInside (J j) := hxj.resolve_right fun hxjJ ↦ by
            have h1 : qrGreen K θ c x₀.1 = sk k := x₀.2
            have h2 : qrGreen K θ c x₀.1 = r := hJ_sub_Er j hxjJ
            linarith [hsk_lt_r k]
          refine ⟨j, ?_⟩
          have hdisj_fr : Disjoint (C_sk l) (frontier (jordanInside (J j))) := by
            rw [(hJ_jc j).frontier_jordanInside]
            exact disjoint_left.mpr fun z hzl hzJ ↦ by
              have h1 : qrGreen K θ c z = sk k := by rcases hzl with ⟨x, _, rfl⟩; exact x.2
              have h2 : qrGreen K θ c z = r := hJ_sub_Er j hzJ
              linarith [hsk_lt_r k]
          rcases IsPreconnected.subset_interior_or_subset_compl_closure
            (hcomp_sk (e_sk l)).isConnected.isPreconnected hdisj_fr with h_in | h_out
          · exact h_in.trans interior_subset
          · exact absurd (subset_closure hxj_in) (h_out ⟨x₀, hx₀, rfl⟩)
        choose idx_of hidx_sub using hCsk_sub
        have hidx_surj : Function.Surjective idx_of := by
          intro j
          by_contra hnot_mem
          have hdisj_E : Disjoint (equipotentialSet K θ c (sk k)) (jordanInside (J j)) := by
            rw [disjoint_left]; intro z hzE hzin
            let l := e_sk.symm (ConnectedComponents.mk ⟨z, hzE⟩)
            have hzl : z ∈ C_sk l := ⟨⟨z, hzE⟩, by simp [l], rfl⟩
            have hne : idx_of l ≠ j := fun heq ↦ hnot_mem ⟨l, heq⟩
            exact disjoint_left.mp (hJ_hull_disj hne)
              (TauCeti.jordanInside_subset_filledHull _ (hidx_sub l hzl))
              (TauCeti.jordanInside_subset_filledHull _ hzin)
          have hdisj_fr :
              Disjoint (jordanInside (J j)) (frontier (superlevelSet K θ c (sk k))) := by
            rw [frontier_superlevelSet_eq hK θ c (lt_trans ht (hsk_gt_t k))]
            exact hdisj_E.symm
          have hsub_compl : jordanInside (J j) ⊆ (superlevelSet K θ c (sk k))ᶜ := by
            rcases IsPreconnected.subset_interior_or_subset_compl_closure
              (hJ_jc j).isConnected_jordanInside.isPreconnected hdisj_fr with h_in | h_out
            · exfalso
              have hqj_in_U : q_pt j ∈ superlevelSet K θ c (sk k) :=
                interior_subset (h_in (hq_in j))
              change sk k < qrGreen K θ c (q_pt j) at hqj_in_U
              linarith [hq_G j, hsk_gt_t k]
            · exact h_out.trans (compl_subset_compl.mpr subset_closure)
          have hcl_sub : filledHull (J j) ⊆ (superlevelSet K θ c (sk k))ᶜ := by
            rw [← (hJ_jc j).closure_jordanInside]
            exact (isOpen_superlevelSet hK θ c (sk k)).isClosed_compl.closure_subset_iff.mpr
              hsub_compl
          obtain ⟨w, hwJ⟩ := (hJ_jc j).isConnected.nonempty
          have hw_notU := hcl_sub ((TauCeti.jordanInside_union_self (J j)).subset (Or.inr hwJ))
          rw [mem_compl_iff, mem_superlevelSet_iff, not_lt] at hw_notU
          have hwG : qrGreen K θ c w = r := hJ_sub_Er j hwJ
          linarith [hsk_lt_r k]
        have hidx_bij : Function.Bijective idx_of :=
          ⟨Finite.injective_iff_surjective.mpr hidx_surj, hidx_surj⟩
        obtain ⟨l₀, hl₀⟩ := hidx_surj i
        have hCsk_hull_disj : Pairwise fun l₁ l₂ ↦
            Disjoint (filledHull (C_sk l₁)) (filledHull (C_sk l₂)) := by
          intro l₁ l₂ hne
          have hne_idx : idx_of l₁ ≠ idx_of l₂ := fun heq ↦ hne (hidx_bij.1 heq)
          have h1_sub : filledHull (C_sk l₁) ⊆ filledHull (J (idx_of l₁)) :=
            TauCeti.subset_filledHull_iff.mp
              ((hidx_sub l₁).trans (TauCeti.jordanInside_subset_filledHull _))
          have h2_sub : filledHull (C_sk l₂) ⊆ filledHull (J (idx_of l₂)) :=
            TauCeti.subset_filledHull_iff.mp
              ((hidx_sub l₂).trans (TauCeti.jordanInside_subset_filledHull _))
          exact (hJ_hull_disj hne_idx).mono h1_sub h2_sub
        have hUsk_compl : (superlevelSet K θ c (sk k))ᶜ = ⋃ l : Fin (2 ^ m), filledHull (C_sk l) :=
          hcomp_union_eq (lt_trans ht (hsk_gt_t k)) m hfin_sk hcard_sk hcomp_sk hCsk_hull_disj
        have hFk_eq : Fk k = filledHull (C_sk l₀) := by
          dsimp [Fk]; rw [hUsk_compl]
          ext z; simp only [mem_inter_iff, mem_iUnion]
          refine ⟨fun ⟨hzJi, l, hzl⟩ ↦ ?_, fun hzl₀ ↦ ⟨?_, l₀, hzl₀⟩⟩
          · by_cases hl : l = l₀
            · exact hl ▸ hzl
            · exfalso
              have hne_idx : idx_of l ≠ i := hl₀ ▸ fun heq ↦ hl (hidx_bij.1 heq)
              have hsub_l : filledHull (C_sk l) ⊆ filledHull (J (idx_of l)) :=
                TauCeti.subset_filledHull_iff.mp
                  ((hidx_sub l).trans (TauCeti.jordanInside_subset_filledHull _))
              exact disjoint_left.mp (hJ_hull_disj hne_idx) (hsub_l hzl) hzJi
          · have hsub_l₀ : filledHull (C_sk l₀) ⊆ filledHull (J i) :=
              hl₀ ▸ TauCeti.subset_filledHull_iff.mp
                ((hidx_sub l₀).trans (TauCeti.jordanInside_subset_filledHull _))
            exact hsub_l₀ hzl₀
        rw [hFk_eq, ← (hcomp_sk (e_sk l₀)).closure_jordanInside]
        exact (hcomp_sk (e_sk l₀)).isConnected_jordanInside.closure
      let Fi : Set ℂ := ⋂ k : ℕ, Fk k
      have hFi_eq : Fi = {z ∈ filledHull (J i) | qrGreen K θ c z ≤ t} := by
        ext z; simp only [Fi, Fk, mem_iInter, mem_inter_iff, mem_compl_iff, mem_superlevelSet_iff,
          not_lt, mem_ofPred_eq]
        refine ⟨fun hz ↦ ⟨(hz 0).1, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩,
          fun ⟨hzJ, hzt⟩ k ↦ ⟨hzJ, le_trans hzt (hsk_gt_t k).le⟩⟩
        have htr : 0 < r - t := by dsimp [r]; linarith
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hε htr)
        have hsk_le : sk k ≤ t + ε := by
          dsimp [sk]
          have h1 : (r - t) / ((k : ℝ) + 2) ≤ (r - t) * (1 / ((k : ℝ) + 1)) := by
            rw [div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ htr.le
            rw [one_div]
            exact inv_anti₀ (by positivity) (by linarith)
          have h2 : (r - t) * (1 / ((k : ℝ) + 1)) < ε := by
            have := (lt_div_iff₀' htr).mp hk
            linarith
          linarith
        linarith [(hz k).2]
      have hFi_conn : IsConnected Fi := by
        have hanti_Fk : Antitone Fk := fun a b hab ↦
          inter_subset_inter_right _ (compl_subset_compl.mpr fun z hz ↦
            lt_of_le_of_lt (hsk_anti hab) hz)
        refine TauCeti.isConnected_iInter_of_directed
          (fun a b ↦ ⟨max a b, hanti_Fk (le_max_left a b), hanti_Fk (le_max_right a b)⟩)
          (fun k ↦ ⟨q_pt i, TauCeti.jordanInside_subset_filledHull _ (hq_in i), by
            rw [mem_compl_iff, mem_superlevelSet_iff, not_lt, hq_G i]; exact (hsk_gt_t k).le⟩)
          (fun k ↦ (hJ_jc i).isCompact_filledHull.inter_right
            (isOpen_superlevelSet hK θ c (sk k)).isClosed_compl)
          (fun k ↦ (hFk_conn k).isPreconnected)
      have hFi_comp : IsCompact Fi :=
        (hJ_jc i).isCompact_filledHull.of_isClosed_subset
          (isClosed_iInter fun k ↦ (hJ_jc i).isCompact_filledHull.isClosed.inter
            (isOpen_superlevelSet hK θ c (sk k)).isClosed_compl)
          (iInter_subset_of_subset 0 inter_subset_left)
      exact ⟨hFi_eq, hFi_conn, hFi_comp⟩
    have hP_conn : ∀ i : Fin (2 ^ m), IsConnected (P i) := by
      intro i
      obtain ⟨hFi_eq, hFi_conn, hFi_comp⟩ := hFi_spec i
      let Fi : Set ℂ := Fi_fam i
      change Fi = {z ∈ filledHull (J i) | qrGreen K θ c z ≤ t} at hFi_eq
      change IsConnected Fi at hFi_conn
      change IsCompact Fi at hFi_comp
      have hFic_eq : Fiᶜ = superlevelSet K θ c t ∪
          ⋃ (j : Fin (2 ^ m)) (_ : j ≠ i), filledHull (J j) := by
        rw [hFi_eq]; ext z
        simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_le, mem_union,
          mem_superlevelSet_iff, mem_iUnion, exists_prop]
        refine ⟨?_, ?_⟩
        · rintro (hzJi | hzt)
          · by_cases hgt : t < qrGreen K θ c z
            · exact Or.inl hgt
            · right; push Not at hgt
              have hzr : z ∈ (superlevelSet K θ c r)ᶜ := by
                rw [mem_compl_iff, mem_superlevelSet_iff, not_lt]
                have htr : t < r := by dsimp [r]; linarith
                linarith
              rw [hUr_compl] at hzr
              rcases mem_iUnion.mp hzr with ⟨j, hzj⟩
              exact ⟨j, fun hij ↦ hzJi (hij ▸ hzj), hzj⟩
          · exact Or.inl hzt
        · rintro (hzt | ⟨j, hij, hzj⟩)
          · exact Or.inr hzt
          · exact Or.inl fun hzi ↦ disjoint_left.mp (hJ_hull_disj hij) hzj hzi
      have hFic_conn : IsConnected Fiᶜ := by
        rw [hFic_eq]
        have hU_conn := isConnected_superlevelSet hK θ c ht
        have h_each : ∀ j : Fin (2 ^ m), j ≠ i →
            IsConnected (superlevelSet K θ c t ∪ filledHull (J j)) := by
          intro j _
          obtain ⟨w, hwJ⟩ := (hJ_jc j).isConnected.nonempty
          have hwU : w ∈ superlevelSet K θ c t := by
            rw [mem_superlevelSet_iff]
            have hwG : qrGreen K θ c w = r := hJ_sub_Er j hwJ
            dsimp [r] at hwG; linarith
          have hconn_hull : IsConnected (filledHull (J j)) := by
            rw [← (hJ_jc j).closure_jordanInside]
            exact (hJ_jc j).isConnected_jordanInside.closure
          exact hU_conn.union ⟨w, hwU, (TauCeti.jordanInside_union_self (J j)).subset (Or.inr hwJ)⟩
            hconn_hull
        have heq_u : superlevelSet K θ c t ∪ ⋃ (j : Fin (2 ^ m)) (_ : j ≠ i), filledHull (J j) =
            superlevelSet K θ c t ∪ ⋃ (j : {j : Fin (2 ^ m) // j ≠ i}),
              (superlevelSet K θ c t ∪ filledHull (J j.1)) := by
          ext z; simp only [mem_union, mem_iUnion, exists_prop, Subtype.exists]
          exact ⟨fun h ↦ h.elim Or.inl fun ⟨j, hj, hzj⟩ ↦ Or.inr ⟨j, hj, Or.inr hzj⟩,
            fun h ↦ h.elim Or.inl fun ⟨j, hj, hzj⟩ ↦ hzj.elim Or.inl fun h2 ↦ Or.inr ⟨j, hj, h2⟩⟩
        rw [heq_u]
        refine ⟨hU_conn.1.mono subset_union_left, fun A B hA hB hsub hneA hneB ↦ ?_⟩
        by_cases hA0 : (superlevelSet K θ c t ∩ A).Nonempty
        · by_cases hB0 : (superlevelSet K θ c t ∩ B).Nonempty
          · obtain ⟨y, hy0, hyAB⟩ :=
              hU_conn.2 A B hA hB (subset_union_left.trans hsub) hA0 hB0
            exact ⟨y, Or.inl hy0, hyAB⟩
          · have hsubA : superlevelSet K θ c t ⊆ A := fun z hz ↦
              (hsub (Or.inl hz)).resolve_right fun hzB ↦ hB0 ⟨z, hz, hzB⟩
            obtain ⟨b, hbU, hbB⟩ := hneB
            rcases hbU with hb0 | hb_iU
            · exact absurd ⟨b, hb0, hbB⟩ hB0
            · rcases mem_iUnion.mp hb_iU with ⟨j₀, hbj₀⟩
              obtain ⟨w, hwJ⟩ := (hJ_jc j₀.1).isConnected.nonempty
              have hw0 : w ∈ superlevelSet K θ c t := by
                rw [mem_superlevelSet_iff]; have hwG : qrGreen K θ c w = r := hJ_sub_Er j₀.1 hwJ
                dsimp [r] at hwG; linarith
              have hj₀_sub : superlevelSet K θ c t ∪ filledHull (J j₀.1) ⊆ A ∪ B :=
                (subset_iUnion (fun j : {j : Fin (2 ^ m) // j ≠ i} ↦
                  superlevelSet K θ c t ∪ filledHull (J j.1)) j₀).trans
                  (subset_union_right.trans hsub)
              obtain ⟨y, hyj₀, hyAB⟩ := (h_each j₀.1 j₀.2).2 A B hA hB hj₀_sub
                ⟨w, Or.inl hw0, hsubA hw0⟩ ⟨b, hbj₀, hbB⟩
              exact ⟨y, Or.inr (mem_iUnion.mpr ⟨j₀, hyj₀⟩), hyAB⟩
        · have hsubB : superlevelSet K θ c t ⊆ B := fun z hz ↦
            (hsub (Or.inl hz)).resolve_left fun hzA ↦ hA0 ⟨z, hz, hzA⟩
          obtain ⟨a, haU, haA⟩ := hneA
          rcases haU with ha0 | ha_iU
          · exact absurd ⟨a, ha0, haA⟩ hA0
          · rcases mem_iUnion.mp ha_iU with ⟨j₀, haj₀⟩
            obtain ⟨w, hwJ⟩ := (hJ_jc j₀.1).isConnected.nonempty
            have hw0 : w ∈ superlevelSet K θ c t := by
              rw [mem_superlevelSet_iff]; have hwG : qrGreen K θ c w = r := hJ_sub_Er j₀.1 hwJ
              dsimp [r] at hwG; linarith
            have hj₀_sub : superlevelSet K θ c t ∪ filledHull (J j₀.1) ⊆ A ∪ B :=
              (subset_iUnion (fun j : {j : Fin (2 ^ m) // j ≠ i} ↦
                superlevelSet K θ c t ∪ filledHull (J j.1)) j₀).trans
                (subset_union_right.trans hsub)
            obtain ⟨y, hyj₀, hyAB⟩ := (h_each j₀.1 j₀.2).2 A B hA hB hj₀_sub
              ⟨a, haj₀, haA⟩ ⟨w, Or.inl hw0, hsubB hw0⟩
            exact ⟨y, Or.inr (mem_iUnion.mpr ⟨j₀, hyj₀⟩), hyAB⟩
      have hfr_conn : IsConnected (frontier Fi) :=
        Topology.isConnected_frontier_of_compact_connected_compl hFi_comp hFi_conn hFic_conn
      have hfr_eq : frontier Fi = P i := by
        have hFi_in : Fi ⊆ jordanInside (J i) := by
          intro z hz; rw [hFi_eq] at hz
          rw [← TauCeti.jordanInside_union_self (J i)] at hz
          refine hz.1.resolve_right fun hzJ ↦ ?_
          have hzG : qrGreen K θ c z = r := hJ_sub_Er i hzJ
          have hzt := hz.2; dsimp [r] at hzG; linarith
        have hFi_eq' : Fi = jordanInside (J i) ∩ (superlevelSet K θ c t)ᶜ := by
          ext z; rw [hFi_eq]
          simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_superlevelSet_iff, not_lt]
          exact ⟨fun ⟨_, hzt⟩ ↦ ⟨hFi_in (hFi_eq ▸ ⟨‹_›, hzt⟩), hzt⟩,
            fun ⟨hzin, hzt⟩ ↦ ⟨TauCeti.jordanInside_subset_filledHull _ hzin, hzt⟩⟩
        rw [frontier, hFi_comp.isClosed.closure_eq]
        ext z; simp only [P, Set.mem_sdiff, mem_inter_iff]
        constructor
        · rintro ⟨hzFi, hnot_int⟩
          refine ⟨?_, hFi_in hzFi⟩
          have hzt : qrGreen K θ c z ≤ t := by rw [hFi_eq] at hzFi; exact hzFi.2
          refine le_antisymm hzt (le_of_not_gt fun hlt_z ↦ hnot_int ?_)
          have hopen_sub : jordanInside (J i) ∩ {w : ℂ | qrGreen K θ c w < t} ⊆ Fi := by
            intro w ⟨hwin, hwlt⟩; rw [hFi_eq']; exact ⟨hwin, by
              rw [mem_compl_iff, mem_superlevelSet_iff, not_lt]; exact hwlt.le⟩
          exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
            (((hJ_jc i).isOpen_jordanInside.inter
              (isOpen_lt (continuous_qrGreen hK θ c) continuous_const)).mem_nhds
              ⟨hFi_in hzFi, hlt_z⟩) hopen_sub)
        · rintro ⟨hzE, hzin⟩
          have hzFi : z ∈ Fi := by
            rw [hFi_eq']; exact ⟨hzin, by
              rw [mem_compl_iff, mem_superlevelSet_iff, not_lt]; exact le_of_eq hzE⟩
          refine ⟨hzFi, fun hz_int ↦ ?_⟩
          have hfrU : z ∈ frontier (superlevelSet K θ c t) :=
            (frontier_superlevelSet_eq hK θ c ht).symm ▸ hzE
          obtain ⟨w, hwFi, hwU⟩ := _root_.mem_closure_iff.mp hfrU.1 _ isOpen_interior hz_int
          have hwFi' : w ∈ Fi := interior_subset hwFi
          rw [hFi_eq'] at hwFi'; exact hwFi'.2 hwU
      rwa [hfr_eq] at hfr_conn
    have hq_mem : ∀ j : Fin (2 ^ m), q_pt j ∈ equipotentialSet K θ c t := fun j ↦ hq_G j
    let φ_cc : Fin (2 ^ m) → ConnectedComponents ↥(equipotentialSet K θ c t) := fun i ↦
      ConnectedComponents.mk ⟨q_pt i, hq_mem i⟩
    have hφ_bij : Function.Bijective φ_cc := by
      refine ⟨fun i j heq ↦ ?_, fun cc ↦ ?_⟩
      · have hcc_eq : connectedComponentIn (equipotentialSet K θ c t) (q_pt i) =
            connectedComponentIn (equipotentialSet K θ c t) (q_pt j) :=
          (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (hq_mem i) (hq_mem j)).mp heq
        have hclopen : IsClopen {x : ↥(equipotentialSet K θ c t) | x.1 ∈ P i} := by
          refine ⟨?_, ?_⟩
          · have heq_cl : {x : ↥(equipotentialSet K θ c t) | x.1 ∈ P i} =
                Subtype.val ⁻¹' filledHull (J i) := by
              ext x; simp only [P, mem_ofPred_eq, mem_inter_iff, mem_preimage]
              refine ⟨fun ⟨_, hxin⟩ ↦ TauCeti.jordanInside_subset_filledHull _ hxin, fun hxh ↦ ?_⟩
              rw [← TauCeti.jordanInside_union_self (J i)] at hxh
              refine ⟨x.2, hxh.resolve_right fun hxJi ↦ ?_⟩
              have h1 : qrGreen K θ c x.1 = t := x.2
              have h2 : qrGreen K θ c x.1 = r := hJ_sub_Er i hxJi
              dsimp [r] at h2; linarith
            rw [heq_cl]
            exact (hJ_jc i).isCompact_filledHull.isClosed.preimage continuous_subtype_val
          · have heq_op : {x : ↥(equipotentialSet K θ c t) | x.1 ∈ P i} =
                Subtype.val ⁻¹' jordanInside (J i) := by
              ext x; simp [P]
            rw [heq_op]; exact (hJ_jc i).isOpen_jordanInside.preimage continuous_subtype_val
        have hcc_sub_clopen :
            connectedComponent (⟨q_pt i, hq_mem i⟩ : ↥(equipotentialSet K θ c t)) ⊆
              {x : ↥(equipotentialSet K θ c t) | x.1 ∈ P i} := by
          rcases isPreconnected_connectedComponent.subset_or_subset
            hclopen.2 hclopen.1.isOpen_compl disjoint_compl_right (by simp) with hsub | hcompl
          · exact hsub
          · exact absurd (⟨hq_mem i, hq_in i⟩ : (⟨q_pt i, hq_mem i⟩ :
              ↥(equipotentialSet K θ c t)) ∈ {x | x.1 ∈ P i})
              (hcompl mem_connectedComponent)
        have hsub_Pi : connectedComponentIn (equipotentialSet K θ c t) (q_pt j) ⊆ P i := by
          intro z hz
          have hz_mk : ConnectedComponents.mk
              (⟨z, connectedComponentIn_subset _ _ hz⟩ : ↥(equipotentialSet K θ c t)) =
              ConnectedComponents.mk ⟨q_pt i, hq_mem i⟩ :=
            (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
              (connectedComponentIn_subset _ _ hz) (hq_mem i)).mpr
              (((connectedComponentIn_eq hz).symm).trans hcc_eq.symm)
          have hz_cc : (⟨z, connectedComponentIn_subset _ _ hz⟩ :
              ↥(equipotentialSet K θ c t)) ∈
              connectedComponent (⟨q_pt i, hq_mem i⟩ : ↥(equipotentialSet K θ c t)) :=
            (ConnectedComponents.coe_eq_coe.mp hz_mk) ▸ mem_connectedComponent
          exact hcc_sub_clopen hz_cc
        by_contra hij
        exact disjoint_left.mp (hP_disj hij) (hsub_Pi (mem_connectedComponentIn (hq_mem j)))
          ⟨hq_mem j, hq_in j⟩
      · obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe cc
        have hx₀P : x₀.1 ∈ ⋃ i : Fin (2 ^ m), P i := hP_union ▸ x₀.2
        rcases mem_iUnion.mp hx₀P with ⟨i, hxi⟩
        refine ⟨i, ?_⟩
        rw [← hx₀, ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (hq_mem i) x₀.2]
        exact connectedComponentIn_eq ((hP_conn i).isPreconnected.subset_connectedComponentIn
          (⟨hq_mem i, hq_in i⟩ : q_pt i ∈ P i) inter_subset_left hxi)
    let eqv := Equiv.ofBijective φ_cc hφ_bij
    have hfin_t : Finite (ConnectedComponents ↥(equipotentialSet K θ c t)) :=
      Finite.of_equiv (Fin (2 ^ m)) eqv
    have hcard_t : @Nat.card (ConnectedComponents ↥(equipotentialSet K θ c t)) = 2 ^ m :=
      (Nat.card_congr eqv.symm).trans (Nat.card_fin (2 ^ m))
    have hFi_closed : ∀ i : Fin (2 ^ m), IsClosed (Fi_fam i) := fun i ↦
      (hFi_spec i).2.2.isClosed
    have hFi_disj : Pairwise (Function.onFun Disjoint Fi_fam) := fun i j hij ↦
      (hJ_hull_disj hij).mono
        (fun _ hz ↦ by rw [(hFi_spec i).1] at hz; exact hz.1)
        (fun _ hz ↦ by rw [(hFi_spec j).1] at hz; exact hz.1)
    have hUt_compl : (superlevelSet K θ c t)ᶜ = ⋃ i : Fin (2 ^ m), Fi_fam i := by
      ext z; simp only [mem_compl_iff, mem_superlevelSet_iff, not_lt, mem_iUnion]
      constructor
      · intro hzt
        have hzr : z ∈ (superlevelSet K θ c r)ᶜ := by
          rw [mem_compl_iff, mem_superlevelSet_iff, not_lt]
          dsimp [r]; linarith
        rw [hUr_compl] at hzr
        rcases mem_iUnion.mp hzr with ⟨i, hzi⟩
        exact ⟨i, (hFi_spec i).1 ▸ ⟨hzi, hzt⟩⟩
      · rintro ⟨i, hzi⟩
        exact ((hFi_spec i).1 ▸ hzi).2
    obtain ⟨hfin_Ut, hcard_Ut⟩ :=
      card_connectedComponents_iUnion_of_closed_disjoint
        hFi_closed hFi_disj fun i ↦ (hFi_spec i).2.1
    rw [← hUt_compl] at hfin_Ut hcard_Ut
    obtain ⟨hfin_sph, hcard_sph⟩ :=
      card_connectedComponents_of_homeomorph
        (homeomorphComplSuperlevelSetSpherical K θ c t) hfin_Ut hcard_Ut
    exact ⟨⟨hfin_t, hfin_sph, hfin_Ut, hcard_t, hcard_sph, hcard_Ut⟩,
      fun hstrict ↦ absurd hstrict
        (not_lt_of_ge (heq_crit.symm.le : (2 : ℝ) ^ m * t ≤ qrGreen K θ c 0))⟩

end Papers.arxiv_2408_11256
