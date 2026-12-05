module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, Pascal J.
   Thomas, "Lipschitzness of the width and diameter functions of convex bodies in $\mathbb
   R^n$", arXiv:2406.12537, https://arxiv.org/abs/2406.12537. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12537.PoleSphereDegree

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Interior Pole Duality and Proposition 10

Formalizes the interior pole bound and Proposition 10 of Section 3 (*Dual approach to $\omega_K$*)
of Mushkarov, Nikolov, and Thomas (*Lipschitzness of the width and diameter functions of convex
bodies in $\mathbb{R}^n$*, `arXiv:2406.12537`):

* `thickness_le_poleDiam_of_mem_interior`: $\omega_K \le e_K(O)$ for every interior point
  $O \in \mathrm{int}(K)$.
* `thickness_le_poleDiam`: $\omega_K \le e_K(O)$ for every $O \in E$.
* `thickness_eq_poleThickness_and_liminf` (**Proposition 10**):
  $\omega_K = \varepsilon_K = \tilde{\varepsilon}_K$ for any convex body $K$ with nonempty interior.

## Main declarations

* `Papers.arxiv_2406_12537.thickness_le_poleDiam_of_mem_interior`
* `Papers.arxiv_2406_12537.thickness_le_poleDiam`
* `Papers.arxiv_2406_12537.thickness_eq_poleThickness_and_liminf`

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 3, lines 472–480):
  - Proposition 10 (lines 472–474): `thickness_le_poleDiam_of_mem_interior`,
    `thickness_le_poleDiam`, `thickness_eq_poleThickness_and_liminf`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_12537

/-! ### Interior pole bound and Proposition 10 -/

section InteriorAndProposition10

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma unit_smul_norm_int {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']

/-- For every interior point $O \in \mathrm{int}(K)$ of a convex body $K$,
$\omega_K \le e_K(O)$. -/
theorem thickness_le_poleDiam_of_mem_interior [FiniteDimensional ℝ E]
    {K : ConvexBody E} {O : E} (hO : O ∈ interior (K : Set E)) :
    thickness K ≤ poleDiam K O := by
  by_cases hnt : Nontrivial E
  · have : Nontrivial E := hnt
    by_contra hlt
    push Not at hlt
    let ε : ℝ := (thickness K - poleDiam K O) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨r, hr_pos, hr_ball⟩ := (Metric.isOpen_iff (α := E)).mp isOpen_interior O hO
    let r₀ : ℝ := r / 2
    have hr₀_pos : 0 < r₀ := half_pos hr_pos
    let C : Set E := (fun x : E ↦ x - O) '' (K : Set E)
    have hC_ne : C.Nonempty := K.nonempty.image _
    have hC_comp : IsCompact C := K.isCompact.image (continuous_id.sub continuous_const)
    have hC_conv : Convex ℝ C := by
      have heq : C = (fun x : E ↦ -O + x) '' (K : Set E) := by
        ext z; simp [C, sub_eq_neg_add]
      rw [heq]
      exact K.convex.translate (-O)
    have hC_ball : Metric.closedBall (0 : E) r₀ ⊆ C := by
      intro z hz
      rw [mem_closedBall_zero_iff] at hz
      have hmem_ball : z + O ∈ Metric.ball O r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
        dsimp only [r₀] at hz
        linarith
      exact ⟨z + O, interior_subset (hr_ball hmem_ball), add_sub_cancel_right z O⟩
    let M : ℝ := maxDiam K + 1
    have hM_bound : ∀ z ∈ C, ‖z‖ ≤ M := by
      rintro _ ⟨x, hx, rfl⟩
      have hOK : O ∈ (K : Set E) := interior_subset hO
      calc ‖x - O‖ = dist x O := (dist_eq_norm x O).symm
        _ ≤ maxDiam K := by
          rw [maxDiam_def]
          exact Metric.dist_le_diam_of_mem K.isBounded hx hOK
        _ ≤ M := by dsimp only [M]; linarith
    have hM_pos : 0 < M := by dsimp only [M]; linarith [maxDiam_nonneg K]
    let ε' : ℝ := ε / (2 * M ^ 2)
    have hε' : 0 < ε' := div_pos hε_pos (mul_pos two_pos (sq_pos_of_pos hM_pos))
    have hex_max : ∀ u : E, ∃ p ∈ C,
        ∀ z ∈ C, inner ℝ z u - ε' * ‖z‖ ^ 2 ≤ inner ℝ p u - ε' * ‖p‖ ^ 2 := by
      intro u
      have hcont : Continuous (fun z : E ↦ inner ℝ z u - ε' * ‖z‖ ^ 2) :=
        (continuous_id.inner continuous_const).sub (continuous_const.mul (continuous_norm.pow 2))
      obtain ⟨p, hp_mem, hp_max⟩ := hC_comp.exists_isMaxOn hC_ne hcont.continuousOn
      exact ⟨p, hp_mem, fun z hz ↦ hp_max hz⟩
    choose p hp_mem hp_max using hex_max
    have hp_unique : ∀ u : E, ∀ z₁ ∈ C, ∀ z₂ ∈ C,
        (∀ z ∈ C, inner ℝ z u - ε' * ‖z‖ ^ 2 ≤ inner ℝ z₁ u - ε' * ‖z₁‖ ^ 2) →
        (∀ z ∈ C, inner ℝ z u - ε' * ‖z‖ ^ 2 ≤ inner ℝ z₂ u - ε' * ‖z₂‖ ^ 2) →
        z₁ = z₂ := by
      intro u z₁ hz₁ z₂ hz₂ h1 h2
      let mid : E := (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂
      have hm_mem : mid ∈ C := hC_conv hz₁ hz₂ (by norm_num) (by norm_num) (by norm_num)
      have hmid_le := h1 mid hm_mem
      have h12 : inner ℝ z₁ u - ε' * ‖z₁‖ ^ 2 = inner ℝ z₂ u - ε' * ‖z₂‖ ^ 2 :=
        le_antisymm (h2 z₁ hz₁) (h1 z₂ hz₂)
      have hpara : ‖z₁ + z₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 = 2 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) := by
        rw [norm_add_sq_real, norm_sub_sq_real]
        ring
      have hm_norm : ‖mid‖ ^ 2 = (1 / 4 : ℝ) * ‖z₁ + z₂‖ ^ 2 := by
        have : mid = (1 / 2 : ℝ) • (z₁ + z₂) := by dsimp only [mid]; module
        rw [this, norm_smul, Real.norm_of_nonneg (by norm_num)]
        ring
      have hm_inner : inner ℝ mid u = (1 / 2 : ℝ) * (inner ℝ z₁ u + inner ℝ z₂ u) := by
        dsimp only [mid]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        ring
      have hsq_le : ε' * ‖z₁ - z₂‖ ^ 2 ≤ 0 := by nlinarith
      have hnorm0 : ‖z₁ - z₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq_le hε'
      have hnorm_eq0 : ‖z₁ - z₂‖ = 0 :=
        le_antisymm (by nlinarith [norm_nonneg (z₁ - z₂)]) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq0)
    have hp_cont : Continuous p := by
      rw [continuous_iff_seqContinuous]
      intro useq u hu_lim
      by_contra hnot
      rw [Metric.tendsto_nhds] at hnot
      push Not at hnot
      obtain ⟨η, hη_pos, hfreq⟩ := hnot
      obtain ⟨φ, hφ_mono, hφ_ge⟩ := Filter.extraction_of_frequently_atTop hfreq
      obtain ⟨zstar, hzstar_mem, ψ, hψ_mono, hz_lim⟩ :=
        hC_comp.tendsto_subseq (fun k ↦ hp_mem (useq (φ k)))
      have hsub_u : Tendsto (fun j ↦ useq (φ (ψ j))) atTop (nhds u) :=
        hu_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop
      have hzstar_max : ∀ z ∈ C,
          inner ℝ z u - ε' * ‖z‖ ^ 2 ≤ inner ℝ zstar u - ε' * ‖zstar‖ ^ 2 := by
        intro z hz
        have hlhs : Tendsto (fun j ↦ inner ℝ z (useq (φ (ψ j))) - ε' * ‖z‖ ^ 2) atTop
            (nhds (inner ℝ z u - ε' * ‖z‖ ^ 2)) :=
          (tendsto_const_nhds.inner hsub_u).sub tendsto_const_nhds
        have hrhs : Tendsto (fun j ↦ inner ℝ (p (useq (φ (ψ j)))) (useq (φ (ψ j))) -
            ε' * ‖p (useq (φ (ψ j)))‖ ^ 2) atTop
            (nhds (inner ℝ zstar u - ε' * ‖zstar‖ ^ 2)) :=
          (hz_lim.inner hsub_u).sub (tendsto_const_nhds.mul (hz_lim.norm.pow 2))
        exact le_of_tendsto_of_tendsto hlhs hrhs
          (Filter.Eventually.of_forall fun j ↦ hp_max (useq (φ (ψ j))) z hz)
      have heq_z : zstar = p u :=
        hp_unique u zstar hzstar_mem (p u) (hp_mem u) hzstar_max (hp_max u)
      rw [heq_z] at hz_lim
      obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hz_lim) η hη_pos)
      have h1 := hJ J le_rfl
      have h2 := hφ_ge (ψ J)
      dsimp only [Function.comp] at h1 h2
      linarith
    have hp_inner_pos : ∀ u ∈ sphere (0 : E) 1, 0 < inner ℝ (p u) u := by
      intro u hu
      have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      let t₀ : ℝ := min r₀ (1 / (2 * ε'))
      have ht₀_pos : 0 < t₀ := lt_min hr₀_pos (div_pos one_pos (mul_pos two_pos hε'))
      have hz₀_mem : t₀ • u ∈ C := by
        refine hC_ball ?_
        rw [mem_closedBall_zero_iff, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg ht₀_pos.le]
        exact min_le_left _ _
      have hmax := hp_max u (t₀ • u) hz₀_mem
      have hval_z₀ : inner ℝ (t₀ • u) u - ε' * ‖t₀ • u‖ ^ 2 =
          t₀ * (1 - ε' * t₀) := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, norm_smul, hu_norm,
          mul_one, Real.norm_of_nonneg ht₀_pos.le]
        ring
      have ht₀_le : ε' * t₀ ≤ 1 / 2 := by
        have hle : t₀ ≤ 1 / (2 * ε') := min_le_right _ _
        have hmul := (le_div_iff₀ (mul_pos two_pos hε')).mp hle
        linarith
      have hpos_z₀ : 0 < t₀ * (1 - ε' * t₀) :=
        mul_pos ht₀_pos (by linarith)
      have hnonneg_p : 0 ≤ ε' * ‖p u‖ ^ 2 := mul_nonneg hε'.le (sq_nonneg _)
      linarith
    let n : ℕ := Module.finrank ℝ E
    have hn_pos : 0 < n := Module.finrank_pos (R := ℝ) (M := E)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    let bE : OrthonormalBasis (Fin (m + 1)) ℝ E :=
      (stdOrthonormalBasis ℝ E).reindex (finCongr hm)
    let q : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) := fun v ↦
      bE.repr (p (bE.repr.symm v))
    have hq_cont : Continuous q :=
      bE.repr.continuous.comp (hp_cont.comp bE.repr.symm.continuous)
    have hq_inner_pos : ∀ s : AntipodalSphere (m + 1), 0 < inner ℝ (q s.1) s.1 := by
      intro s
      have husph : bE.repr.symm s.1 ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp s.2
      have hinner_eq : inner ℝ (q s.1) s.1 =
          inner ℝ (p (bE.repr.symm s.1)) (bE.repr.symm s.1) := by
        dsimp only [q]
        simpa using bE.repr.inner_map_map (p (bE.repr.symm s.1)) (bE.repr.symm s.1)
      rw [hinner_eq]
      exact hp_inner_pos _ husph
    have hq_ne : ∀ s : AntipodalSphere (m + 1), q s.1 ≠ 0 := by
      intro s h0
      have := hq_inner_pos s
      rw [h0, inner_zero_left] at this
      linarith
    let f : AntipodalSphere (m + 1) → AntipodalSphere (m + 1) := fun s ↦
      ⟨‖q s.1‖⁻¹ • q s.1, mem_sphere_zero_iff_norm.mpr (unit_smul_norm_int (hq_ne s))⟩
    have hf_cont : Continuous f :=
      Continuous.subtype_mk
        ((hq_cont.comp continuous_subtype_val).norm.inv₀
          (fun s ↦ norm_ne_zero_iff.mpr (hq_ne s)) |>.smul
          (hq_cont.comp continuous_subtype_val)) _
    have hf_pos : ∀ s : AntipodalSphere (m + 1), 0 < inner ℝ (f s).1 s.1 := by
      intro s
      change 0 < inner ℝ (‖q s.1‖⁻¹ • q s.1) s.1
      rw [real_inner_smul_left]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hq_ne s))) (hq_inner_pos s)
    obtain ⟨s₀, hs₀⟩ := exists_antipodal_of_inner_pos hf_cont hf_pos
    let u : E := bE.repr.symm s₀.1
    have hu_sph : u ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp s₀.2
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
    have hneg_u : -u = bE.repr.symm (Multiplicative.ofAdd (1 : ZMod 2) • s₀).1 := by
      have hval : (Multiplicative.ofAdd (1 : ZMod 2) • s₀).1 = -s₀.1 := by simp
      rw [hval, map_neg]
    have hp_opp : ‖p (-u)‖⁻¹ • p (-u) = -(‖p u‖⁻¹ • p u) := by
      have h1 : ‖q (Multiplicative.ofAdd (1 : ZMod 2) • s₀).1‖⁻¹ •
            q (Multiplicative.ofAdd (1 : ZMod 2) • s₀).1 =
          -(‖q s₀.1‖⁻¹ • q s₀.1) := hs₀
      have h2 := congrArg bE.repr.symm h1
      simp only [q, LinearIsometryEquiv.norm_map, map_smul, map_neg,
        LinearIsometryEquiv.symm_apply_apply] at h2
      rw [hneg_u]
      exact h2
    have hp1_pos : 0 < ‖p u‖ := norm_pos_iff.mpr fun h0 ↦ by
      have := hp_inner_pos u hu_sph
      rw [h0, inner_zero_left] at this
      linarith
    have hp2_pos : 0 < ‖p (-u)‖ := norm_pos_iff.mpr fun h0 ↦ by
      have hu_neg_sph : -u ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_neg]; exact hu_norm
      have := hp_inner_pos (-u) hu_neg_sph
      rw [h0, inner_zero_left] at this
      linarith
    have hp_rel : ‖p (-u)‖ • p u + ‖p u‖ • p (-u) = 0 := by
      have hmul := congrArg (fun v : E ↦ (‖p u‖ * ‖p (-u)‖) • v) hp_opp
      have h1 : (‖p u‖ * ‖p (-u)‖) • (‖p (-u)‖⁻¹ • p (-u)) = ‖p u‖ • p (-u) := by
        rw [smul_smul]
        congr 1
        field_simp [hp2_pos.ne']
      have h2 : (‖p u‖ * ‖p (-u)‖) • -(‖p u‖⁻¹ • p u) = -(‖p (-u)‖ • p u) := by
        rw [smul_neg, smul_smul]
        congr 2
        field_simp [hp1_pos.ne']
      rw [h1, h2] at hmul
      calc ‖p (-u)‖ • p u + ‖p u‖ • p (-u)
          = ‖p (-u)‖ • p u + -(‖p (-u)‖ • p u) := by rw [← hmul]
        _ = 0 := add_neg_cancel _
    obtain ⟨x₁, hx₁K, hx₁_eq⟩ := hp_mem u
    obtain ⟨x₂, hx₂K, hx₂_eq⟩ := hp_mem (-u)
    have hdenom_pos : 0 < ‖p u‖ + ‖p (-u)‖ := add_pos hp1_pos hp2_pos
    let t : ℝ := ‖p u‖ / (‖p u‖ + ‖p (-u)‖)
    have hO_line : O = (1 - t) • x₁ + t • x₂ := by
      have h1t : 1 - t = ‖p (-u)‖ / (‖p u‖ + ‖p (-u)‖) := by
        dsimp only [t]; field_simp [hdenom_pos.ne']; ring
      have hx₁ : x₁ = p u + O := sub_eq_iff_eq_add.mp hx₁_eq
      have hx₂ : x₂ = p (-u) + O := sub_eq_iff_eq_add.mp hx₂_eq
      rw [h1t, hx₁, hx₂]
      dsimp only [t]
      have hsum1 : ‖p (-u)‖ / (‖p u‖ + ‖p (-u)‖) + ‖p u‖ / (‖p u‖ + ‖p (-u)‖) = 1 := by
        field_simp [hdenom_pos.ne']; ring
      symm
      calc (‖p (-u)‖ / (‖p u‖ + ‖p (-u)‖)) • (p u + O) +
            (‖p u‖ / (‖p u‖ + ‖p (-u)‖)) • (p (-u) + O)
          = (‖p u‖ + ‖p (-u)‖)⁻¹ • (‖p (-u)‖ • p u + ‖p u‖ • p (-u)) +
              (‖p (-u)‖ / (‖p u‖ + ‖p (-u)‖) + ‖p u‖ / (‖p u‖ + ‖p (-u)‖)) • O := by
            rw [div_eq_inv_mul, div_eq_inv_mul]
            module
        _ = O := by rw [hp_rel, smul_zero, zero_add, hsum1, one_smul]
    have hwid_pos : thickness K - ε ≤ inner ℝ (p u - p (-u)) u := by
      have hs1 : K.innerSupportFun u ≤ inner ℝ (p u) u + inner ℝ O u + ε' * M ^ 2 := by
        rw [K.innerSupportFun_def]
        refine csSup_le (K.nonempty.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        dsimp only
        have hmem_z : x - O ∈ C := ⟨x, hx, rfl⟩
        have hm1 := hp_max u (x - O) hmem_z
        have hnorm_z : ‖x - O‖ ≤ M := hM_bound (x - O) hmem_z
        have hsq_z : ‖x - O‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (x - O)]
        rw [inner_sub_left] at hm1
        nlinarith [norm_nonneg (p u)]
      have hs2 : K.innerSupportFun (-u) ≤ inner ℝ (p (-u)) (-u) + inner ℝ O (-u) + ε' * M ^ 2 := by
        rw [K.innerSupportFun_def]
        refine csSup_le (K.nonempty.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        dsimp only
        have hmem_z : x - O ∈ C := ⟨x, hx, rfl⟩
        have hm2 := hp_max (-u) (x - O) hmem_z
        have hnorm_z : ‖x - O‖ ≤ M := hM_bound (x - O) hmem_z
        have hsq_z : ‖x - O‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (x - O)]
        rw [inner_sub_left] at hm2
        nlinarith [norm_nonneg (p (-u))]
      have hdir : thickness K ≤ K.innerSupportFun u + K.innerSupportFun (-u) := by
        rw [← K.innerWidth_def, ← dirWidth_def]
        exact thickness_le_dirWidth K hu_sph
      rw [inner_sub_left]
      rw [inner_neg_right, inner_neg_right] at hs2
      have h2ε : 2 * (ε' * M ^ 2) = ε := by
        dsimp only [ε']
        field_simp [hM_pos.ne']
      linarith
    have hdiff_x : x₁ - x₂ = p u - p (-u) := by
      rw [sub_eq_iff_eq_add.mp hx₁_eq, sub_eq_iff_eq_add.mp hx₂_eq]
      abel
    have hlen_ge : thickness K - ε ≤ ‖x₁ - x₂‖ := by
      rw [hdiff_x]
      exact hwid_pos.trans ((real_inner_le_norm _ _).trans_eq (by rw [hu_norm, mul_one]))
    have hle := hlen_ge.trans (le_poleDiam_of_mem K hx₁K hx₂K hO_line)
    dsimp only [ε] at hle
    linarith
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    have hsph : sphere (0 : E) 1 = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      rw [mem_sphere_zero_iff_norm, Subsingleton.elim x 0, norm_zero] at hx
      norm_num at hx
    rw [thickness_def, hsph]
    simp [poleDiam_nonneg]

/-- For every point $O \in E$ and every convex body $K$, $\omega_K \le e_K(O)$. -/
theorem thickness_le_poleDiam [FiniteDimensional ℝ E] (K : ConvexBody E) (O : E) :
    thickness K ≤ poleDiam K O := by
  by_cases hO : O ∈ interior (K : Set E)
  · exact thickness_le_poleDiam_of_mem_interior hO
  · have hcl : O ∈ closure ((K : Set E)ᶜ) := by
      rw [closure_compl]
      exact hO
    by_contra hlt
    push Not at hlt
    let ε : ℝ := (thickness K - poleDiam K O) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have husc := upperSemicontinuousAt_poleDiam K O (poleDiam K O + ε) (by linarith)
    rw [Metric.mem_closure_iff] at hcl
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.nhds_basis_ball.eventually_iff.mp husc
    obtain ⟨P, hP_compl, hP_dist⟩ := hcl δ hδ_pos
    have hP_lt : poleDiam K P < poleDiam K O + ε :=
      hδ (by simpa [Metric.mem_ball, dist_comm] using hP_dist)
    obtain ⟨x₀, hx₀⟩ := K.nonempty
    have : Nontrivial E := ⟨⟨x₀, P, fun h ↦ hP_compl (h ▸ hx₀)⟩⟩
    have hP_ge : thickness K ≤ poleDiam K P := thickness_le_poleDiam_of_not_mem K hP_compl
    dsimp only [ε] at hP_lt
    linarith

/-- **Proposition 10** (`arXiv:2406.12537`, Section 3, lines 472–474): for any convex body $K$
with nonempty interior, its thickness $\omega_K$, pole thickness $\varepsilon_K = \inf_O e_K(O)$,
and asymptotic limit inferior $\tilde{\varepsilon}_K = \liminf_{O \to \infty} e_K(O)$ coincide:
$\omega_K = \varepsilon_K = \tilde{\varepsilon}_K$. -/
theorem thickness_eq_poleThickness_and_liminf [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty) :
    thickness K = poleThickness K ∧ poleThickness K = poleAsymptoticInf K := by
  have h1 : thickness K ≤ poleThickness K := by
    rw [poleThickness_def]
    exact le_csInf (Set.range_nonempty (f := poleDiam K))
      (by rintro _ ⟨O, rfl⟩; exact thickness_le_poleDiam K O)
  have h2 : poleThickness K ≤ poleAsymptoticInf K := poleThickness_le_poleAsymptoticInf K
  have h3 : poleAsymptoticInf K ≤ thickness K := poleAsymptoticInf_le_thickness hK
  exact ⟨le_antisymm h1 (h2.trans h3), le_antisymm h2 (h3.trans h1)⟩

end InteriorAndProposition10

end Papers.arxiv_2406_12537
