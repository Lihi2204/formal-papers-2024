module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Yu, Shuqiang Zhu, "Two Colored
   Diagrams for Central Configurations of the Planar Five-vortex Problem", arXiv:2411.09715,
   https://arxiv.org/abs/2411.09715. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09715.DiagramRules

/-!
# Sub-Diagram Constraints (Propositions 4.1–4.6)

This module formalizes the first half of Section 4 (`\label{sec:moreproperty}`, lines 455–631) of
Xiang Yu and Shuqiang Zhu, *Two Colored Diagrams for Central Configurations of the Planar
Five-vortex Problem* (`arXiv:2411.09715`):

* **Proposition 4.1** (`\label{Prp:sumT12}`, lines 466–468): when two $z$-circled vertices are
  $z$-close and no other vertex is $z$-close to them, $\Gamma_1 + \Gamma_2 \neq 0$,
  $\overline{\Lambda} z_{12} w_{12} \sim \Gamma_1 + \Gamma_2$ (repaired from the typographical
  reciprocal $\frac{1}{\Gamma_1 + \Gamma_2}$ — i.e., $\Lambda Z_{12} W_{12} \sim
  \frac{1}{\Gamma_1 + \Gamma_2}$; see `RobertsContinuum.lean` for the formal counterexample
  `not_prp_sumT12_reciprocal_literal` to the literal reciprocal), and the two vertices cannot form a
  $z$-stroke.
* **Corollary 4.2** (`\label{Cor:sumT12}`, lines 471–485).
* **Proposition 4.3** (`\label{Prp:LI}`, lines 497–503).
* **Corollary 4.4** (`\label{Cor:L&Gamma}`, lines 508–537), parts (1)–(4).
* **Proposition 4.5** (`\label{Prp:isolate-z_12}`, lines 544–586).
* **Proposition 4.6** (`\label{Prp:isolate-z_123}`, lines 591–630).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_09715

open Filter Topology
open scoped BigOperators ComplexConjugate

/-! ### Proposition 4.1 -/

/-- Exact pairwise $w$-difference equation from System (6): for $u \neq v$,
$\overline{\Lambda} w_{uv} = (\Gamma_u + \Gamma_v) W_{uv} +
\sum_{j \notin \{u, v\}} \Gamma_j (W_{jv} - W_{ju})$. -/
theorem IsExtendedSolution.conj_lambda_mul_wDiff {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) {u v : Fin N} (huv : u ≠ v) :
    conj Λ * Q.wDiff u v =
      ((Γ u + Γ v : ℝ) : ℂ) * Q.W u v +
        ∑ j ∈ (Finset.univ.erase v).erase u, (Γ j : ℂ) * (Q.W j v - Q.W j u) := by
  have h1 := hQ.eq_w v
  have h2 := hQ.eq_w u
  have hv_mem : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
  have hu_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [← Finset.add_sum_erase _ _ hv_mem] at h1
  rw [← Finset.add_sum_erase _ _ hu_mem] at h2
  have herase_eq : (Finset.univ.erase u).erase v = (Finset.univ.erase v).erase u := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact and_comm
  rw [herase_eq] at h2
  calc conj Λ * Q.wDiff u v
    _ = conj Λ * Q.w v - conj Λ * Q.w u := by simp [ExtendedConfig.wDiff_apply, mul_sub]
    _ = ((Γ u : ℂ) * Q.W u v + ∑ j ∈ (Finset.univ.erase v).erase u, (Γ j : ℂ) * Q.W j v) -
        ((Γ v : ℂ) * Q.W v u + ∑ j ∈ (Finset.univ.erase v).erase u, (Γ j : ℂ) * Q.W j u) := by
      rw [h1, h2]
    _ = ((Γ u : ℂ) * Q.W u v - (Γ v : ℂ) * (-Q.W u v)) +
        ∑ j ∈ (Finset.univ.erase v).erase u, ((Γ j : ℂ) * Q.W j v - (Γ j : ℂ) * Q.W j u) := by
      rw [hQ.skew_W v u, Finset.sum_sub_distrib]; ring
    _ = ((Γ u + Γ v : ℝ) : ℂ) * Q.W u v +
        ∑ j ∈ (Finset.univ.erase v).erase u, (Γ j : ℂ) * (Q.W j v - Q.W j u) := by
      push_cast
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm

/-- Dual pairwise $z$-difference equation from System (6): for $u \neq v$,
$\Lambda z_{uv} = (\Gamma_u + \Gamma_v) Z_{uv} +
\sum_{j \notin \{u, v\}} \Gamma_j (Z_{jv} - Z_{ju})$. -/
theorem IsExtendedSolution.lambda_mul_zDiff {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) {u v : Fin N} (huv : u ≠ v) :
    Λ * Q.zDiff u v =
      ((Γ u + Γ v : ℝ) : ℂ) * Q.Z u v +
        ∑ j ∈ (Finset.univ.erase v).erase u, (Γ j : ℂ) * (Q.Z j v - Q.Z j u) := by
  have h := hQ.swapZW.conj_lambda_mul_wDiff huv
  change conj (conj Λ) * Q.zDiff u v = _ at h
  rwa [RingHomInvPair.comp_apply_eq₂] at h

/-- **Proposition 4.1** (`\label{Prp:sumT12}`, Yu [6], lines 466–468; sharp repaired form):
Suppose a diagram of a singular sequence `S` has two distinct $z$-circled vertices `u` and `v`
which are $z$-close, and none of the other vertices is $z$-close with them. Then:
1. $\Gamma_u + \Gamma_v \neq 0$;
2. $\overline{\Lambda} z_{uv} w_{uv} \sim (\Gamma_u + \Gamma_v)$ (equivalently,
   $\Lambda Z_{uv} W_{uv} \sim \frac{1}{\Gamma_u + \Gamma_v}$);
3. Vertices `u` and `v` cannot form a $z$-stroke (`S.diagram.zStroke u v = false`). -/
theorem SingularSequence.prp_sumT12 {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {u v : Fin N} (huv : u ≠ v)
    (_hcu : S.diagram.zCircle u = true) (_hcv : S.diagram.zCircle v = true)
    (hcl : S.IsZClose u v)
    (hother : ∀ j : Fin N, j ≠ u → j ≠ v → ¬ S.IsZClose u j) :
    Γ u + Γ v ≠ 0 ∧
      AsympSim (fun n ↦ conj Λ * (S.seq n).zDiff u v * (S.seq n).wDiff u v)
        (fun _ ↦ ((Γ u + Γ v : ℝ) : ℂ)) ∧
      S.diagram.zStroke u v = false := by
  have hzlim_eq : S.zLim u = S.zLim v := (S.isZClose_iff_zLim_eq u v).mp hcl
  have hterm_lim : ∀ j ∈ (Finset.univ.erase v).erase u,
      Tendsto (fun n ↦ ((S.seq n).W j v - (S.seq n).W j u) * (S.seq n).zDiff u v)
        atTop (nhds 0) := by
    intro j hj
    have hju : j ≠ u := (Finset.mem_erase.mp hj).1
    have hjv : j ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
    have hzu_ne : S.zLim u - S.zLim j ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ hother j hju hjv ((S.isZClose_iff_zLim_eq u j).mpr heq)
    have hzv_ne : S.zLim v - S.zLim j ≠ 0 := hzlim_eq ▸ hzu_ne
    have hlim_u : Tendsto (fun n ↦ (S.seq n).zDiff j u / S.invEpsSq n)
        atTop (nhds (S.zLim u - S.zLim j)) := by
      simpa [ExtendedConfig.zDiff_apply, sub_div] using
        (S.tendsto_scaled_z u).sub (S.tendsto_scaled_z j)
    have hlim_v : Tendsto (fun n ↦ (S.seq n).zDiff j v / S.invEpsSq n)
        atTop (nhds (S.zLim v - S.zLim j)) := by
      simpa [ExtendedConfig.zDiff_apply, sub_div] using
        (S.tendsto_scaled_z v).sub (S.tendsto_scaled_z j)
    have hlim_uv : Tendsto (fun n ↦ (S.seq n).zDiff u v / S.invEpsSq n) atTop (nhds 0) := hcl
    have hquot : Tendsto (fun n ↦
          -((S.seq n).zDiff u v / S.invEpsSq n) ^ 2 /
            (((S.seq n).zDiff j v / S.invEpsSq n) * ((S.seq n).zDiff j u / S.invEpsSq n)))
        atTop (nhds (-0 ^ 2 / ((S.zLim v - S.zLim j) * (S.zLim u - S.zLim j)))) :=
      (hlim_uv.pow 2).neg.div (hlim_v.mul hlim_u) (mul_ne_zero hzv_ne hzu_ne)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      zero_div] at hquot
    refine hquot.congr fun n ↦ ?_
    have hWu := eq_one_div_of_mul_eq_one_left ((S.sol n).mul_zDiff_of_ne hju)
    have hWv := eq_one_div_of_mul_eq_one_left ((S.sol n).mul_zDiff_of_ne hjv)
    have hdu : (S.seq n).zDiff j u ≠ 0 :=
      sub_ne_zero.mpr ((S.sol n).isCollisionFree_z hju).symm
    have hdv : (S.seq n).zDiff j v ≠ 0 :=
      sub_ne_zero.mpr ((S.sol n).isCollisionFree_z hjv).symm
    have hinv_ne : S.invEpsSq n ≠ 0 := S.invEpsSq_ne_zero n
    have hcocycle : (S.seq n).zDiff j u - (S.seq n).zDiff j v = -(S.seq n).zDiff u v := by
      simp [ExtendedConfig.zDiff_apply]
    rw [hWu, hWv]
    field_simp [hdu, hdv, hinv_ne]
    linear_combination (S.seq n).zDiff u v * hcocycle.symm
  have hprod_lim : Tendsto (fun n ↦ conj Λ * (S.seq n).zDiff u v * (S.seq n).wDiff u v)
      atTop (nhds ((Γ u + Γ v : ℝ) : ℂ)) := by
    have hsum0 : Tendsto (fun n ↦ ∑ j ∈ (Finset.univ.erase v).erase u,
          (Γ j : ℂ) * (((S.seq n).W j v - (S.seq n).W j u) * (S.seq n).zDiff u v))
        atTop (nhds 0) := by
      have h0 : (0 : ℂ) = ∑ j ∈ (Finset.univ.erase v).erase u, (0 : ℂ) := by simp
      rw [h0]
      exact tendsto_finset_sum_complex _ fun j hj ↦ by
        simpa using (hterm_lim j hj).const_mul (Γ j : ℂ)
    have hadd := hsum0.const_add ((Γ u + Γ v : ℝ) : ℂ)
    rw [add_zero] at hadd
    refine hadd.congr fun n ↦ ?_
    have heq := congrArg (· * (S.seq n).zDiff u v) ((S.sol n).conj_lambda_mul_wDiff huv)
    have h1 : (S.seq n).W u v * (S.seq n).zDiff u v = 1 := (S.sol n).mul_zDiff_of_ne huv
    calc ((Γ u + Γ v : ℝ) : ℂ) + ∑ j ∈ (Finset.univ.erase v).erase u,
          (Γ j : ℂ) * (((S.seq n).W j v - (S.seq n).W j u) * (S.seq n).zDiff u v)
      _ = ((Γ u + Γ v : ℝ) : ℂ) * ((S.seq n).W u v * (S.seq n).zDiff u v) +
          (∑ j ∈ (Finset.univ.erase v).erase u,
            (Γ j : ℂ) * ((S.seq n).W j v - (S.seq n).W j u)) * (S.seq n).zDiff u v := by
        rw [h1, mul_one, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
      _ = (((Γ u + Γ v : ℝ) : ℂ) * (S.seq n).W u v +
          ∑ j ∈ (Finset.univ.erase v).erase u,
            (Γ j : ℂ) * ((S.seq n).W j v - (S.seq n).W j u)) * (S.seq n).zDiff u v := by ring
      _ = conj Λ * (S.seq n).wDiff u v * (S.seq n).zDiff u v := heq.symm
      _ = conj Λ * (S.seq n).zDiff u v * (S.seq n).wDiff u v := by ring
  have hsum_ne : Γ u + Γ v ≠ 0 := by
    intro hzero
    have hw_zero : Tendsto (fun n ↦ conj Λ * ((S.seq n).wDiff u v / S.epsSq n))
        atTop (nhds 0) := by
      have hterm2 : ∀ j ∈ (Finset.univ.erase v).erase u,
          Tendsto (fun n ↦ ((S.seq n).W j v - (S.seq n).W j u) / S.epsSq n)
            atTop (nhds 0) := by
        intro j hj
        have hju : j ≠ u := (Finset.mem_erase.mp hj).1
        have hjv : j ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
        have hzu_ne : S.zLim u - S.zLim j ≠ 0 :=
          sub_ne_zero.mpr fun heq ↦ hother j hju hjv ((S.isZClose_iff_zLim_eq u j).mpr heq)
        have hzv_ne : S.zLim v - S.zLim j ≠ 0 := hzlim_eq ▸ hzu_ne
        have hlim_u : Tendsto (fun n ↦ (S.seq n).zDiff j u / S.invEpsSq n)
            atTop (nhds (S.zLim u - S.zLim j)) := by
          simpa [ExtendedConfig.zDiff_apply, sub_div] using
            (S.tendsto_scaled_z u).sub (S.tendsto_scaled_z j)
        have hlim_v : Tendsto (fun n ↦ (S.seq n).zDiff j v / S.invEpsSq n)
            atTop (nhds (S.zLim v - S.zLim j)) := by
          simpa [ExtendedConfig.zDiff_apply, sub_div] using
            (S.tendsto_scaled_z v).sub (S.tendsto_scaled_z j)
        have hlim_uv : Tendsto (fun n ↦ (S.seq n).zDiff u v / S.invEpsSq n) atTop (nhds 0) := hcl
        have hquot : Tendsto (fun n ↦
              -((S.seq n).zDiff u v / S.invEpsSq n) /
                (((S.seq n).zDiff j v / S.invEpsSq n) * ((S.seq n).zDiff j u / S.invEpsSq n)))
            atTop (nhds (-0 / ((S.zLim v - S.zLim j) * (S.zLim u - S.zLim j)))) :=
          hlim_uv.neg.div (hlim_v.mul hlim_u) (mul_ne_zero hzv_ne hzu_ne)
        simp only [neg_zero, zero_div] at hquot
        refine hquot.congr fun n ↦ ?_
        have hWu := eq_one_div_of_mul_eq_one_left ((S.sol n).mul_zDiff_of_ne hju)
        have hWv := eq_one_div_of_mul_eq_one_left ((S.sol n).mul_zDiff_of_ne hjv)
        have hdu : (S.seq n).zDiff j u ≠ 0 :=
          sub_ne_zero.mpr ((S.sol n).isCollisionFree_z hju).symm
        have hdv : (S.seq n).zDiff j v ≠ 0 :=
          sub_ne_zero.mpr ((S.sol n).isCollisionFree_z hjv).symm
        have hnorm_ne : ((S.seq n).normZ : ℂ) ≠ 0 := S.invEpsSq_ne_zero n
        rw [hWu, hWv]
        simp only [SingularSequence.invEpsSq_apply, SingularSequence.epsSq_apply,
          Complex.ofReal_inv, ExtendedConfig.zDiff_apply] at hdu hdv ⊢
        field_simp [hdu, hdv, hnorm_ne]
        ring
      have hsum0 : Tendsto (fun n ↦ ∑ j ∈ (Finset.univ.erase v).erase u,
            (Γ j : ℂ) * (((S.seq n).W j v - (S.seq n).W j u) / S.epsSq n))
          atTop (nhds 0) := by
        have h0 : (0 : ℂ) = ∑ j ∈ (Finset.univ.erase v).erase u, (0 : ℂ) := by simp
        rw [h0]
        exact tendsto_finset_sum_complex _ fun j hj ↦ by
          simpa using (hterm2 j hj).const_mul (Γ j : ℂ)
      refine hsum0.congr fun n ↦ ?_
      have heq := (S.sol n).conj_lambda_mul_wDiff huv
      rw [hzero, Complex.ofReal_zero, zero_mul, zero_add] at heq
      rw [← mul_div_assoc, heq, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ (mul_div_assoc _ _ _).symm
    have hnorm0 : Tendsto (fun n ↦ ‖conj Λ * ((S.seq n).wDiff u v / S.epsSq n)‖)
        atTop (nhds 0) := by simpa using hw_zero.norm
    have hlt := hnorm0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨n, hn⟩ := hlt.exists
    rw [norm_mul, Complex.norm_conj, (S.sol n).norm_lambda, one_mul, norm_div,
      S.norm_epsSq n, div_inv_eq_mul] at hn
    have hZ : ‖(S.seq n).Z u v‖ ≤ (S.seq n).normZ := (S.sol n).norm_Z_le_normZ u v
    have h1 : 1 ≤ ‖(S.seq n).wDiff u v‖ * (S.seq n).normZ := by
      calc (1 : ℝ) = ‖(S.seq n).Z u v * (S.seq n).wDiff u v‖ := by
            rw [(S.sol n).mul_wDiff_of_ne huv, norm_one]
        _ = ‖(S.seq n).Z u v‖ * ‖(S.seq n).wDiff u v‖ := norm_mul _ _
        _ ≤ (S.seq n).normZ * ‖(S.seq n).wDiff u v‖ :=
            mul_le_mul_of_nonneg_right hZ (norm_nonneg _)
        _ = ‖(S.seq n).wDiff u v‖ * (S.seq n).normZ := mul_comm _ _
    linarith
  have hasymp : AsympSim (fun n ↦ conj Λ * (S.seq n).zDiff u v * (S.seq n).wDiff u v)
      (fun _ ↦ ((Γ u + Γ v : ℝ) : ℂ)) := by
    have hneC : ((Γ u + Γ v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum_ne
    rw [AsympSim_def]
    have hd := hprod_lim.div_const ((Γ u + Γ v : ℝ) : ℂ)
    rwa [div_self hneC] at hd
  have hnost : S.diagram.zStroke u v = false := by
    by_contra hst_not
    have hst : S.diagram.zStroke u v = true := Bool.eq_true_of_not_eq_false hst_not
    obtain ⟨⟨Cw, _, hCw⟩, _⟩ := (S.estimate_zStroke huv).1.mp hst
    have hlim0 : Tendsto (fun n ↦ ‖conj Λ * (S.seq n).zDiff u v * (S.seq n).wDiff u v‖)
        atTop (nhds 0) := by
      have hz0 : Tendsto (fun n ↦ Cw * ‖(S.seq n).zDiff u v / S.invEpsSq n‖)
          atTop (nhds 0) := by simpa using hcl.norm.const_mul Cw
      refine squeeze_zero_norm' ?_ hz0
      filter_upwards [hCw] with n hwn
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, Complex.norm_conj,
        (S.sol n).norm_lambda, one_mul, norm_div, S.norm_invEpsSq n]
      rw [S.norm_epsSq n] at hwn
      calc ‖(S.seq n).zDiff u v‖ * ‖(S.seq n).wDiff u v‖
        _ ≤ ‖(S.seq n).zDiff u v‖ * (Cw * ((S.seq n).normZ)⁻¹) :=
          mul_le_mul_of_nonneg_left hwn (norm_nonneg _)
        _ = Cw * (‖(S.seq n).zDiff u v‖ / (S.seq n).normZ) := by ring
    have hlim_pos : Tendsto (fun n ↦ ‖conj Λ * (S.seq n).zDiff u v * (S.seq n).wDiff u v‖)
        atTop (nhds ‖((Γ u + Γ v : ℝ) : ℂ)‖) := hprod_lim.norm
    have heq0 := tendsto_nhds_unique hlim_pos hlim0
    exact norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr hsum_ne) heq0
  exact ⟨hsum_ne, hasymp, hnost⟩

/-! ### Corollary 4.2, Proposition 4.3, Corollary 4.4 -/

/-- **Corollary 4.2** (`\label{Cor:sumT12}`, lines 471–485): Suppose two $z$-circled vertices `u`
and `v` form a $z$-stroke, belong to an isolated $z$-component `I` with no other $z$-circled
vertices in `I` (for example, when `u` and `v` are the only two $z$-circled vertices in the
diagram), and none of the other vertices $j \notin \{u, v\}$ is $z$-close to `u` or `v`. Then
$z_{uv} \approx \epsilon^{-2}$, $\Gamma_u + \Gamma_v \neq 0$, and $w_u, w_v \preceq \epsilon^2$. -/
theorem SingularSequence.cor_sumT12 {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {u v : Fin N} {I : Finset (Fin N)}
    (huv : u ≠ v) (huI : u ∈ I) (hvI : v ∈ I)
    (hiso : S.diagram.IsIsolatedZComponent I)
    (hcu : S.diagram.zCircle u = true) (hcv : S.diagram.zCircle v = true)
    (honlyI : ∀ j ∈ I, j ≠ u → j ≠ v → S.diagram.zCircle j = false)
    (hst : S.diagram.zStroke u v = true)
    (hother : ∀ j : Fin N, j ≠ u → j ≠ v → ¬ S.IsZClose u j ∧ ¬ S.IsZClose v j)
    (hΓu : Γ u ≠ 0) :
    AsympApprox (fun n ↦ (S.seq n).zDiff u v) S.invEpsSq ∧
      Γ u + Γ v ≠ 0 ∧
      AsympPrecEq (fun n ↦ (S.seq n).w u) S.epsSq ∧
      AsympPrecEq (fun n ↦ (S.seq n).w v) S.epsSq := by
  have hnot_close : ¬ S.IsZClose u v := by
    intro hcl
    have h := (S.prp_sumT12 huv hcu hcv hcl fun j hju hjv ↦ (hother j hju hjv).1).2.2
    rw [hst] at h; exact Bool.noConfusion h
  have hzmax : AsympApprox (fun n ↦ (S.seq n).zDiff u v) S.invEpsSq :=
    (S.not_isZClose_iff_asympApprox_zDiff u v).mp hnot_close
  have hsumI := S.rule_III_lim hiso
  have hsum_uv : (Γ u : ℂ) * S.zLim u + (Γ v : ℂ) * S.zLim v = 0 := by
    have hv_er : v ∈ I.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvI⟩
    rw [← Finset.add_sum_erase I _ huI, ← Finset.add_sum_erase (I.erase u) _ hv_er] at hsumI
    have hrest : ∑ j ∈ (I.erase u).erase v, (Γ j : ℂ) * S.zLim j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
      have hju : j ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
      have hjI : j ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)
      have hz0 : S.zLim j = 0 := by simpa using honlyI j hjI hju hjv
      simp [hz0]
    rw [hrest, add_zero] at hsumI
    exact hsumI
  have hsum_ne : Γ u + Γ v ≠ 0 := by
    intro hzero
    have hgv : Γ v = -Γ u := eq_neg_of_add_eq_zero_right hzero
    rw [hgv, Complex.ofReal_neg] at hsum_uv
    have hdiff0 : (Γ u : ℂ) * (S.zLim u - S.zLim v) = 0 := by linear_combination hsum_uv
    have hz_eq : S.zLim u = S.zLim v :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left (Complex.ofReal_ne_zero.mpr hΓu))
    exact hnot_close ((S.isZClose_iff_zLim_eq u v).mpr hz_eq)
  -- Bound w_u, w_v ≼ ε² using conj_lambda_mul_sum_w_subset on {u, v}ᶜ and sum_vorticity_mul_w = 0:
  let J : Finset (Fin N) := (Finset.univ.erase u).erase v
  have hJ_compl : Finset.univ \ J = {u, v} := by
    ext j
    by_cases hju : j = u <;> by_cases hjv : j = v <;> simp [J, hju, hjv]
  have hw_rest : AsympPrecEq (fun n ↦ (Γ u : ℂ) * (S.seq n).w u + (Γ v : ℂ) * (S.seq n).w v)
      S.epsSq := by
    -- Each W_{uj}, W_{vj} for j ∈ J has z_{uj}, z_{vj} ≈ ε⁻², hence W_{uj}, W_{vj} ≈ ε² ≼ ε²!
    have hW_le : ∀ k ∈ ({u, v} : Finset (Fin N)), ∀ j ∈ J,
        AsympPrecEq (fun n ↦ (S.seq n).W k j) S.epsSq := by
      intro k hk j hj
      have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
      have hju : j ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
      have hjk : k ≠ j := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact hju.symm
        · exact hjv.symm
      have hnot_cl : ¬ S.IsZClose k j := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact (hother j hju hjv).1
        · exact (hother j hju hjv).2
      obtain ⟨_, ⟨Cz, hCz0, hCz⟩⟩ := (S.not_isZClose_iff_asympApprox_zDiff k j).mp hnot_cl
      refine ⟨Cz, hCz0, ?_⟩
      filter_upwards [hCz] with n hzn
      rw [S.norm_invEpsSq n] at hzn
      rw [S.norm_epsSq n]
      have hmul := (S.sol n).mul_zDiff_of_ne hjk
      have h1 : 1 = ‖(S.seq n).W k j‖ * ‖(S.seq n).zDiff k j‖ := by
        rw [← norm_mul, hmul, norm_one]
      have hpos : 0 < (S.seq n).normZ := S.normZ_pos n
      have hle : ‖(S.seq n).W k j‖ * (S.seq n).normZ ≤ Cz := by
        calc ‖(S.seq n).W k j‖ * (S.seq n).normZ
          _ ≤ ‖(S.seq n).W k j‖ * (Cz * ‖(S.seq n).zDiff k j‖) :=
            mul_le_mul_of_nonneg_left hzn (norm_nonneg _)
          _ = Cz * (‖(S.seq n).W k j‖ * ‖(S.seq n).zDiff k j‖) := by ring
          _ = Cz := by rw [← h1, mul_one]
      exact (le_mul_inv_iff₀ hpos).mpr hle
    -- Finite sum of O(ε²) terms is O(ε²):
    have hsum_le : ∀ (s : Finset (Fin N × Fin N)) (f : Fin N × Fin N → ℕ → ℂ),
        (∀ p ∈ s, AsympPrecEq (f p) S.epsSq) →
        AsympPrecEq (fun n ↦ ∑ p ∈ s, f p n) S.epsSq := by
      intro s f hf
      induction s using Finset.cons_induction with
      | empty => exact ⟨0, le_rfl, Eventually.of_forall fun n ↦ by simp⟩
      | cons p s hp ih =>
        obtain ⟨C₁, hC₁, h1⟩ := hf p (Finset.mem_cons_self p s)
        obtain ⟨C₂, hC₂, h2⟩ := ih (Finset.forall_of_forall_cons hf)
        refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
        filter_upwards [h1, h2] with n hn1 hn2
        rw [Finset.sum_cons]
        calc ‖f p n + ∑ x ∈ s, f x n‖
          _ ≤ ‖f p n‖ + ‖∑ x ∈ s, f x n‖ := norm_add_le _ _
          _ ≤ C₁ * ‖S.epsSq n‖ + C₂ * ‖S.epsSq n‖ := add_le_add hn1 hn2
          _ = (C₁ + C₂) * ‖S.epsSq n‖ := by ring
    let pairs := J ×ˢ ({u, v} : Finset (Fin N))
    obtain ⟨Csum, hCsum0, hCsum⟩ := hsum_le pairs
      (fun p n ↦ (Γ p.1 : ℂ) * (Γ p.2 : ℂ) * (S.seq n).W p.2 p.1)
      (fun p hp ↦ by
        obtain ⟨hjJ, hk⟩ := Finset.mem_product.mp hp
        obtain ⟨C, hC0, hC⟩ := hW_le p.2 hk p.1 hjJ
        refine ⟨‖(Γ p.1 : ℂ) * (Γ p.2 : ℂ)‖ * C, by positivity, ?_⟩
        filter_upwards [hC] with n hn
        rw [norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left hn (norm_nonneg _))
    refine ⟨Csum, hCsum0, ?_⟩
    filter_upwards [hCsum] with n hn
    have htot := (S.sol n).sum_vorticity_mul_w_eq_zero
    have hsplit : (∑ i : Fin N, (Γ i : ℂ) * (S.seq n).w i) =
        ((Γ u : ℂ) * (S.seq n).w u + (Γ v : ℂ) * (S.seq n).w v) +
          ∑ j ∈ J, (Γ j : ℂ) * (S.seq n).w j := by
      have hv_er : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ hv_er, ← add_assoc]
    rw [hsplit] at htot
    have hneg : (Γ u : ℂ) * (S.seq n).w u + (Γ v : ℂ) * (S.seq n).w v =
        -(∑ j ∈ J, (Γ j : ℂ) * (S.seq n).w j) := eq_neg_of_add_eq_zero_left htot
    have hJsum := (S.sol n).conj_lambda_mul_sum_w_subset J
    rw [hJ_compl, ← Finset.sum_product'] at hJsum
    have hnorm_eq : ‖(Γ u : ℂ) * (S.seq n).w u + (Γ v : ℂ) * (S.seq n).w v‖ =
        ‖∑ p ∈ pairs, (Γ p.1 : ℂ) * (Γ p.2 : ℂ) * (S.seq n).W p.2 p.1‖ := by
      rw [hneg, norm_neg, ← one_mul ‖∑ j ∈ J, _‖, ← (S.sol n).norm_lambda,
        ← Complex.norm_conj, ← norm_mul, hJsum]
    rwa [hnorm_eq]
  obtain ⟨⟨Cw_diff, hCw_diff0, hCw_diff⟩, _⟩ := (S.estimate_zStroke huv).1.mp hst
  obtain ⟨Ccomb, hCcomb0, hCcomb⟩ := hw_rest
  have hwu : AsympPrecEq (fun n ↦ (S.seq n).w u) S.epsSq := by
    let K : ℝ := |Γ u + Γ v|⁻¹ * (Ccomb + |Γ v| * Cw_diff)
    refine ⟨K, by positivity, ?_⟩
    filter_upwards [hCcomb, hCw_diff] with n hc hd
    have hid : ((Γ u + Γ v : ℝ) : ℂ) * (S.seq n).w u =
        ((Γ u : ℂ) * (S.seq n).w u + (Γ v : ℂ) * (S.seq n).w v) -
          (Γ v : ℂ) * (S.seq n).wDiff u v := by
      simp [ExtendedConfig.wDiff_apply]; ring
    have hpos : 0 < |Γ u + Γ v| := abs_pos.mpr hsum_ne
    have h1 : |Γ u + Γ v| * ‖(S.seq n).w u‖ ≤ (Ccomb + |Γ v| * Cw_diff) * ‖S.epsSq n‖ := by
      calc |Γ u + Γ v| * ‖(S.seq n).w u‖
        _ = ‖((Γ u + Γ v : ℝ) : ℂ) * (S.seq n).w u‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖(Γ u : ℂ) * (S.seq n).w u + (Γ v : ℂ) * (S.seq n).w v‖ +
            ‖(Γ v : ℂ) * (S.seq n).wDiff u v‖ := hid ▸ norm_sub_le _ _
        _ = ‖(Γ u : ℂ) * (S.seq n).w u + (Γ v : ℂ) * (S.seq n).w v‖ +
            |Γ v| * ‖(S.seq n).wDiff u v‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ Ccomb * ‖S.epsSq n‖ + |Γ v| * (Cw_diff * ‖S.epsSq n‖) :=
          add_le_add hc (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
        _ = (Ccomb + |Γ v| * Cw_diff) * ‖S.epsSq n‖ := by ring
    dsimp [K]
    rw [mul_assoc]
    exact (le_inv_mul_iff₀ hpos).mpr h1
  have hwv : AsympPrecEq (fun n ↦ (S.seq n).w v) S.epsSq := by
    obtain ⟨Cu, hCu0, hCu⟩ := hwu
    refine ⟨Cu + Cw_diff, add_nonneg hCu0 hCw_diff0, ?_⟩
    filter_upwards [hCu, hCw_diff] with n hu hd
    have hveq : (S.seq n).w v = (S.seq n).w u + (S.seq n).wDiff u v := by
      simp [ExtendedConfig.wDiff_apply]
    calc ‖(S.seq n).w v‖
      _ ≤ ‖(S.seq n).w u‖ + ‖(S.seq n).wDiff u v‖ := hveq ▸ norm_add_le _ _
      _ ≤ Cu * ‖S.epsSq n‖ + Cw_diff * ‖S.epsSq n‖ := add_le_add hu hd
      _ = (Cu + Cw_diff) * ‖S.epsSq n‖ := by ring
  exact ⟨hzmax, hsum_ne, hwu, hwv⟩

/-- Specialization of **Corollary 4.2** when `u` and `v` are the ONLY two $z$-circled vertices in
the entire diagram (used in Propositions 4.5 and 4.6 and Section 5). -/
theorem SingularSequence.cor_sumT12_only_two {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {u v : Fin N} (huv : u ≠ v)
    (hcu : S.diagram.zCircle u = true) (hcv : S.diagram.zCircle v = true)
    (honly : ∀ j : Fin N, j ≠ u → j ≠ v → S.diagram.zCircle j = false)
    (hst : S.diagram.zStroke u v = true) (hΓu : Γ u ≠ 0) :
    AsympApprox (fun n ↦ (S.seq n).zDiff u v) S.invEpsSq ∧
      Γ u + Γ v ≠ 0 ∧
      AsympPrecEq (fun n ↦ (S.seq n).w u) S.epsSq ∧
      AsympPrecEq (fun n ↦ (S.seq n).w v) S.epsSq := by
  refine S.cor_sumT12 huv (Finset.mem_univ u) (Finset.mem_univ v)
    (fun _ _ _ hk ↦ absurd (Finset.mem_univ _) hk) hcu hcv
    (fun j _ ↦ honly j) hst (fun j hju hjv ↦ ⟨?_, ?_⟩) hΓu
  · intro hcl
    have heq := S.rule_II hcl
    rw [hcu, honly j hju hjv] at heq
    exact Bool.noConfusion heq
  · intro hcl
    have heq := S.rule_II hcl
    rw [hcv, honly j hju hjv] at heq
    exact Bool.noConfusion heq

/-- **Proposition 4.3** (`\label{Prp:LI}`, Yu [6], lines 497–503): Suppose a fully $z$-stroked
sub-diagram with vertex set $K$ ($|K| \ge 3$, or more generally $K \neq \emptyset$) exists in
isolation in the $z$-diagram, and none of its vertices is $z$-circled. Then $L_K = 0$. -/
theorem SingularSequence.prp_LI {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {K : Finset (Fin N)} (hKne : K.Nonempty)
    (hiso : S.diagram.IsIsolatedZComponent K)
    (hfull : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → S.diagram.zStroke i j = true)
    (huncirc : ∀ i ∈ K, S.diagram.zCircle i = false) :
    subsetAngularMomentum Γ K = 0 := by
  obtain ⟨i₀, hi₀⟩ := hKne
  -- Every wDiff i₀ k for k ∈ K satisfies wDiff i₀ k ≼ ε²:
  have hw_bdd : ∀ k ∈ K, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ‖(S.seq n).wDiff i₀ k‖ ≤ C * ((S.seq n).normZ)⁻¹ := by
    intro k hk
    by_cases hik : i₀ = k
    · subst hik
      exact ⟨0, le_rfl, Eventually.of_forall fun n ↦ by simp⟩
    · obtain ⟨⟨C, hC0, hC⟩, _⟩ :=
        (S.estimate_zStroke hik).1.mp (hfull i₀ hi₀ k hk hik)
      refine ⟨C, hC0, ?_⟩
      filter_upwards [hC] with n hn
      rwa [S.norm_epsSq n] at hn
  -- LHS Λ ∑_{k ∈ K} Γ_k z_k w_{i₀ k} → 0:
  have hlhs : Tendsto (fun n ↦ Λ * ∑ k ∈ K, (Γ k : ℂ) * (S.seq n).z k * (S.seq n).wDiff i₀ k)
      atTop (nhds 0) := by
    have hterm : ∀ k ∈ K,
        Tendsto (fun n ↦ (Γ k : ℂ) * (S.seq n).z k * (S.seq n).wDiff i₀ k) atTop (nhds 0) := by
      intro k hk
      obtain ⟨C, _, hC⟩ := hw_bdd k hk
      have hz0 : S.zLim k = 0 := by simpa using huncirc k hk
      have hzk_lim : Tendsto (fun n ↦ ‖(Γ k : ℂ)‖ * C * ‖(S.seq n).z k / S.invEpsSq n‖)
          atTop (nhds 0) := by
        simpa [hz0] using (S.tendsto_scaled_z k).norm.const_mul (‖(Γ k : ℂ)‖ * C)
      refine squeeze_zero_norm' ?_ hzk_lim
      filter_upwards [hC] with n hn
      rw [norm_mul, norm_mul, norm_div, S.norm_invEpsSq n]
      calc ‖(Γ k : ℂ)‖ * ‖(S.seq n).z k‖ * ‖(S.seq n).wDiff i₀ k‖
        _ ≤ ‖(Γ k : ℂ)‖ * ‖(S.seq n).z k‖ * (C * ((S.seq n).normZ)⁻¹) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
        _ = ‖(Γ k : ℂ)‖ * C * (‖(S.seq n).z k‖ / (S.seq n).normZ) := by ring
    have h0 : (0 : ℂ) = Λ * ∑ k ∈ K, (0 : ℂ) := by simp
    rw [h0]
    exact (tendsto_finset_sum_complex K hterm).const_mul Λ
  -- External sum ∑_{k ∈ K} ∑_{m ∉ K} Γ_k Γ_m Z_{mk} w_{i₀ k} → 0:
  have hext : Tendsto (fun n ↦ ∑ k ∈ K, ∑ m ∈ Finset.univ \ K,
        (Γ k : ℂ) * (Γ m : ℂ) * (S.seq n).Z m k * (S.seq n).wDiff i₀ k)
      atTop (nhds 0) := by
    have h0 : (0 : ℂ) = ∑ k ∈ K, ∑ m ∈ Finset.univ \ K, (0 : ℂ) := by simp
    rw [h0]
    refine tendsto_finset_sum_complex K fun k hk ↦ tendsto_finset_sum_complex _ fun m hm ↦ ?_
    obtain ⟨C, _, hC⟩ := hw_bdd k hk
    have hm_not : m ∉ K := (Finset.mem_sdiff.mp hm).2
    have hst_false : S.diagram.zStroke m k = false :=
      S.diagram.zStroke_symm k m ▸ hiso k hk m hm_not
    have hZ0 : S.ZLim m k = 0 := by simpa using hst_false
    have hZ_lim : Tendsto
        (fun n ↦ ‖(Γ k : ℂ) * (Γ m : ℂ)‖ * C * ‖(S.seq n).Z m k / S.invEpsSq n‖)
        atTop (nhds 0) := by
      simpa [hZ0] using (S.tendsto_scaled_Z m k).norm.const_mul (‖(Γ k : ℂ) * (Γ m : ℂ)‖ * C)
    refine squeeze_zero_norm' ?_ hZ_lim
    filter_upwards [hC] with n hn
    rw [norm_mul, norm_mul, norm_div, S.norm_invEpsSq n]
    calc ‖(Γ k : ℂ) * (Γ m : ℂ)‖ * ‖(S.seq n).Z m k‖ * ‖(S.seq n).wDiff i₀ k‖
      _ ≤ ‖(Γ k : ℂ) * (Γ m : ℂ)‖ * ‖(S.seq n).Z m k‖ * (C * ((S.seq n).normZ)⁻¹) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _ = ‖(Γ k : ℂ) * (Γ m : ℂ)‖ * C * (‖(S.seq n).Z m k‖ / (S.seq n).normZ) := by ring
  have hrhs := hext.const_add (subsetAngularMomentum Γ K : ℂ)
  rw [add_zero] at hrhs
  have hrhs' : Tendsto (fun n ↦ Λ * ∑ k ∈ K, (Γ k : ℂ) * (S.seq n).z k * (S.seq n).wDiff i₀ k)
      atTop (nhds (subsetAngularMomentum Γ K : ℂ)) :=
    hrhs.congr fun n ↦ ((S.sol n).lambda_mul_sum_z_wDiff_subset K i₀).symm
  exact Complex.ofReal_eq_zero.mp (tendsto_nhds_unique hrhs' hlhs)

/-- **Corollary 4.4** (`\label{Cor:L&Gamma}`, lines 508–537): Suppose a fully $z$-stroked
sub-diagram with vertex set $K$ ($|K| \ge 3$) exists in isolation in the $z$-diagram, none of its
vertices is $z$-circled, and all vorticities are nonzero ($\forall i, \Gamma_i \neq 0$). Then:
1. For any isolated component $I$ of the $w$-diagram with $K \subseteq I$, the $w$-circled vertices
   in $I$ cannot be $K$;
2. For any subset $K_1 \subseteq K$ with $|K_1| = |K| - 1$ and any isolated component $I$ of the
   $w$-diagram with $K_1 \subseteq I$, the $w$-circled vertices in $I$ cannot be $K_1$;
3. For any vertex $u \notin K$ such that $\{u\} \cup K$ is an isolated component of the $w$-diagram
   and is fully $w$-stroked, at least one vertex in $\{u\} \cup K$ is $w$-circled;
4. For any family $U = \bigcup_j I_j$ of isolated components of the $w$-diagram (hence itself an
   isolated subset of the $w$-diagram) with $K \subseteq U$, the $w$-circled vertices in $U$ cannot
   be $K$. -/
theorem SingularSequence.cor_L_and_Gamma {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0) {K : Finset (Fin N)}
    (hKcard : 3 ≤ K.card)
    (hiso : S.diagram.IsIsolatedZComponent K)
    (hfull : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → S.diagram.zStroke i j = true)
    (huncirc : ∀ i ∈ K, S.diagram.zCircle i = false) :
    (∀ I : Finset (Fin N), S.diagram.IsIsolatedWComponent I → K ⊆ I →
      I.filter (fun k ↦ S.diagram.wCircle k = true) ≠ K) ∧
    (∀ K₁ : Finset (Fin N), K₁ ⊆ K → K₁.card = K.card - 1 →
      ∀ I : Finset (Fin N), S.diagram.IsIsolatedWComponent I → K₁ ⊆ I →
        I.filter (fun k ↦ S.diagram.wCircle k = true) ≠ K₁) ∧
    (∀ u : Fin N, u ∉ K → S.diagram.IsIsolatedWComponent (insert u K) →
      (∀ i ∈ insert u K, ∀ j ∈ insert u K, i ≠ j → S.diagram.wStroke i j = true) →
      ∃ k ∈ insert u K, S.diagram.wCircle k = true) ∧
    (∀ (s : Finset (Finset (Fin N))),
      (∀ I ∈ s, S.diagram.IsIsolatedWComponent I) →
      K ⊆ s.biUnion id →
      (s.biUnion id).filter (fun k ↦ S.diagram.wCircle k = true) ≠ K) := by
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  have hLK : subsetAngularMomentum Γ K = 0 := S.prp_LI hKne hiso hfull huncirc
  have hw_close : ∀ i ∈ K, ∀ j ∈ K, S.swapZW.IsZClose i j := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij; rw [S.swapZW.isZClose_iff_zLim_eq]
    · exact S.swapZW.isZClose_of_wStroke (hfull i hi j hj hij)
  have hpart1 : ∀ I : Finset (Fin N), S.diagram.IsIsolatedWComponent I → K ⊆ I →
      I.filter (fun k ↦ S.diagram.wCircle k = true) ≠ K := by
    intro I hisoW _ heq
    have hrule4 := (S.swapZW.rule_IV hΓ hisoW).2
    change (I.filter fun k ↦ S.diagram.wCircle k = true).Nonempty →
      (∀ k ∈ I.filter (fun k ↦ S.diagram.wCircle k = true),
        ∀ l ∈ I.filter (fun k ↦ S.diagram.wCircle k = true), S.swapZW.IsZClose k l) →
      subsetVorticity Γ (I.filter fun k ↦ S.diagram.wCircle k = true) = 0 at hrule4
    rw [heq] at hrule4
    have hv0 : subsetVorticity Γ K = 0 := hrule4 hKne hw_close
    exact not_subsetVorticity_eq_zero_and_subsetAngularMomentum_eq_zero
      hKne (fun j _ ↦ hΓ j) ⟨hv0, hLK⟩
  refine ⟨hpart1, ?_, ?_, ?_⟩
  · intro K₁ hK₁sub hK₁card I hisoW _ heq
    have hK₁ne : K₁.Nonempty := Finset.card_pos.mp (by omega)
    have hrule4 := (S.swapZW.rule_IV hΓ hisoW).2
    change (I.filter fun k ↦ S.diagram.wCircle k = true).Nonempty →
      (∀ k ∈ I.filter (fun k ↦ S.diagram.wCircle k = true),
        ∀ l ∈ I.filter (fun k ↦ S.diagram.wCircle k = true), S.swapZW.IsZClose k l) →
      subsetVorticity Γ (I.filter fun k ↦ S.diagram.wCircle k = true) = 0 at hrule4
    rw [heq] at hrule4
    have hv1 : subsetVorticity Γ K₁ = 0 :=
      hrule4 hK₁ne fun i hi j hj ↦ hw_close i (hK₁sub hi) j (hK₁sub hj)
    have hdiff_card : (K \ K₁).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hK₁sub]; omega
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hu_mem : u ∈ K \ K₁ := hu_eq ▸ Finset.mem_singleton_self u
    have hu_not : u ∉ K₁ := (Finset.mem_sdiff.mp hu_mem).2
    have hK_eq : K = insert u K₁ := by
      ext x
      have hx : x ∈ K \ K₁ ↔ x = u := by rw [hu_eq, Finset.mem_singleton]
      simp only [Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
      refine ⟨fun hxK ↦ if hx1 : x ∈ K₁ then Or.inr hx1 else Or.inl (hx.mp ⟨hxK, hx1⟩), ?_⟩
      rintro (rfl | hx1)
      · exact (Finset.mem_sdiff.mp hu_mem).1
      · exact hK₁sub hx1
    have hins := subsetAngularMomentum_insert Γ hu_not
    rw [← hK_eq, hLK, hv1, mul_zero, add_zero] at hins
    exact not_subsetVorticity_eq_zero_and_subsetAngularMomentum_eq_zero
      hK₁ne (fun j _ ↦ hΓ j) ⟨hv1, hins.symm⟩
  · intro u hu hisoW hfullW
    by_contra hnone
    have huncircW : ∀ k ∈ insert u K, S.swapZW.diagram.zCircle k = false := by
      intro k hk
      change S.diagram.wCircle k = false
      exact Bool.eq_false_iff.mpr fun hc ↦ hnone ⟨k, hk, hc⟩
    have hLuK : subsetAngularMomentum Γ (insert u K) = 0 :=
      S.swapZW.prp_LI (Finset.insert_nonempty u K) hisoW hfullW huncircW
    rw [subsetAngularMomentum_insert Γ hu, hLK, zero_add] at hLuK
    have hvK : subsetVorticity Γ K = 0 := (mul_eq_zero.mp hLuK).resolve_left (hΓ u)
    exact not_subsetVorticity_eq_zero_and_subsetAngularMomentum_eq_zero
      hKne (fun j _ ↦ hΓ j) ⟨hvK, hLK⟩
  · intro s hs hKsub
    refine hpart1 (s.biUnion id) (fun j hj k hk ↦ ?_) hKsub
    simp only [Finset.mem_biUnion, id_eq, not_exists, not_and] at hj hk
    obtain ⟨I, hIs, hjI⟩ := hj
    exact hs I hIs j hjI k (hk I hIs)

/-! ### Propositions 4.5 and 4.6 -/

/-- Helper: if $|\Lambda| = 1$ and $\overline{\Lambda} / \Lambda \in \mathbb{R}$, then
$(\Lambda = \pm 1 \wedge \overline{\Lambda} / \Lambda = 1) \vee
(\Lambda = \pm i \wedge \overline{\Lambda} / \Lambda = -1)$. -/
private theorem unit_lambda_quadrant_of_conj_div_real {Λ : ℂ} (hnorm : ‖Λ‖ = 1)
    {r : ℝ} (hr : conj Λ / Λ = (r : ℂ)) :
    ((Λ = 1 ∨ Λ = -1) ∧ r = 1) ∨ ((Λ = Complex.I ∨ Λ = -Complex.I) ∧ r = -1) := by
  have hne : Λ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hnorm_r : |r| = 1 := by
    have h := congrArg (‖·‖) hr
    rw [norm_div, Complex.norm_conj, hnorm, div_one, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.symm
  have hmul : Λ * conj Λ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm_r with rfl | rfl
  · left
    refine ⟨?_, rfl⟩
    have hconj : conj Λ = Λ := by
      have h := div_eq_iff hne |>.mp hr
      simpa using h
    have hsq : Λ ^ 2 = 1 := by
      calc Λ ^ 2 = Λ * Λ := sq Λ
        _ = Λ * conj Λ := by rw [hconj]
        _ = 1 := hmul
    exact sq_eq_one_iff.mp hsq
  · right
    refine ⟨?_, rfl⟩
    have hconj : conj Λ = -Λ := by
      have h := div_eq_iff hne |>.mp hr
      simpa using h
    have hsq : Λ ^ 2 = -1 := by
      have h : Λ * (-Λ) = 1 := hconj ▸ hmul
      linear_combination -h
    have hI : Λ ^ 2 - Complex.I ^ 2 = 0 := by rw [hsq, Complex.I_sq]; ring
    have hfac : (Λ - Complex.I) * (Λ + Complex.I) = 0 := by linear_combination hI
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

/-- **Proposition 4.5** (`\label{Prp:isolate-z_12}`, lines 544–586): Suppose a diagram of a
singular sequence `S` (with nonzero real vorticities) has an isolated $z$-stroke `{u, v}` whose two
ends `u, v` are $z$-circled, and there is no other $z$-circle in the diagram. Let
$R = \mathrm{univ} \setminus \{u, v\}$. Then:
1. $\Gamma_u + \Gamma_v \neq 0$ and $(u, v)$ is a maximal $z$-stroke;
2. $\Lambda \in \{1, -1, i, -i\}$;
3. If $\Lambda = \pm 1$, then $\sum_{j \in R} \Gamma_j = 0$;
4. If $\Lambda = \pm i$, then $L = 0$ and $\Gamma_u \Gamma_v = L_R$. -/
theorem SingularSequence.prp_isolate_z12 {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0) {u v : Fin N} (huv : u ≠ v)
    (hst : S.diagram.zStroke u v = true)
    (hiso : S.diagram.IsIsolatedZComponent ({u, v} : Finset (Fin N)))
    (hcu : S.diagram.zCircle u = true) (hcv : S.diagram.zCircle v = true)
    (honly : ∀ j : Fin N, j ≠ u → j ≠ v → S.diagram.zCircle j = false) :
    let R : Finset (Fin N) := (Finset.univ.erase v).erase u
    Γ u + Γ v ≠ 0 ∧ S.IsMaximalZStroke u v ∧
      (Λ = 1 ∨ Λ = -1 ∨ Λ = Complex.I ∨ Λ = -Complex.I) ∧
      ((Λ = 1 ∨ Λ = -1) → subsetVorticity Γ R = 0) ∧
      ((Λ = Complex.I ∨ Λ = -Complex.I) →
        totalAngularMomentum Γ = 0 ∧ Γ u * Γ v = subsetAngularMomentum Γ R) := by
  intro R
  obtain ⟨hzmax, hsum_ne, _, _⟩ := S.cor_sumT12_only_two huv hcu hcv honly hst (hΓ u)
  -- Rule III on {u, v}: Γ_u z_u^* + Γ_v z_v^* = 0
  have hsum_uv : (Γ u : ℂ) * S.zLim u + (Γ v : ℂ) * S.zLim v = 0 := by
    have h := S.rule_III_lim hiso
    rw [Finset.sum_pair huv] at h
    exact h
  have hzv_ne : S.zLim v ≠ 0 := by simpa using hcv
  let a : ℂ := S.zLim v / (Γ u : ℂ)
  have ha_ne : a ≠ 0 := div_ne_zero hzv_ne (Complex.ofReal_ne_zero.mpr (hΓ u))
  have hzv_eq : S.zLim v = (Γ u : ℂ) * a := by
    dsimp [a]; field_simp [Complex.ofReal_ne_zero.mpr (hΓ u)]
  have hzu_eq : S.zLim u = -(Γ v : ℂ) * a := by
    have h := hsum_uv
    rw [hzv_eq] at h
    have hgu : (Γ u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΓ u)
    apply mul_left_cancel₀ hgu
    linear_combination h
  have hzu_ne : S.zLim u ≠ 0 := by simpa using hcu
  -- From eq_zLim v and isolation of {u, v}, Λ z_v^* = Γ_u Z_{uv}^*, so Z_{uv}^* = Λ a:
  have hZuv_eq : S.ZLim u v = Λ * a := by
    have heq := S.eq_zLim v
    have hu_er : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
    rw [← Finset.add_sum_erase _ _ hu_er] at heq
    have hrest0 : ∑ j ∈ R, (Γ j : ℂ) * S.ZLim j v = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hju : j ≠ u := (Finset.mem_erase.mp hj).1
      have hjv : j ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
      have hj_not : j ∉ ({u, v} : Finset (Fin N)) := by simp [hju, hjv]
      have hfalse : S.diagram.zStroke j v = false :=
        S.diagram.zStroke_symm v j ▸ hiso v (by simp) j hj_not
      have hZ0 : S.ZLim j v = 0 := by simpa using hfalse
      simp [hZ0]
    rw [hrest0, add_zero, hzv_eq] at heq
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hΓ u))
    linear_combination -heq
  -- Limit of w_{uv} / ε² is 1 / Z_{uv}^* = 1 / (Λ a):
  have hw_lim : Tendsto (fun n ↦ (S.seq n).wDiff u v / S.epsSq n) atTop (nhds ((Λ * a)⁻¹)) := by
    have hZ_lim := S.tendsto_scaled_Z u v
    rw [hZuv_eq] at hZ_lim
    have hinv := hZ_lim.inv₀ (mul_ne_zero (S.sol 0).lambda_ne_zero ha_ne)
    refine hinv.congr fun n ↦ ?_
    have hmul := (S.sol n).mul_wDiff_of_ne huv
    have hw := eq_inv_of_mul_eq_one_right hmul
    simp only [SingularSequence.invEpsSq_apply, SingularSequence.epsSq_apply,
          Complex.ofReal_inv, hw]
    field_simp [S.invEpsSq_ne_zero n, left_ne_zero_of_mul_eq_one hmul]
  -- Also compute limit of conj Λ * (w_{uv} / ε²) from conj_lambda_mul_wDiff:
  set cR : ℝ := 1 + subsetVorticity Γ R * ((Γ u)⁻¹ + (Γ v)⁻¹) with hcR_def
  have hrhs_lim : Tendsto (fun n ↦ conj Λ * ((S.seq n).wDiff u v / S.epsSq n))
      atTop (nhds ((cR : ℂ) / a)) := by
    have hWuv_lim : Tendsto (fun n ↦ ((Γ u + Γ v : ℝ) : ℂ) * ((S.seq n).W u v / S.epsSq n))
        atTop (nhds (1 / a)) := by
      have hzdiff_lim : Tendsto (fun n ↦ (S.seq n).zDiff u v / S.invEpsSq n)
          atTop (nhds (((Γ u + Γ v : ℝ) : ℂ) * a)) := by
        have h := (S.tendsto_scaled_z v).sub (S.tendsto_scaled_z u)
        have hval : S.zLim v - S.zLim u = ((Γ u + Γ v : ℝ) : ℂ) * a := by
          rw [hzv_eq, hzu_eq]; push_cast; ring
        rw [hval] at h
        exact h.congr fun n ↦ by simp [ExtendedConfig.zDiff_apply, sub_div]
      have hc_ne : ((Γ u + Γ v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum_ne
      have hinv := (hzdiff_lim.inv₀ (mul_ne_zero hc_ne ha_ne)).const_mul ((Γ u + Γ v : ℝ) : ℂ)
      have hval : ((Γ u + Γ v : ℝ) : ℂ) * (((Γ u + Γ v : ℝ) : ℂ) * a)⁻¹ = 1 / a := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul, one_div]
      rw [hval] at hinv
      refine hinv.congr fun n ↦ ?_
      have hmul := (S.sol n).mul_zDiff_of_ne huv
      have hW := eq_inv_of_mul_eq_one_left hmul
      simp only [SingularSequence.invEpsSq_apply, SingularSequence.epsSq_apply,
          Complex.ofReal_inv, hW]
      field_simp [S.invEpsSq_ne_zero n, right_ne_zero_of_mul_eq_one hmul]
    have hWj_lim : ∀ j ∈ R, Tendsto
        (fun n ↦ ((S.seq n).W j v - (S.seq n).W j u) / S.epsSq n)
        atTop (nhds ((((Γ u)⁻¹ + (Γ v)⁻¹ : ℝ) : ℂ) / a)) := by
      intro j hj
      have hju : j ≠ u := (Finset.mem_erase.mp hj).1
      have hjv : j ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
      have hzj0 : S.zLim j = 0 := by simpa using honly j hju hjv
      have h1 : Tendsto (fun n ↦ (S.seq n).W j v / S.epsSq n) atTop (nhds ((S.zLim v)⁻¹)) := by
        have hz : Tendsto (fun n ↦ (S.seq n).zDiff j v / S.invEpsSq n) atTop (nhds (S.zLim v)) := by
          simpa [ExtendedConfig.zDiff_apply, sub_div, hzj0] using
            (S.tendsto_scaled_z v).sub (S.tendsto_scaled_z j)
        refine (hz.inv₀ hzv_ne).congr fun n ↦ ?_
        have hmul := (S.sol n).mul_zDiff_of_ne hjv
        have hW := eq_inv_of_mul_eq_one_left hmul
        simp only [SingularSequence.invEpsSq_apply, SingularSequence.epsSq_apply,
          Complex.ofReal_inv, hW]
        field_simp [S.invEpsSq_ne_zero n, right_ne_zero_of_mul_eq_one hmul]
      have h2 : Tendsto (fun n ↦ (S.seq n).W j u / S.epsSq n) atTop (nhds ((S.zLim u)⁻¹)) := by
        have hz : Tendsto (fun n ↦ (S.seq n).zDiff j u / S.invEpsSq n) atTop (nhds (S.zLim u)) := by
          simpa [ExtendedConfig.zDiff_apply, sub_div, hzj0] using
            (S.tendsto_scaled_z u).sub (S.tendsto_scaled_z j)
        refine (hz.inv₀ hzu_ne).congr fun n ↦ ?_
        have hmul := (S.sol n).mul_zDiff_of_ne hju
        have hW := eq_inv_of_mul_eq_one_left hmul
        simp only [SingularSequence.invEpsSq_apply, SingularSequence.epsSq_apply,
          Complex.ofReal_inv, hW]
        field_simp [S.invEpsSq_ne_zero n, right_ne_zero_of_mul_eq_one hmul]
      have hsub := h1.sub h2
      have hgu : (Γ u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΓ u)
      have hgv : (Γ v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΓ v)
      have hval : (S.zLim v)⁻¹ - (S.zLim u)⁻¹ = ((((Γ u)⁻¹ + (Γ v)⁻¹ : ℝ) : ℂ) / a) := by
        rw [hzv_eq, hzu_eq]; push_cast
        field_simp [hgu, hgv, ha_ne]
        ring
      rw [hval] at hsub
      exact hsub.congr fun n ↦ (sub_div _ _ _).symm
    have hsum_lim := hWuv_lim.add (tendsto_finset_sum_complex R fun j hj ↦
      (hWj_lim j hj).const_mul (Γ j : ℂ))
    have hcR_eq : 1 / a + ∑ j ∈ R, (Γ j : ℂ) * ((((Γ u)⁻¹ + (Γ v)⁻¹ : ℝ) : ℂ) / a) =
        (cR : ℂ) / a := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← subsetVorticity_apply, hcR_def]
      push_cast; field_simp [ha_ne]
    rw [hcR_eq] at hsum_lim
    refine hsum_lim.congr fun n ↦ ?_
    calc ((Γ u + Γ v : ℝ) : ℂ) * ((S.seq n).W u v / S.epsSq n) +
          ∑ j ∈ R, (Γ j : ℂ) * (((S.seq n).W j v - (S.seq n).W j u) / S.epsSq n)
      _ = (((Γ u + Γ v : ℝ) : ℂ) * (S.seq n).W u v +
            ∑ j ∈ R, (Γ j : ℂ) * ((S.seq n).W j v - (S.seq n).W j u)) / S.epsSq n := by
        rw [add_div, mul_div_assoc, Finset.sum_div]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ (mul_div_assoc _ _ _).symm
      _ = (conj Λ * (S.seq n).wDiff u v) / S.epsSq n := by
        rw [(S.sol n).conj_lambda_mul_wDiff huv]
      _ = conj Λ * ((S.seq n).wDiff u v / S.epsSq n) := mul_div_assoc _ _ _
  -- Equating limits gives conj Λ / Λ = cR:
  have heq_lim : conj Λ * (Λ * a)⁻¹ = (cR : ℂ) / a :=
    tendsto_nhds_unique (hw_lim.const_mul (conj Λ)) hrhs_lim
  have hconj_div : conj Λ / Λ = (cR : ℂ) := by
    have h : conj Λ / Λ / a = (cR : ℂ) / a := by
      calc conj Λ / Λ / a = conj Λ * (Λ * a)⁻¹ := by
            field_simp [(S.sol 0).lambda_ne_zero, ha_ne]
        _ = (cR : ℂ) / a := heq_lim
    exact div_left_inj₀ ha_ne |>.mp h
  have hquad := unit_lambda_quadrant_of_conj_div_real (S.sol 0).norm_lambda hconj_div
  have h4cases : Λ = 1 ∨ Λ = -1 ∨ Λ = Complex.I ∨ Λ = -Complex.I := by
    rcases hquad with ⟨h1 | h2, _⟩ | ⟨h3 | h4, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
  refine ⟨hsum_ne, ⟨hst, hzmax⟩, h4cases, ?_, ?_⟩
  · intro hpm1
    have hcR1 : cR = 1 := by
      rcases hquad with ⟨_, hcR⟩ | ⟨hI, _⟩
      · exact hcR
      · exfalso
        rcases hpm1 with rfl | rfl <;> rcases hI with h | h
        · exact absurd (congrArg Complex.im h) (by simp)
        · exact absurd (congrArg Complex.im h) (by simp)
        · exact absurd (congrArg Complex.im h) (by simp)
        · exact absurd (congrArg Complex.im h) (by simp)
    rw [hcR_def] at hcR1
    have hprod0 : subsetVorticity Γ R * ((Γ u)⁻¹ + (Γ v)⁻¹) = 0 := by linarith
    have hinv_ne : (Γ u)⁻¹ + (Γ v)⁻¹ ≠ 0 := by
      rw [inv_add_inv (hΓ u) (hΓ v)]
      exact div_ne_zero hsum_ne (mul_ne_zero (hΓ u) (hΓ v))
    exact (mul_eq_zero.mp hprod0).resolve_right hinv_ne
  · intro hpmI
    have hne_conj : Λ ≠ conj Λ := by
      rcases hpmI with rfl | rfl <;> intro h <;> {
        have him := congrArg Complex.im h
        simp only [Complex.I_im, Complex.conj_I, Complex.neg_im] at him
        norm_num at him
      }
    have hL0 : totalAngularMomentum Γ = 0 :=
      (S.sol 0).totalAngularMomentum_eq_zero_of_ne_conj hne_conj
    have hcR_neg1 : cR = -1 := by
      rcases hquad with ⟨hR, _⟩ | ⟨_, hcR⟩
      · exfalso
        rcases hpmI with rfl | rfl <;> rcases hR with h | h <;>
          exact absurd (congrArg Complex.im h) (by simp)
      · exact hcR
    rw [hcR_def] at hcR_neg1
    have hrel : subsetVorticity Γ R * (Γ u + Γ v) = -2 * (Γ u * Γ v) := by
      have h : subsetVorticity Γ R * ((Γ u)⁻¹ + (Γ v)⁻¹) = -2 := by linarith
      rw [inv_add_inv (hΓ u) (hΓ v), ← mul_div_assoc] at h
      have hne_uv : Γ u * Γ v ≠ 0 := mul_ne_zero (hΓ u) (hΓ v)
      have h' := (div_eq_iff hne_uv).mp h
      linarith
    -- Decompose Finset.univ = {u, v} ∪ R (disjoint):
    have hdisj : Disjoint ({u, v} : Finset (Fin N)) R := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [R, Finset.mem_erase] at hj2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
      rcases hj1 with rfl | rfl
      · exact hj2.1 rfl
      · exact hj2.2.1 rfl
    have hunion : ({u, v} : Finset (Fin N)) ∪ R = Finset.univ := by
      ext j
      by_cases hju : j = u <;> by_cases hjv : j = v <;> simp [R, hju, hjv]
    have hL_split := subsetAngularMomentum_disjoint_union Γ hdisj
    have htot_def : subsetAngularMomentum Γ Finset.univ = totalAngularMomentum Γ := rfl
    rw [hunion, htot_def, hL0] at hL_split
    have hL_pair : subsetAngularMomentum Γ ({u, v} : Finset (Fin N)) = Γ u * Γ v := by
      have hnot : u ∉ ({v} : Finset (Fin N)) := Finset.notMem_singleton.mpr huv
      have hsingle : subsetAngularMomentum Γ {v} = 0 := by
        simp only [subsetAngularMomentum_apply, Finset.sum_singleton]
        have he : ({v} : Finset (Fin N)).filter (v < ·) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and]; rintro rfl; exact lt_irrefl x
        rw [he, Finset.sum_empty]
      rw [show ({u, v} : Finset (Fin N)) = insert u {v} from rfl,
        subsetAngularMomentum_insert Γ hnot, hsingle, subsetVorticity_apply,
        Finset.sum_singleton, zero_add]
    have hv_pair : subsetVorticity Γ ({u, v} : Finset (Fin N)) = Γ u + Γ v := by
      rw [subsetVorticity_apply, Finset.sum_pair huv]
    rw [hL_pair, hv_pair, mul_comm (Γ u + Γ v), hrel] at hL_split
    exact ⟨hL0, by linarith⟩

/-- **Proposition 4.6** (`\label{Prp:isolate-z_123}`, lines 591–630): Suppose a diagram of a
singular sequence `S` (with nonzero real vorticities) has an isolated triangle `{u, v, w}` of
$z$-strokes where `v` and `w` are $z$-circled, `u` is not $z$-circled, and there is no other
$z$-circle in the diagram. Let $R = \mathrm{univ} \setminus \{u, v, w\}$. Then:
1. $\Gamma_v + \Gamma_w \neq 0$ and $(v, w)$ is a maximal $z$-stroke;
2. $\Lambda \in \{1, -1, i, -i\}$;
3. If $\Lambda = \pm 1$, then $\sum_{j \in R} \Gamma_j = 0$;
4. If $\Lambda = \pm i$, then $L = 0$ and
   $L_{\{u,v,w\}} = L_R + \Gamma_u \sum_{j \in R} \Gamma_j$. -/
theorem SingularSequence.prp_isolate_z123 {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0)
    {u v w : Fin N} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hst_uv : S.diagram.zStroke u v = true)
    (hst_uw : S.diagram.zStroke u w = true)
    (hst_vw : S.diagram.zStroke v w = true)
    (hiso : S.diagram.IsIsolatedZComponent ({u, v, w} : Finset (Fin N)))
    (hcu : S.diagram.zCircle u = false)
    (hcv : S.diagram.zCircle v = true) (hcw : S.diagram.zCircle w = true)
    (honly : ∀ j : Fin N, j ≠ v → j ≠ w → S.diagram.zCircle j = false) :
    let T : Finset (Fin N) := {u, v, w}
    let R : Finset (Fin N) := Finset.univ \ T
    Γ v + Γ w ≠ 0 ∧ S.IsMaximalZStroke v w ∧
      (Λ = 1 ∨ Λ = -1 ∨ Λ = Complex.I ∨ Λ = -Complex.I) ∧
      ((Λ = 1 ∨ Λ = -1) → subsetVorticity Γ R = 0) ∧
      ((Λ = Complex.I ∨ Λ = -Complex.I) →
        totalAngularMomentum Γ = 0 ∧
          subsetAngularMomentum Γ T =
            subsetAngularMomentum Γ R + Γ u * subsetVorticity Γ R) := by
  intro T R
  obtain ⟨hzmax, hsum_ne, _, _⟩ := S.cor_sumT12_only_two hvw hcv hcw honly hst_vw (hΓ v)
  have hzu0 : S.zLim u = 0 := by simpa using hcu
  -- Rule III on {u, v, w}: Γ_v z_v^* + Γ_w z_w^* = 0
  have hsum_vw : (Γ v : ℂ) * S.zLim v + (Γ w : ℂ) * S.zLim w = 0 := by
    have h := S.rule_III_lim hiso
    have hnot_u : u ∉ ({v, w} : Finset (Fin N)) := by simp [huv, huw]
    rw [show ({u, v, w} : Finset (Fin N)) = insert u {v, w} from rfl,
      Finset.sum_insert hnot_u, Finset.sum_pair hvw, hzu0, mul_zero, zero_add] at h
    exact h
  have hzw_ne : S.zLim w ≠ 0 := by simpa using hcw
  let a : ℂ := S.zLim w / (Γ v : ℂ)
  have ha_ne : a ≠ 0 := div_ne_zero hzw_ne (Complex.ofReal_ne_zero.mpr (hΓ v))
  have hzw_eq : S.zLim w = (Γ v : ℂ) * a := by
    dsimp [a]; field_simp [Complex.ofReal_ne_zero.mpr (hΓ v)]
  have hzv_eq : S.zLim v = -(Γ w : ℂ) * a := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hΓ v))
    linear_combination hsum_vw - (Γ w : ℂ) * hzw_eq
  have hzv_ne : S.zLim v ≠ 0 := by simpa using hcv
  -- From eq_zLim u = 0 and isolation of T: Γ_v Z_{vu}^* + Γ_w Z_{wu}^* = 0
  have hZ_rel : (Γ v : ℂ) * S.ZLim v u + (Γ w : ℂ) * S.ZLim w u = 0 := by
    have heq := S.eq_zLim u
    rw [hzu0, mul_zero] at heq
    have hv_er : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    have hw_er : w ∈ (Finset.univ.erase u).erase v :=
      Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩⟩
    rw [← Finset.add_sum_erase _ _ hv_er, ← Finset.add_sum_erase _ _ hw_er] at heq
    have hrest0 : ∑ j ∈ ((Finset.univ.erase u).erase v).erase w, (Γ j : ℂ) * S.ZLim j u = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjw : j ≠ w := (Finset.mem_erase.mp hj).1
      have hjv : j ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
      have hju : j ≠ u :=
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))).1
      have hj_not : j ∉ T := by simp [T, hju, hjv, hjw]
      have hfalse : S.diagram.zStroke j u = false :=
        S.diagram.zStroke_symm u j ▸ hiso u (by simp) j hj_not
      have hZ0 : S.ZLim j u = 0 := by simpa using hfalse
      simp [hZ0]
    rw [hrest0, add_zero] at heq
    exact heq.symm
  have hZwu_ne : S.ZLim w u ≠ 0 := by
    have h := S.diagram.zStroke_symm u w ▸ hst_uw
    simpa using h
  let b : ℂ := S.ZLim w u / (Γ v : ℂ)
  have hb_ne : b ≠ 0 := div_ne_zero hZwu_ne (Complex.ofReal_ne_zero.mpr (hΓ v))
  have hZwu_eq : S.ZLim w u = (Γ v : ℂ) * b := by
    dsimp [b]; field_simp [Complex.ofReal_ne_zero.mpr (hΓ v)]
  have hZvu_eq : S.ZLim v u = -(Γ w : ℂ) * b := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hΓ v))
    linear_combination hZ_rel - (Γ w : ℂ) * hZwu_eq
  have hZvu_ne : S.ZLim v u ≠ 0 := by
    have h := S.diagram.zStroke_symm u v ▸ hst_uv
    simpa using h
  -- Compute w_{vw} / ε² limit via w_{vw} = w_{vu} + w_{uw} = 1/Z_{vu} - 1/Z_{wu}:
  have hw_vw_lim : Tendsto (fun n ↦ (S.seq n).wDiff v w / S.epsSq n)
      atTop (nhds (-(((Γ v + Γ w : ℝ) : ℂ) / ((Γ v : ℂ) * (Γ w : ℂ) * b)))) := by
    have h1 : Tendsto (fun n ↦ (S.seq n).wDiff v u / S.epsSq n) atTop (nhds ((S.ZLim v u)⁻¹)) := by
      refine ((S.tendsto_scaled_Z v u).inv₀ hZvu_ne).congr fun n ↦ ?_
      have hmul := (S.sol n).mul_wDiff_of_ne huv.symm
      have hw := eq_inv_of_mul_eq_one_right hmul
      simp only [SingularSequence.invEpsSq_apply, SingularSequence.epsSq_apply,
          Complex.ofReal_inv, hw]
      field_simp [S.invEpsSq_ne_zero n, left_ne_zero_of_mul_eq_one hmul]
    have h2 : Tendsto (fun n ↦ (S.seq n).wDiff w u / S.epsSq n) atTop (nhds ((S.ZLim w u)⁻¹)) := by
      refine ((S.tendsto_scaled_Z w u).inv₀ hZwu_ne).congr fun n ↦ ?_
      have hmul := (S.sol n).mul_wDiff_of_ne huw.symm
      have hw := eq_inv_of_mul_eq_one_right hmul
      simp only [SingularSequence.invEpsSq_apply, SingularSequence.epsSq_apply,
          Complex.ofReal_inv, hw]
      field_simp [S.invEpsSq_ne_zero n, left_ne_zero_of_mul_eq_one hmul]
    have hsub := h1.sub h2
    have hval : (S.ZLim v u)⁻¹ - (S.ZLim w u)⁻¹ =
        -(((Γ v + Γ w : ℝ) : ℂ) / ((Γ v : ℂ) * (Γ w : ℂ) * b)) := by
      rw [hZvu_eq, hZwu_eq]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (hΓ v), Complex.ofReal_ne_zero.mpr (hΓ w), hb_ne]
      ring
    rw [hval] at hsub
    refine hsub.congr fun n ↦ ?_
    rw [← sub_div]
    congr 1
    simp [ExtendedConfig.wDiff_apply]
  -- Hence Z_{vw}^* = -b * Γ_v * Γ_w / (Γ_v + Γ_w):
  have hZvw_eq : S.ZLim v w = -b * ((Γ v : ℂ) * (Γ w : ℂ)) / ((Γ v + Γ w : ℝ) : ℂ) := by
    have hlim_ne : -(((Γ v + Γ w : ℝ) : ℂ) / ((Γ v : ℂ) * (Γ w : ℂ) * b)) ≠ 0 := by
      apply neg_ne_zero.mpr
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr hsum_ne)
        (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (hΓ v))
          (Complex.ofReal_ne_zero.mpr (hΓ w))) hb_ne)
    have hinv := hw_vw_lim.inv₀ hlim_ne
    have hZ : Tendsto (fun n ↦ (S.seq n).Z v w / S.invEpsSq n) atTop (nhds (S.ZLim v w)) :=
      S.tendsto_scaled_Z v w
    have hcongr : Tendsto (fun n ↦ (S.seq n).Z v w / S.invEpsSq n)
        atTop (nhds ((-(((Γ v + Γ w : ℝ) : ℂ) / ((Γ v : ℂ) * (Γ w : ℂ) * b)))⁻¹)) := by
      refine hinv.congr fun n ↦ ?_
      have hmul := (S.sol n).mul_wDiff_of_ne hvw
      have hZ_n := eq_inv_of_mul_eq_one_left hmul
      simp only [SingularSequence.invEpsSq_apply, SingularSequence.epsSq_apply,
          Complex.ofReal_inv, hZ_n]
      field_simp [S.invEpsSq_ne_zero n, right_ne_zero_of_mul_eq_one hmul]
    rw [tendsto_nhds_unique hZ hcongr]
    field_simp [Complex.ofReal_ne_zero.mpr hsum_ne,
      Complex.ofReal_ne_zero.mpr (hΓ v), Complex.ofReal_ne_zero.mpr (hΓ w), hb_ne]
  -- Express L_T explicitly: L_T = Γ_u (Γ_v + Γ_w) + Γ_v Γ_w
  have hLT_eq : subsetAngularMomentum Γ T = Γ u * (Γ v + Γ w) + Γ v * Γ w := by
    have hu_not : u ∉ ({v, w} : Finset (Fin N)) := by simp [huv, huw]
    have hv_not : v ∉ ({w} : Finset (Fin N)) := Finset.notMem_singleton.mpr hvw
    have hsingle : subsetAngularMomentum Γ {w} = 0 := by
      simp only [subsetAngularMomentum_apply, Finset.sum_singleton]
      have he : ({w} : Finset (Fin N)).filter (w < ·) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
          iff_false, not_and]; rintro rfl; exact lt_irrefl x
      rw [he, Finset.sum_empty]
    rw [show T = insert u (insert v {w}) from rfl, subsetAngularMomentum_insert Γ hu_not,
      subsetAngularMomentum_insert Γ hv_not, hsingle, subsetVorticity_apply, subsetVorticity_apply,
      Finset.sum_pair hvw, Finset.sum_singleton]
    ring
  -- From eq_zLim w - eq_zLim v and isolation of T: Λ (Γ_v + Γ_w) a = - L_T * b!
  have hLambda_a_eq : Λ * ((Γ v + Γ w : ℝ) : ℂ) * a = -(subsetAngularMomentum Γ T : ℂ) * b := by
    have heqw := S.eq_zLim w
    have heqv := S.eq_zLim v
    have hsplit_w : ∑ j ∈ Finset.univ.erase w, (Γ j : ℂ) * S.ZLim j w =
        (Γ u : ℂ) * S.ZLim u w + (Γ v : ℂ) * S.ZLim v w := by
      have hu_er : u ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨huw, Finset.mem_univ u⟩
      have hv_er : v ∈ (Finset.univ.erase w).erase u :=
        Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ v⟩⟩
      rw [← Finset.add_sum_erase _ _ hu_er, ← Finset.add_sum_erase _ _ hv_er]
      have h0 : ∑ j ∈ ((Finset.univ.erase w).erase u).erase v, (Γ j : ℂ) * S.ZLim j w = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
        have hju : j ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
        have hjw : j ≠ w :=
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))).1
        have hj_not : j ∉ T := by simp [T, hju, hjv, hjw]
        have hf : S.diagram.zStroke j w = false :=
          S.diagram.zStroke_symm w j ▸ hiso w (by simp) j hj_not
        have hZ0 : S.ZLim j w = 0 := by simpa using hf
        simp [hZ0]
      rw [h0, add_zero]
    have hsplit_v : ∑ j ∈ Finset.univ.erase v, (Γ j : ℂ) * S.ZLim j v =
        (Γ u : ℂ) * S.ZLim u v + (Γ w : ℂ) * S.ZLim w v := by
      have hu_er : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
      have hw_er : w ∈ (Finset.univ.erase v).erase u :=
        Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩⟩
      rw [← Finset.add_sum_erase _ _ hu_er, ← Finset.add_sum_erase _ _ hw_er]
      have h0 : ∑ j ∈ ((Finset.univ.erase v).erase u).erase w, (Γ j : ℂ) * S.ZLim j v = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjw : j ≠ w := (Finset.mem_erase.mp hj).1
        have hju : j ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
        have hjv : j ≠ v :=
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))).1
        have hj_not : j ∉ T := by simp [T, hju, hjv, hjw]
        have hf : S.diagram.zStroke j v = false :=
          S.diagram.zStroke_symm v j ▸ hiso v (by simp) j hj_not
        have hZ0 : S.ZLim j v = 0 := by simpa using hf
        simp [hZ0]
      rw [h0, add_zero]
    rw [hsplit_w, hzw_eq, S.ZLim_skew u w, hZwu_eq] at heqw
    rw [hsplit_v, hzv_eq, S.ZLim_skew u v, hZvu_eq, S.ZLim_skew w v] at heqv
    have hdiff : Λ * ((Γ v + Γ w : ℝ) : ℂ) * a =
        ((Γ v + Γ w : ℝ) : ℂ) * S.ZLim v w -
          (Γ u : ℂ) * ((Γ v : ℂ) * b + (Γ w : ℂ) * b) := by
      push_cast at *; linear_combination heqw - heqv
    rw [hdiff, hZvw_eq, hLT_eq]
    have hsumC : (Γ v : ℂ) + (Γ w : ℂ) ≠ 0 := by exact_mod_cast hsum_ne
    push_cast
    field_simp [hsumC]
    ring
  have hLT_ne : subsetAngularMomentum Γ T ≠ 0 := by
    intro h0
    rw [h0, Complex.ofReal_zero, neg_zero, zero_mul] at hLambda_a_eq
    exact mul_ne_zero (mul_ne_zero (S.sol 0).lambda_ne_zero
      (Complex.ofReal_ne_zero.mpr hsum_ne)) ha_ne hLambda_a_eq
  -- Also compute conj Λ * (w_{vw} / ε²) limit from conj_lambda_mul_wDiff:
  let Rest : Finset (Fin N) := (Finset.univ.erase w).erase v
  set dR : ℝ := Γ v * Γ w + (Γ v + Γ w) * subsetVorticity Γ Rest with hdR_def
  have hw_rhs_lim : Tendsto (fun n ↦ conj Λ * ((S.seq n).wDiff v w / S.epsSq n))
      atTop (nhds ((dR : ℂ) / ((Γ v : ℂ) * (Γ w : ℂ) * a))) := by
    have hWvw_lim : Tendsto (fun n ↦ ((Γ v + Γ w : ℝ) : ℂ) * ((S.seq n).W v w / S.epsSq n))
        atTop (nhds (1 / a)) := by
      have hz : Tendsto (fun n ↦ (S.seq n).zDiff v w / S.invEpsSq n)
          atTop (nhds (((Γ v + Γ w : ℝ) : ℂ) * a)) := by
        have h := (S.tendsto_scaled_z w).sub (S.tendsto_scaled_z v)
        have hval : S.zLim w - S.zLim v = ((Γ v + Γ w : ℝ) : ℂ) * a := by
          rw [hzw_eq, hzv_eq]; push_cast; ring
        rw [hval] at h
        exact h.congr fun n ↦ by simp [ExtendedConfig.zDiff_apply, sub_div]
      have hc_ne : ((Γ v + Γ w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum_ne
      have hinv := (hz.inv₀ (mul_ne_zero hc_ne ha_ne)).const_mul ((Γ v + Γ w : ℝ) : ℂ)
      have hval : ((Γ v + Γ w : ℝ) : ℂ) * (((Γ v + Γ w : ℝ) : ℂ) * a)⁻¹ = 1 / a := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul, one_div]
      rw [hval] at hinv
      refine hinv.congr fun n ↦ ?_
      have hmul := (S.sol n).mul_zDiff_of_ne hvw
      have hW := eq_inv_of_mul_eq_one_left hmul
      simp only [SingularSequence.invEpsSq_apply, SingularSequence.epsSq_apply,
          Complex.ofReal_inv, hW]
      field_simp [S.invEpsSq_ne_zero n, right_ne_zero_of_mul_eq_one hmul]
    have hWj_lim : ∀ j ∈ Rest, Tendsto
        (fun n ↦ ((S.seq n).W j w - (S.seq n).W j v) / S.epsSq n)
        atTop (nhds (((Γ v + Γ w : ℝ) : ℂ) / ((Γ v : ℂ) * (Γ w : ℂ) * a))) := by
      intro j hj
      have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
      have hjw : j ≠ w := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
      have hzj0 : S.zLim j = 0 := by simpa using honly j hjv hjw
      have h1 : Tendsto (fun n ↦ (S.seq n).W j w / S.epsSq n) atTop (nhds ((S.zLim w)⁻¹)) := by
        have hz : Tendsto (fun n ↦ (S.seq n).zDiff j w / S.invEpsSq n) atTop (nhds (S.zLim w)) := by
          simpa [ExtendedConfig.zDiff_apply, sub_div, hzj0] using
            (S.tendsto_scaled_z w).sub (S.tendsto_scaled_z j)
        refine (hz.inv₀ hzw_ne).congr fun n ↦ ?_
        have hmul := (S.sol n).mul_zDiff_of_ne hjw
        have hW := eq_inv_of_mul_eq_one_left hmul
        simp only [SingularSequence.invEpsSq_apply, SingularSequence.epsSq_apply,
          Complex.ofReal_inv, hW]
        field_simp [S.invEpsSq_ne_zero n, right_ne_zero_of_mul_eq_one hmul]
      have h2 : Tendsto (fun n ↦ (S.seq n).W j v / S.epsSq n) atTop (nhds ((S.zLim v)⁻¹)) := by
        have hz : Tendsto (fun n ↦ (S.seq n).zDiff j v / S.invEpsSq n) atTop (nhds (S.zLim v)) := by
          simpa [ExtendedConfig.zDiff_apply, sub_div, hzj0] using
            (S.tendsto_scaled_z v).sub (S.tendsto_scaled_z j)
        refine (hz.inv₀ hzv_ne).congr fun n ↦ ?_
        have hmul := (S.sol n).mul_zDiff_of_ne hjv
        have hW := eq_inv_of_mul_eq_one_left hmul
        simp only [SingularSequence.invEpsSq_apply, SingularSequence.epsSq_apply,
          Complex.ofReal_inv, hW]
        field_simp [S.invEpsSq_ne_zero n, right_ne_zero_of_mul_eq_one hmul]
      have hsub := h1.sub h2
      have hgv : (Γ v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΓ v)
      have hgw : (Γ w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΓ w)
      have hval : (S.zLim w)⁻¹ - (S.zLim v)⁻¹ =
          ((Γ v + Γ w : ℝ) : ℂ) / ((Γ v : ℂ) * (Γ w : ℂ) * a) := by
        rw [hzw_eq, hzv_eq]; push_cast
        field_simp [hgv, hgw, ha_ne]
        ring
      rw [hval] at hsub
      exact hsub.congr fun n ↦ (sub_div _ _ _).symm
    have hsum_lim := hWvw_lim.add (tendsto_finset_sum_complex Rest fun j hj ↦
      (hWj_lim j hj).const_mul (Γ j : ℂ))
    have hgv : (Γ v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΓ v)
    have hgw : (Γ w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΓ w)
    have hdR_eq : 1 / a + ∑ j ∈ Rest,
          (Γ j : ℂ) * (((Γ v + Γ w : ℝ) : ℂ) / ((Γ v : ℂ) * (Γ w : ℂ) * a)) =
        (dR : ℂ) / ((Γ v : ℂ) * (Γ w : ℂ) * a) := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← subsetVorticity_apply, hdR_def]
      push_cast
      field_simp [hgv, hgw, ha_ne]
    rw [hdR_eq] at hsum_lim
    refine hsum_lim.congr fun n ↦ ?_
    calc ((Γ v + Γ w : ℝ) : ℂ) * ((S.seq n).W v w / S.epsSq n) +
          ∑ j ∈ Rest, (Γ j : ℂ) * (((S.seq n).W j w - (S.seq n).W j v) / S.epsSq n)
      _ = (((Γ v + Γ w : ℝ) : ℂ) * (S.seq n).W v w +
            ∑ j ∈ Rest, (Γ j : ℂ) * ((S.seq n).W j w - (S.seq n).W j v)) / S.epsSq n := by
        rw [add_div, mul_div_assoc, Finset.sum_div]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ (mul_div_assoc _ _ _).symm
      _ = (conj Λ * (S.seq n).wDiff v w) / S.epsSq n := by
        rw [(S.sol n).conj_lambda_mul_wDiff hvw]
      _ = conj Λ * ((S.seq n).wDiff v w / S.epsSq n) := mul_div_assoc _ _ _
  have heq_w : conj Λ * (-(((Γ v + Γ w : ℝ) : ℂ) / ((Γ v : ℂ) * (Γ w : ℂ) * b))) =
      (dR : ℂ) / ((Γ v : ℂ) * (Γ w : ℂ) * a) :=
    tendsto_nhds_unique (hw_vw_lim.const_mul (conj Λ)) hw_rhs_lim
  -- Deduce conj Λ / Λ = dR / L_T (line 622):
  set LT : ℝ := subsetAngularMomentum Γ T with hLT_def
  have hconj_div : conj Λ / Λ = ((dR / LT : ℝ) : ℂ) := by
    have hgv : (Γ v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΓ v)
    have hgw : (Γ w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΓ w)
    have hLTC : (LT : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLT_ne
    have hΛ_ne : Λ ≠ 0 := (S.sol 0).lambda_ne_zero
    have h1 : -conj Λ * ((Γ v + Γ w : ℝ) : ℂ) * a = (dR : ℂ) * b := by
      field_simp [hgv, hgw, ha_ne, hb_ne] at heq_w
      linear_combination heq_w
    have hLb : (LT : ℂ) * b = -(Λ * ((Γ v + Γ w : ℝ) : ℂ) * a) := by
      linear_combination hLambda_a_eq
    push_cast
    apply mul_right_cancel₀ (mul_ne_zero hLTC hb_ne)
    calc conj Λ / Λ * ((LT : ℂ) * b)
      _ = conj Λ / Λ * (-(Λ * ((Γ v + Γ w : ℝ) : ℂ) * a)) := by rw [hLb]
      _ = -conj Λ * ((Γ v + Γ w : ℝ) : ℂ) * a := by field_simp [hΛ_ne]
      _ = (dR : ℂ) * b := h1
      _ = (dR : ℂ) / (LT : ℂ) * ((LT : ℂ) * b) := by field_simp [hLTC]
  have hquad := unit_lambda_quadrant_of_conj_div_real (S.sol 0).norm_lambda hconj_div
  have h4cases : Λ = 1 ∨ Λ = -1 ∨ Λ = Complex.I ∨ Λ = -Complex.I := by
    rcases hquad with ⟨h1 | h2, _⟩ | ⟨h3 | h4, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
  -- Relate subsetVorticity Γ Rest = Γ u + subsetVorticity Γ R:
  have hv_Rest : subsetVorticity Γ Rest = Γ u + subsetVorticity Γ R := by
    have hu_Rest : u ∈ Rest :=
      Finset.mem_erase.mpr ⟨huv, Finset.mem_erase.mpr ⟨huw, Finset.mem_univ u⟩⟩
    have herase_Rest : Rest.erase u = R := by
      ext j
      by_cases hju : j = u <;> by_cases hjv : j = v <;> by_cases hjw : j = w <;>
        simp [Rest, R, T, hju, hjv, hjw]
    rw [subsetVorticity_apply, ← Finset.add_sum_erase Rest _ hu_Rest, herase_Rest,
      ← subsetVorticity_apply]
  refine ⟨hsum_ne, ⟨hst_vw, hzmax⟩, h4cases, ?_, ?_⟩
  · intro hpm1
    have hrat1 : dR / LT = 1 := by
      rcases hquad with ⟨_, hr⟩ | ⟨hI, _⟩
      · exact hr
      · exfalso
        rcases hpm1 with rfl | rfl <;> rcases hI with h | h <;>
          exact absurd (congrArg Complex.im h) (by simp)
    have hdR_eq_LT : dR = LT := (div_eq_one_iff_eq hLT_ne).mp hrat1
    rw [hdR_def, hv_Rest, hLT_eq] at hdR_eq_LT
    have hprod0 : (Γ v + Γ w) * subsetVorticity Γ R = 0 := by linarith
    exact (mul_eq_zero.mp hprod0).resolve_left hsum_ne
  · intro hpmI
    have hne_conj : Λ ≠ conj Λ := by
      rcases hpmI with rfl | rfl <;> intro h <;> {
        have him := congrArg Complex.im h
        simp only [Complex.I_im, Complex.conj_I, Complex.neg_im] at him
        norm_num at him
      }
    have hL0 : totalAngularMomentum Γ = 0 :=
      (S.sol 0).totalAngularMomentum_eq_zero_of_ne_conj hne_conj
    have hrat_neg1 : dR / LT = -1 := by
      rcases hquad with ⟨hR, _⟩ | ⟨_, hr⟩
      · exfalso
        rcases hpmI with rfl | rfl <;> rcases hR with h | h <;>
          exact absurd (congrArg Complex.im h) (by simp)
      · exact hr
    have hdR_eq : dR = -LT := by
      have h := div_eq_iff hLT_ne |>.mp hrat_neg1
      linarith
    rw [hdR_def, hv_Rest] at hdR_eq
    -- Also decompose Finset.univ = T ∪ R:
    have hdisj : Disjoint T R := Finset.disjoint_sdiff
    have hunion : T ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ T)
    have hL_split := subsetAngularMomentum_disjoint_union Γ hdisj
    have htot_def : subsetAngularMomentum Γ Finset.univ = totalAngularMomentum Γ := rfl
    rw [hunion, htot_def, hL0] at hL_split
    have hv_T : subsetVorticity Γ T = Γ u + (Γ v + Γ w) := by
      have hu_not : u ∉ ({v, w} : Finset (Fin N)) := by simp [huv, huw]
      rw [show T = insert u {v, w} from rfl, subsetVorticity_apply,
        Finset.sum_insert hu_not, Finset.sum_pair hvw]
    rw [hv_T] at hL_split
    refine ⟨hL0, ?_⟩
    linear_combination hL_split + hdR_eq + hLT_eq

end Papers.arxiv_2411_09715
