module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v1),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04990.SequentialGradientTrapping

import PaperLib.Dynamics.Hyperbolic.CenterStableBasin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Dynamics.Flow.Variational

/-!
# Prefix Reduction, Unstable Basin Nullity, and Flow Uniqueness

Prefix critical-point countability, causal prefix flow agreement, Lebesgue nullity of basins of
strongly unstable equilibria (via center-stable manifold nullity), and uniqueness of global and
forward ODE solutions for sequential gradient-like particle systems on $(\mathbb{S}^1)^n$.

## Main declarations

- `Papers.«arxiv-2411.04990».countable_critPts_prefix`: countability of equilibria for every
  $m$-particle prefix truncation (`m ≤ n`) under isolated 1D critical points.
- `Papers.«arxiv-2411.04990».prefix_flow_agree`: agreement of the first `m` coordinates of the
  `(m + 1)`-particle flow with the `m`-particle flow.
- `Papers.«arxiv-2411.04990».volume_tendsto_unstable_eq_zero`: Lebesgue nullity of the set of
  initial conditions whose forward flow converges to a strongly unstable equilibrium.
- `Papers.«arxiv-2411.04990».flow_eq_of_isSeqGradSolution`,
  `Papers.«arxiv-2411.04990».flow_eq_of_isSeqGradForwardSolution`: uniqueness identifying any
  global or forward sequential gradient-like ODE solution with `TauCeti.flowOfLipschitz`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2411.04990v1`),
Section `\ref{sec:proof_lemma_convergence}` (lines 1618–1679).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_04990

open Filter MeasureTheory Metric Polynomial Real Set Topology
open scoped BigOperators ContDiff ENNReal Matrix NNReal

/-! ### Prefix Equilibrium Countability, Flow Reduction, and Unstable Nullity -/

section PrefixProperties

/-- Under $E_k \in C^2$, causality of $E$ and $Z$, uniform positivity $0 < c_{\mathrm{low}} < Z_k$,
and isolated 1D critical points, the equilibrium set of every $m$-particle prefix truncation
`seqGradPrefixField E Z m hm` (`m ≤ n`) is countable. -/
theorem countable_critPts_prefix {n : ℕ} {E Z : Fin n → (Fin n → ℝ) → ℝ}
    {c_low C_high : ℝ}
    (hE_reg : ∀ k : Fin n, ContDiff ℝ 2 (E k))
    (hE_causal : ∀ (k : Fin n) (φ ψ : Fin n → ℝ), (∀ j : Fin n, j ≤ k → φ j = ψ j) →
      E k φ = E k ψ)
    (hZ_causal : ∀ (k : Fin n) (φ ψ : Fin n → ℝ), (∀ j : Fin n, j ≤ k → φ j = ψ j) →
      Z k φ = Z k ψ)
    (hc_pos : 0 < c_low)
    (hZ_bounds : ∀ (k : Fin n) (φ : Fin n → ℝ), c_low < Z k φ ∧ Z k φ < C_high)
    (h_isol : ∀ (k : Fin n) (φ : Fin n → ℝ) (ψ : ℝ),
      deriv (fun s : ℝ ↦ E k (Function.update φ k s)) ψ = 0 →
      ∃ δ > 0, ∀ ψ' : ℝ, |ψ' - ψ| < δ →
        deriv (fun s : ℝ ↦ E k (Function.update φ k s)) ψ' = 0 → ψ' = ψ) :
    ∀ (m : ℕ) (hm : m ≤ n),
      ({p : Fin m → ℝ | seqGradPrefixField E Z m hm p = 0}).Countable := by
  intro m
  induction m with
  | zero =>
    intro hm
    exact Set.to_countable _
  | succ m ih =>
    intro hm
    have hm_le : m ≤ n := Nat.le_of_succ_le hm
    let S_prev : Set (Fin m → ℝ) := {q : Fin m → ℝ | seqGradPrefixField E Z m hm_le q = 0}
    have hS_prev : S_prev.Countable := ih hm_le
    let k_last : Fin n := ⟨m, hm⟩
    let Ψ_k : (Fin m → ℝ) → ℝ → ℝ := fun q s ↦
      deriv (fun r : ℝ ↦ E k_last (Function.update (extendByZero (n := n) (Fin.snoc q (0 : ℝ)))
        k_last r)) s
    let S_next : (Fin m → ℝ) → ℤ → Set (Fin (m + 1) → ℝ) := fun q r ↦
      (fun ψ : ℝ ↦ Fin.snoc q ψ) ''
        {ψ ∈ Icc ((r : ℝ) * (2 * Real.pi)) (((r : ℝ) + 1) * (2 * Real.pi)) | Ψ_k q ψ = 0}
    have hsub : {p : Fin (m + 1) → ℝ | seqGradPrefixField E Z (m + 1) hm p = 0} ⊆
        ⋃ q ∈ S_prev, ⋃ r : ℤ, S_next q r := by
      intro p hp
      simp only [mem_ofPred_eq] at hp
      let q : Fin m → ℝ := Fin.init p
      have hq_crit : q ∈ S_prev := by
        simp only [S_prev, mem_ofPred_eq]
        ext j
        have hpj := congr_fun hp j.castSucc
        simp only [seqGradPrefixField_apply, seqGradField_apply, Pi.zero_apply] at hpj ⊢
        let j1 : Fin n := ⟨j.val, j.isLt.trans_le hm_le⟩
        let j2 : Fin n := ⟨(j.castSucc).val, (j.castSucc).isLt.trans_le hm⟩
        have hj12 : j1 = j2 := Fin.ext rfl
        have hprefix : ∀ j₀ : Fin n,
            j₀ ≤ j1 → extendByZero (n := n) q j₀ = extendByZero (n := n) p j₀ := by
          intro j₀ hj₀
          have hj₀_lt_m : j₀.val < m := lt_of_le_of_lt hj₀ j.isLt
          have hj₀_lt_m1 : j₀.val < m + 1 := hj₀_lt_m.trans (Nat.lt_succ_self m)
          rw [extendByZero_lt q hj₀_lt_m, extendByZero_lt p hj₀_lt_m1]
          rfl
        have hZ_eq : Z j1 (extendByZero q) = Z j1 (extendByZero p) :=
          hZ_causal j1 _ _ hprefix
        have hE_eq : (fun s : ℝ ↦ E j1 (Function.update (extendByZero q) j1 s)) =
            fun s : ℝ ↦ E j1 (Function.update (extendByZero p) j1 s) := by
          ext s
          apply hE_causal j1
          intro r hr
          by_cases hrj : r = j1
          · subst hrj; simp
          · simp only [Function.update_of_ne hrj]
            exact hprefix r hr
        have hqp_j1 : extendByZero (n := n) q j1 = extendByZero (n := n) p j1 :=
          hprefix j1 le_rfl
        change -(Z j1 (extendByZero q))⁻¹ *
            deriv (fun s : ℝ ↦ E j1 (Function.update (extendByZero q) j1 s))
              (extendByZero (n := n) q j1) = 0
        rw [hZ_eq, hE_eq, hqp_j1]
        simpa only [hj12] using hpj
      have hlast := congr_fun hp (Fin.last m)
      simp only [seqGradPrefixField_apply, seqGradField_apply, Pi.zero_apply] at hlast
      have hZ_ne : -(Z k_last (extendByZero p))⁻¹ ≠ 0 :=
        neg_ne_zero.mpr (inv_ne_zero (hc_pos.trans (hZ_bounds k_last _).1).ne')
      have hderiv0 : deriv (fun s : ℝ ↦
          E k_last (Function.update (extendByZero (n := n) p) k_last s)) (p (Fin.last m)) = 0 := by
        have hkl : k_last = ⟨(Fin.last m).val, (Fin.last m).isLt.trans_le hm⟩ := Fin.ext rfl
        have h1 : extendByZero (n := n) p k_last = p (Fin.last m) := by
          rw [extendByZero_lt (i := k_last) p (Fin.last m).isLt]
          rfl
        change -(Z k_last (extendByZero p))⁻¹ *
            deriv (fun s : ℝ ↦ E k_last (Function.update (extendByZero p) k_last s))
              (extendByZero (n := n) p k_last) = 0 at hlast
        rw [h1] at hlast
        exact (mul_eq_zero.mp hlast).resolve_left hZ_ne
      have hΨ0 : Ψ_k q (p (Fin.last m)) = 0 := by
        dsimp only [Ψ_k]
        have heq_line : (fun r : ℝ ↦
            E k_last (Function.update (extendByZero (n := n) (Fin.snoc q (0 : ℝ))) k_last r)) =
            fun r : ℝ ↦ E k_last (Function.update (extendByZero (n := n) p) k_last r) := by
          ext r
          apply hE_causal k_last
          intro j hj
          by_cases hjk : j = k_last
          · subst hjk; simp
          · simp only [Function.update_of_ne hjk]
            have hjk_lt : j.val < m := lt_of_le_of_ne hj fun h ↦ hjk (Fin.ext h)
            have hjk_lt1 : j.val < m + 1 := hjk_lt.trans (Nat.lt_succ_self m)
            rw [extendByZero_lt _ hjk_lt1, extendByZero_lt _ hjk_lt1]
            let j₀ : Fin m := ⟨j.val, hjk_lt⟩
            have hj_eq : (⟨j.val, hjk_lt1⟩ : Fin (m + 1)) = j₀.castSucc := Fin.ext rfl
            change Fin.snoc (α := fun _ ↦ ℝ) q 0 ⟨j.val, hjk_lt1⟩ = p ⟨j.val, hjk_lt1⟩
            rw [hj_eq, Fin.snoc_castSucc]
            rfl
        rw [heq_line]
        exact hderiv0
      let r : ℤ := ⌊p (Fin.last m) / (2 * Real.pi)⌋
      refine mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq_crit, mem_iUnion.mpr ⟨r, ?_⟩⟩⟩
      refine ⟨p (Fin.last m), ⟨⟨?_, ?_⟩, hΨ0⟩, ?_⟩
      · have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        have hlo := Int.floor_le (p (Fin.last m) / (2 * Real.pi))
        have hmul := mul_le_mul_of_nonneg_right hlo h2pi.le
        rwa [div_mul_cancel₀ _ h2pi.ne'] at hmul
      · have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        have hhi := (Int.lt_floor_add_one (p (Fin.last m) / (2 * Real.pi))).le
        have hmul := mul_le_mul_of_nonneg_right hhi h2pi.le
        rwa [div_mul_cancel₀ _ h2pi.ne'] at hmul
      · exact Fin.snoc_init_self p
    refine Set.Countable.mono hsub ?_
    refine Set.Countable.biUnion hS_prev fun q _ ↦ ?_
    refine Set.countable_iUnion fun r ↦ Set.Countable.image ?_ _
    have hcont_Ψ : Continuous (Ψ_k q) := by
      let φ₀ := extendByZero (n := n) (Fin.snoc q (0 : ℝ))
      have hΨ_eq : Ψ_k q = fun s : ℝ ↦
          fderiv ℝ (E k_last) (Function.update φ₀ k_last s) (Pi.single k_last 1) := by
        ext s
        have hupd : Function.update φ₀ k_last s k_last = s := Function.update_self k_last s φ₀
        change deriv (fun r ↦ E k_last (Function.update φ₀ k_last r)) s = _
        have heq_f : (fun r ↦ E k_last (Function.update (Function.update φ₀ k_last s) k_last r)) =
            fun r ↦ E k_last (Function.update φ₀ k_last r) := by
          ext r; simp [Function.update_idem]
        have hd := deriv_update_eq_fderiv_single
          ((hE_reg k_last).differentiable (by norm_num) (Function.update φ₀ k_last s)) k_last
        rw [hupd, heq_f] at hd
        exact hd
      rw [hΨ_eq]
      have hupd_cont : Continuous (fun s : ℝ ↦ Function.update φ₀ k_last s) :=
        continuous_pi fun j ↦ by
          by_cases hjk : j = k_last
          · subst hjk; simp only [Function.update_self]; exact continuous_id
          · simpa [hjk] using continuous_const
      exact (((hE_reg k_last).continuous_fderiv (by norm_num)).comp hupd_cont).clm_apply
        continuous_const
    exact (finite_zeros_on_Icc_of_isolated hcont_Ψ (h_isol k_last _)).countable

/-- By causality, the first `m` coordinates of the `(m + 1)`-particle prefix flow coincide with the
`m`-particle prefix flow starting from `Fin.init u₀`. -/
theorem prefix_flow_agree {n : ℕ} {E Z : Fin n → (Fin n → ℝ) → ℝ}
    (hE_causal : ∀ (k : Fin n) (φ ψ : Fin n → ℝ), (∀ j : Fin n, j ≤ k → φ j = ψ j) →
      E k φ = E k ψ)
    (hZ_causal : ∀ (k : Fin n) (φ ψ : Fin n → ℝ), (∀ j : Fin n, j ≤ k → φ j = ψ j) →
      Z k φ = Z k ψ)
    {m : ℕ} (hm : m + 1 ≤ n) {K_m : ℝ≥0} {K_mp : ℝ≥0}
    (hLip_m : LipschitzWith K_m (seqGradPrefixField E Z m (Nat.le_of_succ_le hm)))
    (hLip_mp : LipschitzWith K_mp (seqGradPrefixField E Z (m + 1) hm))
    (u₀ : Fin (m + 1) → ℝ) (t : ℝ) :
    Fin.init (TauCeti.flowOfLipschitz (seqGradPrefixField E Z (m + 1) hm) hLip_mp t u₀) =
      TauCeti.flowOfLipschitz (seqGradPrefixField E Z m (Nat.le_of_succ_le hm))
        hLip_m t (Fin.init u₀) := by
  let γ : ℝ → Fin m → ℝ :=
    fun s ↦ Fin.init (TauCeti.flowOfLipschitz (seqGradPrefixField E Z (m + 1) hm) hLip_mp s u₀)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ
      (seqGradPrefixField E Z m (Nat.le_of_succ_le hm) (γ s)) s := by
    intro s
    rw [hasDerivAt_pi]
    intro j
    have hd := hasDerivAt_pi.mp
      (TauCeti.hasDerivAt_flowOfLipschitz hLip_mp u₀ s) j.castSucc
    refine hd.congr_deriv ?_
    have hm_le : m ≤ n := Nat.le_of_succ_le hm
    let j1 : Fin n := ⟨j.val, j.isLt.trans_le hm_le⟩
    let j2 : Fin n := ⟨(j.castSucc).val, (j.castSucc).isLt.trans_le hm⟩
    have hj12 : j1 = j2 := Fin.ext rfl
    simp only [seqGradPrefixField_apply, seqGradField_apply]
    let w_full := TauCeti.flowOfLipschitz (seqGradPrefixField E Z (m + 1) hm) hLip_mp s u₀
    have hprefix : ∀ r : Fin n, r ≤ j1 →
        extendByZero (n := n) w_full r = extendByZero (n := n) (Fin.init w_full) r := by
      intro r hr
      have hr_m : r.val < m := lt_of_le_of_lt hr j.isLt
      have hr_m1 : r.val < m + 1 := hr_m.trans (Nat.lt_succ_self m)
      rw [extendByZero_lt w_full hr_m1, extendByZero_lt (Fin.init w_full) hr_m]
      rfl
    have hZ_eq : Z j1 (extendByZero w_full) = Z j1 (extendByZero (Fin.init w_full)) :=
      hZ_causal j1 _ _ hprefix
    have hE_eq : (fun r : ℝ ↦ E j1 (Function.update (extendByZero w_full) j1 r)) =
        fun r : ℝ ↦ E j1 (Function.update (extendByZero (Fin.init w_full)) j1 r) := by
      ext r
      apply hE_causal j1
      intro q hq
      by_cases hqj : q = j1
      · subst hqj; simp
      · simp only [Function.update_of_ne hqj]
        exact hprefix q hq
    have hval_eq : extendByZero (n := n) w_full j1 =
        extendByZero (n := n) (Fin.init w_full) j1 :=
      hprefix j1 le_rfl
    change -(Z j2 (extendByZero w_full))⁻¹ *
        deriv (fun r : ℝ ↦ E j2 (Function.update (extendByZero w_full) j2 r))
          (extendByZero (n := n) w_full j2) =
      -(Z j1 (extendByZero (Fin.init w_full)))⁻¹ *
        deriv (fun r : ℝ ↦ E j1 (Function.update (extendByZero (Fin.init w_full)) j1 r))
          (extendByZero (n := n) (Fin.init w_full) j1)
    rw [← hj12, hZ_eq, hE_eq, hval_eq]
  have h0 : γ 0 = Fin.init u₀ := by
    ext j
    simp [γ]
  simpa only [γ, h0] using TauCeti.eq_flowOfLipschitz hLip_m hγ_deriv t

/-- For any $C^1$ globally Lipschitz vector field `F : (Fin m → ℝ) → (Fin m → ℝ)`, the set of
initial states converging forward in time to a strongly unstable equilibrium `p` has Lebesgue
measure zero. -/
theorem volume_tendsto_unstable_eq_zero {m : ℕ} {F : (Fin m → ℝ) → (Fin m → ℝ)} {K : ℝ≥0}
    {p : Fin m → ℝ}
    (hF_cd : ContDiff ℝ 1 F) (hLip : LipschitzWith K F)
    (hunstab : IsStronglyUnstableCritPt F p) :
    (volume : Measure (Fin m → ℝ))
      {u₀ : Fin m → ℝ | Filter.Tendsto (fun t : ℝ ↦ TauCeti.flowOfLipschitz F hLip t u₀)
        Filter.atTop (𝓝 p)} = 0 := by
  obtain ⟨hp0, z, hz, hz_re⟩ := (isStronglyUnstableCritPt_iff F p).mp hunstab
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  let Φ_pi := TauCeti.flowOfLipschitz F hLip
  let F_e : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun x ↦ e.symm (F (e x))
  have hF_e_cd : ContDiff ℝ 1 F_e := e.symm.contDiff.comp (hF_cd.comp e.contDiff)
  have hF_e_p : F_e (e.symm p) = 0 := by simp [F_e, hp0]
  have hfd_F_e : fderiv ℝ F_e (e.symm p) =
      (e.symm : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m)).comp
        ((fderiv ℝ F p).comp (e : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ))) := by
    have h0 : HasFDerivAt F (fderiv ℝ F p) (e (e.symm p)) := by
      rw [e.apply_symm_apply]
      exact (hF_cd.differentiable one_ne_zero p).hasFDerivAt
    have h1 := h0.comp (e.symm p) e.hasFDerivAt
    exact (e.symm.hasFDerivAt.comp (e.symm p) h1).fderiv
  have hchar_e :
      ((fderiv ℝ F_e (e.symm p) : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
        EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).charpoly =
        ((fderiv ℝ F p : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
          (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).charpoly := by
    rw [hfd_F_e]
    have hconj : (((e.symm : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m)).comp
          ((fderiv ℝ F p).comp (e : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ))) :
          EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
          EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) =
        e.symm.toLinearEquiv.conj
          ((fderiv ℝ F p : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
            (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) := by
      ext v i
      rfl
    rw [hconj, LinearEquiv.charpoly_conj]
  let φ_e : Flow ℝ (EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun t x ↦ e.symm (Φ_pi t (e x))
      cont' := e.symm.continuous.comp
        (Φ_pi.continuous continuous_fst (e.continuous.comp continuous_snd))
      map_add' := fun t s x ↦ by
        change e.symm (Φ_pi (t + s) (e x)) = e.symm (Φ_pi t (e (e.symm (Φ_pi s (e x)))))
        rw [e.apply_symm_apply, Φ_pi.map_add]
      map_zero' := fun x ↦ by
        change e.symm (Φ_pi 0 (e x)) = x
        rw [Φ_pi.map_zero_apply, e.symm_apply_apply] }
  have hφ_e_flow : Dynamics.IsFlowOf φ_e F_e := fun x t ↦ by
    have hpi := TauCeti.hasDerivAt_flowOfLipschitz hLip (e x) t
    exact e.symm.hasFDerivAt.comp_hasDerivAt t hpi
  have hφ_e_diff : ∀ t : ℝ, Differentiable ℝ (φ_e t) := fun t ↦
    e.symm.differentiable.comp
      ((TauCeti.differentiable_flowOfLipschitz_apply hLip hF_cd t).comp e.differentiable)
  have hvol_e : (volume : Measure (EuclideanSpace ℝ (Fin m)))
      {x : EuclideanSpace ℝ (Fin m) |
        Filter.Tendsto (fun t : ℝ ↦ φ_e t x) Filter.atTop (𝓝 (e.symm p))} = 0 :=
    Dynamics.volume_tendsto_eq_zero_of_isFlowOf hφ_e_flow hφ_e_diff hF_e_cd hF_e_p
      ⟨z, by rw [hchar_e]; exact hz, hz_re⟩
  have hmp : MeasurePreserving (e : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin m)
  have hpre : (e : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ)) ⁻¹'
      {u₀ : Fin m → ℝ | Filter.Tendsto (fun t : ℝ ↦ Φ_pi t u₀) Filter.atTop (𝓝 p)} =
      {x : EuclideanSpace ℝ (Fin m) |
        Filter.Tendsto (fun t : ℝ ↦ φ_e t x) Filter.atTop (𝓝 (e.symm p))} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, φ_e]
    constructor
    · intro hx
      simpa only [Function.comp_def] using (e.symm.continuous.tendsto p).comp hx
    · intro hx
      have hcomp := (e.continuous.tendsto (e.symm p)).comp hx
      simpa only [Function.comp_def, e.apply_symm_apply] using hcomp
  rw [← hmp.measure_preimage_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding, hpre]
  exact hvol_e

/-- Any global ODE solution `IsSeqGradSolution E Z φ` equals `TauCeti.flowOfLipschitz` when
`seqGradField E Z` is globally Lipschitz. -/
theorem flow_eq_of_isSeqGradSolution {n : ℕ} {E Z : Fin n → (Fin n → ℝ) → ℝ}
    {K : ℝ≥0} (hLip : LipschitzWith K (seqGradField E Z))
    {φ : ℝ → Fin n → ℝ} (hφ : IsSeqGradSolution E Z φ) (t : ℝ) :
    φ t = TauCeti.flowOfLipschitz (seqGradField E Z) hLip t (φ 0) :=
  TauCeti.eq_flowOfLipschitz hLip
    (fun s ↦ hasDerivAt_pi.mpr ((isSeqGradSolution_iff E Z φ).mp hφ s)) t

/-- Any forward ODE solution `IsSeqGradForwardSolution E Z φ` on `[0, ∞)` equals
`TauCeti.flowOfLipschitz` for `0 ≤ t` when `seqGradField E Z` is globally Lipschitz. -/
theorem flow_eq_of_isSeqGradForwardSolution {n : ℕ} {E Z : Fin n → (Fin n → ℝ) → ℝ}
    {K : ℝ≥0} (hLip : LipschitzWith K (seqGradField E Z))
    {φ : ℝ → Fin n → ℝ} (hφ : IsSeqGradForwardSolution E Z φ) {t : ℝ} (ht : 0 ≤ t) :
    φ t = TauCeti.flowOfLipschitz (seqGradField E Z) hLip t (φ 0) := by
  have hcurve : IsIntegralCurveOn φ (fun _ y ↦ seqGradField E Z y) (Ici 0) := by
    intro s hs
    exact hasDerivWithinAt_pi.mpr ((isSeqGradForwardSolution_iff E Z φ).mp hφ s hs)
  have hsub : uIcc 0 t ⊆ Ici 0 := by
    rw [uIcc_of_le ht]
    exact Icc_subset_Ici_self
  exact TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hLip hcurve hsub

end PrefixProperties

end Papers.arxiv_2411_04990
