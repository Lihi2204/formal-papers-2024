module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thalia D. Jeffres, Leonardo Solanilla,
   "Gauss Curvature Flow on Surfaces of Revolution -- The Noncompact Case", arXiv:2401.02768v1,
   https://arxiv.org/abs/2401.02768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.UniformLimitsDeriv

/-!
# Parabolic Arzela-Ascoli Exhaustion

Provides the compact-box subsequence extraction and Cantor diagonal domain-exhaustion machinery
for constructing global solutions of the Gauss curvature flow equation from compact finite-interval
smooth approximations in Jeffres & Solanilla (`arXiv:2401.02768`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. `exhaustionBox T_box N`: the expanding space-time box `[-(N + 1), N + 1] × [0, T_box N]`.
2. `parabolic_diagonal_exhaustion`: given a sequence `u : ℕ → ℝ → ℝ → ℝ` satisfying uniform
   `C^2` and parabolic `α`-Hölder estimates on `exhaustionBox T_box N` for `k ≥ N`, extracts a
   diagonal subsequence `(u (φ k))` converging uniformly on every box together with `∂_x u`,
   `∂_{xx} u`, and `∂_t u`, passing spatial derivatives and time differentiability to `(U, Ut)`.
3. `continuousOn_univ_Icc_of_exhaustionBox`: promotes box continuity to `ℝ × [0, T]`.

## Source correspondence

* Sections 2, 5, 6 (`main.tex` L60–74, L329–336, L465–474): passage to a global `C^{2,α}` limit
  via Schauder estimates and Arzelà–Ascoli exhaustion.
-/

public section

namespace Papers.arxiv_2401_02768

noncomputable section

open Filter Function Metric Set Topology
open TauCeti (ParabolicSpaceTime)
open scoped ContDiff NNReal BoundedContinuousFunction

/-! ### 1. Compact Box Subsequence Extraction and Diagonalization -/

/-- Closed space-time box `[-(N + 1), N + 1] × [0, T_N]`. -/
def exhaustionBox (T_box : ℕ → ℝ) (N : ℕ) : Set (ℝ × ℝ) :=
  Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1) ×ˢ Set.Icc 0 (T_box N)

theorem exhaustionBox_def (T_box : ℕ → ℝ) (N : ℕ) :
    exhaustionBox T_box N =
      Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1) ×ˢ Set.Icc 0 (T_box N) := by
  rfl

@[simp]
theorem mem_exhaustionBox {T_box : ℕ → ℝ} {N : ℕ} {p : ℝ × ℝ} :
    p ∈ exhaustionBox T_box N ↔
      p.1 ∈ Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1) ∧ p.2 ∈ Set.Icc 0 (T_box N) :=
  Iff.rfl

private abbrev Jet4 : Type := ℝ × ℝ × ℝ × ℝ

private def jet4Of (u : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : Jet4 :=
  (u p.1 p.2, deriv (fun y ↦ u y p.2) p.1,
    deriv (deriv (fun y ↦ u y p.2)) p.1, deriv (u p.1) p.2)

private lemma c21_jet4_continuousOn {K : Set (ℝ × ℝ)} {u : ℝ → ℝ → ℝ}
    (hcd : ∀ z ∈ K, ContDiffAt ℝ 3 (Function.uncurry u) z) :
    ContinuousOn (jet4Of u) K := by
  intro p hp
  have hu := hcd p hp
  have hev_x : (fun q : ℝ × ℝ ↦ deriv (fun y ↦ u y q.2) q.1) =ᶠ[𝓝 p]
      fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q (1, 0) := by
    filter_upwards [hu.eventually (by simp)] with q hq
    exact (TauCeti.hasDerivAt_slice_left (u := Function.uncurry u) (s := q.1) (b := q.2)
      (hq.differentiableAt (by norm_num))).deriv
  have hev_t : (fun q : ℝ × ℝ ↦ deriv (u q.1) q.2) =ᶠ[𝓝 p]
      fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q (0, 1) := by
    filter_upwards [hu.eventually (by simp)] with q hq
    have hd := (hq.differentiableAt (by norm_num)).hasFDerivAt
    have hc := hd.comp_hasDerivAt q.2
      (HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id q.2))
    exact hc.deriv
  have hev_xx : (fun q : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y q.2)) q.1) =ᶠ[𝓝 p]
      fun q : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (Function.uncurry u)) q (1, 0) (1, 0) := by
    filter_upwards [hev_x.eventually_nhds, hu.eventually (by simp)] with q hqx hq
    have hslice : (fun y : ℝ ↦ deriv (fun z ↦ u z q.2) y) =ᶠ[𝓝 q.1]
        fun y : ℝ ↦ fderiv ℝ (Function.uncurry u) (y, q.2) (1, 0) :=
      (continuousAt_id.prodMk continuousAt_const).eventually hqx
    have hd_fd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) q :=
      (hq.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
    rw [hslice.deriv_eq, (TauCeti.hasDerivAt_fderiv_apply_fst hd_fd (1, 0)).deriv]
  have hc_u : ContinuousAt (fun q : ℝ × ℝ ↦ u q.1 q.2) p := hu.continuousAt
  have hfd_cd : ContDiffAt ℝ 2 (fderiv ℝ (Function.uncurry u)) p :=
    hu.fderiv_right (m := 2) (by norm_num)
  have hc_x : ContinuousAt (fun q : ℝ × ℝ ↦ deriv (fun y ↦ u y q.2) q.1) p :=
    (hfd_cd.continuousAt.clm_apply continuousAt_const).congr hev_x.symm
  have hc_t : ContinuousAt (fun q : ℝ × ℝ ↦ deriv (u q.1) q.2) p :=
    (hfd_cd.continuousAt.clm_apply continuousAt_const).congr hev_t.symm
  have hfd2_cd : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (Function.uncurry u))) p :=
    hfd_cd.fderiv_right (m := 1) (by norm_num)
  have hc_xx : ContinuousAt (fun q : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y q.2)) q.1) p :=
    ((hfd2_cd.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const).congr
      hev_xx.symm
  exact (hc_u.prodMk (hc_x.prodMk (hc_xx.prodMk hc_t))).continuousWithinAt

private def mkBoxJet4Bcf {T_box : ℕ → ℝ} {N : ℕ} {u : ℝ → ℝ → ℝ}
    {M₀ M₁ M₂ M_t : ℝ}
    (hcd : ∀ z ∈ exhaustionBox T_box N, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hbd : ∀ p ∈ exhaustionBox T_box N,
      |u p.1 p.2| ≤ M₀ ∧ |deriv (fun y ↦ u y p.2) p.1| ≤ M₁ ∧
      |deriv (deriv (fun y ↦ u y p.2)) p.1| ≤ M₂ ∧ |deriv (u p.1) p.2| ≤ M_t) :
    exhaustionBox T_box N →ᵇ Jet4 :=
  BoundedContinuousFunction.mkOfBound
    ⟨(exhaustionBox T_box N).domRestrict (jet4Of u),
      continuousOn_iff_continuous_domRestrict.mp (c21_jet4_continuousOn hcd)⟩
    (2 * max (max M₀ M₁) (max M₂ M_t))
    (fun x y ↦ by
      have hnorm : ∀ p : exhaustionBox T_box N,
          ‖jet4Of u p.1‖ ≤ max (max M₀ M₁) (max M₂ M_t) := fun p ↦ by
        obtain ⟨h0, h1, h2, ht⟩ := hbd p.1 p.2
        simp only [jet4Of, Prod.norm_mk, Real.norm_eq_abs]
        exact max_le (le_max_of_le_left (le_max_of_le_left h0))
          (max_le (le_max_of_le_left (le_max_of_le_right h1))
            (max_le (le_max_of_le_right (le_max_of_le_left h2))
              (le_max_of_le_right (le_max_of_le_right ht))))
      dsimp only [ContinuousMap.coe_mk]
      rw [Set.domRestrict_apply, Set.domRestrict_apply]
      exact (dist_le_norm_add_norm _ _).trans (by linarith [hnorm x, hnorm y]))

private lemma equicontinuous_of_parabolicHolder {ι : Type*} {K : Set (ℝ × ℝ)} {α : ℝ≥0}
    (hα : 0 < α) {C : ℝ} {f : ι → K → Jet4}
    (hhold : ∀ i (p₁ p₂ : K),
      dist (f i p₁) (f i p₂) ≤
        C * dist (ParabolicSpaceTime.ofCoords p₁.1.1 p₁.1.2)
              (ParabolicSpaceTime.ofCoords p₂.1.1 p₂.1.2) ^ (α : ℝ)) :
    Equicontinuous (fun i (p : K) ↦ f i p) := by
  let b : ℝ → ℝ := fun r ↦ max C 0 * (max r 0 + Real.sqrt (max r 0)) ^ (α : ℝ)
  have hb_lim : Tendsto b (𝓝 0) (𝓝 0) := by
    have hmax : Tendsto (fun r : ℝ ↦ max r 0) (𝓝 0) (𝓝 0) :=
      (continuous_id.max continuous_const).tendsto' 0 0 (max_self 0)
    have hsum : Tendsto (fun r : ℝ ↦ max r 0 + Real.sqrt (max r 0)) (𝓝 0) (𝓝 0) := by
      simpa using hmax.add (Real.continuous_sqrt.continuousAt.tendsto.comp hmax)
    have hrpow : Tendsto (fun y : ℝ ↦ y ^ (α : ℝ)) (𝓝 0) (𝓝 0) := by
      have h1 := (Real.continuousAt_rpow_const (0 : ℝ) (α : ℝ) (Or.inr α.coe_nonneg)).tendsto
      rwa [Real.zero_rpow (by exact_mod_cast hα.ne')] at h1
    simpa [b] using tendsto_const_nhds.mul (hrpow.comp hsum)
  refine Metric.equicontinuous_of_continuity_modulus b hb_lim (fun i p ↦ f i p) fun x y i ↦ ?_
  have hx_dist : |x.1.1 - y.1.1| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact (le_max_left (dist x.1.1 y.1.1) (dist x.1.2 y.1.2)).trans_eq (Prod.dist_eq).symm
  have ht_dist : |x.1.2 - y.1.2| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact (le_max_right (dist x.1.1 y.1.1) (dist x.1.2 y.1.2)).trans_eq (Prod.dist_eq).symm
  have hd_le : dist (ParabolicSpaceTime.ofCoords x.1.1 x.1.2)
      (ParabolicSpaceTime.ofCoords y.1.1 y.1.2) ≤
      max (dist x y) 0 + Real.sqrt (max (dist x y) 0) := by
    rw [ParabolicSpaceTime.dist_ofCoords, Real.dist_eq]
    exact add_le_add (hx_dist.trans (le_max_left _ _))
      (Real.sqrt_le_sqrt (ht_dist.trans (le_max_left _ _)))
  have hpow_le : dist (ParabolicSpaceTime.ofCoords x.1.1 x.1.2)
      (ParabolicSpaceTime.ofCoords y.1.1 y.1.2) ^ (α : ℝ) ≤
      (max (dist x y) 0 + Real.sqrt (max (dist x y) 0)) ^ (α : ℝ) :=
    Real.rpow_le_rpow dist_nonneg hd_le α.coe_nonneg
  have hp_nn : 0 ≤ dist (ParabolicSpaceTime.ofCoords x.1.1 x.1.2)
      (ParabolicSpaceTime.ofCoords y.1.1 y.1.2) ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
  exact (hhold i x y).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hp_nn).trans
    (mul_le_mul_of_nonneg_left hpow_le (le_max_right _ _)))

private lemma extract_subseq_on_box {K : Set (ℝ × ℝ)} (hK : IsCompact K) {α : ℝ≥0} (hα : 0 < α)
    {u : ℕ → ℝ → ℝ → ℝ} (N : ℕ) {M₀ M₁ M₂ M_t C_hol : ℝ}
    (boxBcf : ℕ → K →ᵇ Jet4)
    (hbox_apply : ∀ k ≥ N, ∀ p : K, boxBcf k p = jet4Of (u k) p.1)
    (hbd : ∀ k ≥ N,
      (∀ p ∈ K,
        |u k p.1 p.2| ≤ M₀ ∧ |deriv (fun y ↦ u k y p.2) p.1| ≤ M₁ ∧
        |deriv (deriv (fun y ↦ u k y p.2)) p.1| ≤ M₂ ∧ |deriv (u k p.1) p.2| ≤ M_t) ∧
      (∀ p₁ ∈ K, ∀ p₂ ∈ K,
        let d := dist (ParabolicSpaceTime.ofCoords p₁.1 p₁.2)
          (ParabolicSpaceTime.ofCoords p₂.1 p₂.2)
        |u k p₁.1 p₁.2 - u k p₂.1 p₂.2| ≤ C_hol * d ^ (α : ℝ) ∧
        |deriv (fun y ↦ u k y p₁.2) p₁.1 - deriv (fun y ↦ u k y p₂.2) p₂.1| ≤
          C_hol * d ^ (α : ℝ) ∧
        |deriv (deriv (fun y ↦ u k y p₁.2)) p₁.1 - deriv (deriv (fun y ↦ u k y p₂.2)) p₂.1| ≤
          C_hol * d ^ (α : ℝ) ∧
        |deriv (u k p₁.1) p₁.2 - deriv (u k p₂.1) p₂.2| ≤ C_hol * d ^ (α : ℝ)))
    {s : ℕ → ℕ} (hs : StrictMono s) :
    ∃ (τ : ℕ → ℕ) (L : K →ᵇ Jet4),
      StrictMono τ ∧
      Tendsto (fun j ↦ boxBcf (s (τ j + N))) atTop (𝓝 L) := by
  have hk_ge : ∀ j, N ≤ s (j + N) := fun j ↦
    le_trans (Nat.le_add_left N j) (hs.id_le (j + N))
  let F : ℕ → K →ᵇ Jet4 := fun j ↦ boxBcf (s (j + N))
  let tgt : Set Jet4 :=
    Set.Icc (-M₀) M₀ ×ˢ Set.Icc (-M₁) M₁ ×ˢ Set.Icc (-M₂) M₂ ×ˢ Set.Icc (-M_t) M_t
  have htgt_comp : IsCompact tgt :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hin : ∀ f ∈ Set.range F, ∀ p : K, f p ∈ tgt := by
    rintro f ⟨j, rfl⟩ p
    rw [show F j p = jet4Of (u (s (j + N))) p.1 from hbox_apply _ (hk_ge j) p]
    obtain ⟨h0, h1, h2, ht⟩ := (hbd (s (j + N)) (hk_ge j)).1 p.1 p.2
    exact ⟨abs_le.mp h0, abs_le.mp h1, abs_le.mp h2, abs_le.mp ht⟩
  have hequi : Equicontinuous ((↑) : Set.range F → K → Jet4) := by
    refine equicontinuous_of_parabolicHolder hα (C := C_hol)
      (f := ((↑) : Set.range F → K → Jet4)) ?_
    rintro ⟨g, j, rfl⟩ p₁ p₂
    change dist (F j p₁) (F j p₂) ≤ _
    rw [show F j p₁ = jet4Of (u (s (j + N))) p₁.1 from hbox_apply _ (hk_ge j) p₁,
      show F j p₂ = jet4Of (u (s (j + N))) p₂.1 from hbox_apply _ (hk_ge j) p₂]
    obtain ⟨h0, h1, h2, ht⟩ := (hbd (s (j + N)) (hk_ge j)).2 p₁.1 p₁.2 p₂.1 p₂.2
    simp only [jet4Of, Prod.dist_eq, Real.dist_eq]
    exact max_le h0 (max_le h1 (max_le h2 ht))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcomp := BoundedContinuousFunction.arzela_ascoli tgt htgt_comp (Set.range F)
    (fun f p hf ↦ hin f hf p) hequi
  obtain ⟨L, _, τ, hτ_mono, hτ_lim⟩ :=
    hcomp.isSeqCompact (fun n ↦ subset_closure (Set.mem_range_self n))
  exact ⟨τ, L, hτ_mono, hτ_lim⟩

private lemma tendstoUniformlyOn_of_bcf_tendsto {K : Set (ℝ × ℝ)} {β : Type*}
    [MetricSpace β] {F : ℕ → K →ᵇ β} {L : K →ᵇ β}
    (hlim : Tendsto F atTop (𝓝 L)) {g : ℝ × ℝ → β}
    (hg : ∀ p : K, L p = g p.1) (f : ℕ → ℝ × ℝ → β)
    (hf : ∀ᶠ k in atTop, ∀ p : K, F k p = f k p.1) :
    TendstoUniformlyOn f g atTop K := by
  have hunif := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hf
  have hmet := (Metric.tendstoUniformly_iff.mp hunif) ε hε
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp hmet
  refine eventually_atTop.mpr ⟨max k₀ k₁, fun k hk p hp ↦ ?_⟩
  let q : K := ⟨p, hp⟩
  rw [← hg q, ← hk₀ k (le_trans (le_max_left _ _) hk) q]
  exact hk₁ k (le_trans (le_max_right _ _) hk) q

/-- **Parabolic Arzelà–Ascoli Diagonal Exhaustion**:
Given a sequence `u : ℕ → ℝ → ℝ → ℝ` that on every box `exhaustionBox T_box N` (for `k ≥ N`) is
`C^3` with uniform `(M₀, M₁, M₂, M_t)` and parabolic `α`-Hölder bounds, extracts a strictly
increasing subsequence `φ : ℕ → ℕ` and limit functions `U, Ut : ℝ → ℝ → ℝ` such that `u (φ k)`,
`∂_x u (φ k)`, `∂_{xx} u (φ k)`, and `∂_t u (φ k)` converge pointwise on every box to
`U`, `∂_x U`, `∂_{xx} U`, and `Ut`, preserving spatial and time derivatives. -/
theorem parabolic_diagonal_exhaustion {T_box : ℕ → ℝ} (hT_pos : ∀ N, 0 < T_box N)
    (hT_mono : Monotone T_box) {α : ℝ≥0} (hα₀ : 0 < α) {u : ℕ → ℝ → ℝ → ℝ}
    (hboxes : ∀ N : ℕ, ∃ M₀ M₁ M₂ M_t C_hol : ℝ, ∀ k ≥ N,
      (∀ z ∈ exhaustionBox T_box N, ContDiffAt ℝ 3 (Function.uncurry (u k)) z) ∧
      (∀ p ∈ exhaustionBox T_box N,
        |u k p.1 p.2| ≤ M₀ ∧ |deriv (fun y ↦ u k y p.2) p.1| ≤ M₁ ∧
        |deriv (deriv (fun y ↦ u k y p.2)) p.1| ≤ M₂ ∧ |deriv (u k p.1) p.2| ≤ M_t) ∧
      (∀ p₁ ∈ exhaustionBox T_box N, ∀ p₂ ∈ exhaustionBox T_box N,
        let d := dist (ParabolicSpaceTime.ofCoords p₁.1 p₁.2)
          (ParabolicSpaceTime.ofCoords p₂.1 p₂.2)
        |u k p₁.1 p₁.2 - u k p₂.1 p₂.2| ≤ C_hol * d ^ (α : ℝ) ∧
        |deriv (fun y ↦ u k y p₁.2) p₁.1 - deriv (fun y ↦ u k y p₂.2) p₂.1| ≤
          C_hol * d ^ (α : ℝ) ∧
        |deriv (deriv (fun y ↦ u k y p₁.2)) p₁.1 - deriv (deriv (fun y ↦ u k y p₂.2)) p₂.1| ≤
          C_hol * d ^ (α : ℝ) ∧
        |deriv (u k p₁.1) p₁.2 - deriv (u k p₂.1) p₂.2| ≤ C_hol * d ^ (α : ℝ))) :
    ∃ (φ : ℕ → ℕ) (U Ut : ℝ → ℝ → ℝ),
      StrictMono φ ∧
      (∀ N x t, (x, t) ∈ exhaustionBox T_box N →
        Tendsto (fun k ↦ u (φ k) x t) atTop (𝓝 (U x t)) ∧
        Tendsto (fun k ↦ deriv (fun y ↦ u (φ k) y t) x) atTop
          (𝓝 (deriv (fun y ↦ U y t) x)) ∧
        Tendsto (fun k ↦ deriv (deriv (fun y ↦ u (φ k) y t)) x) atTop
          (𝓝 (deriv (deriv (fun y ↦ U y t)) x)) ∧
        Tendsto (fun k ↦ deriv (u (φ k) x) t) atTop (𝓝 (Ut x t))) ∧
      (∀ N, ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2) (exhaustionBox T_box N) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ U y p.2) p.1) (exhaustionBox T_box N) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ U y p.2)) p.1)
          (exhaustionBox T_box N) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ Ut p.1 p.2) (exhaustionBox T_box N)) ∧
      (∀ x (t : ℝ), (∃ N, t ∈ Set.Icc 0 (T_box N)) →
        HasDerivAt (fun y ↦ U y t) (deriv (fun y ↦ U y t) x) x ∧
        HasDerivAt (fun y ↦ deriv (fun z ↦ U z t) y)
          (deriv (deriv (fun z ↦ U z t)) x) x) ∧
      (∀ (T : ℝ) (hT : 0 < T), (∃ N, T ≤ T_box N) → ∀ x (t : Set.Icc 0 T),
        HasDerivWithinAt (fun s ↦ U x (Set.projIcc 0 T hT.le s)) (Ut x t) (Set.Icc 0 T) t) ∧
      (∀ x t, 0 < t → (∃ N, t < T_box N) →
        HasDerivAt (U x) (Ut x t) t ∧ deriv (U x) t = Ut x t) := by
  classical
  let M₀ : ℕ → ℝ := fun N ↦ (hboxes N).choose
  let M₁ : ℕ → ℝ := fun N ↦ (hboxes N).choose_spec.choose
  let M₂ : ℕ → ℝ := fun N ↦ (hboxes N).choose_spec.choose_spec.choose
  let M_t : ℕ → ℝ := fun N ↦ (hboxes N).choose_spec.choose_spec.choose_spec.choose
  let C_h : ℕ → ℝ := fun N ↦ (hboxes N).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec : ∀ N k, k ≥ N → _ := fun N k hk ↦
    (hboxes N).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec k hk
  let boxBcf : ∀ N : ℕ, ℕ → exhaustionBox T_box N →ᵇ Jet4 := fun N k ↦
    if hk : k ≥ N then mkBoxJet4Bcf (hspec N k hk).1 (hspec N k hk).2.1 else 0
  have hbox_apply : ∀ N k, k ≥ N → ∀ p : exhaustionBox T_box N,
      boxBcf N k p = jet4Of (u k) p.1 := fun N k hk p ↦ by
    simp only [boxBcf, hk, ↓reduceDIte, mkBoxJet4Bcf]
    rw [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, Set.domRestrict_apply]
  have hbox_bd : ∀ N k, k ≥ N →
      (∀ p ∈ exhaustionBox T_box N,
        |u k p.1 p.2| ≤ M₀ N ∧ |deriv (fun y ↦ u k y p.2) p.1| ≤ M₁ N ∧
        |deriv (deriv (fun y ↦ u k y p.2)) p.1| ≤ M₂ N ∧ |deriv (u k p.1) p.2| ≤ M_t N) ∧
      (∀ p₁ ∈ exhaustionBox T_box N, ∀ p₂ ∈ exhaustionBox T_box N,
        let d := dist (ParabolicSpaceTime.ofCoords p₁.1 p₁.2)
          (ParabolicSpaceTime.ofCoords p₂.1 p₂.2)
        |u k p₁.1 p₁.2 - u k p₂.1 p₂.2| ≤ C_h N * d ^ (α : ℝ) ∧
        |deriv (fun y ↦ u k y p₁.2) p₁.1 - deriv (fun y ↦ u k y p₂.2) p₂.1| ≤
          C_h N * d ^ (α : ℝ) ∧
        |deriv (deriv (fun y ↦ u k y p₁.2)) p₁.1 -
          deriv (deriv (fun y ↦ u k y p₂.2)) p₂.1| ≤ C_h N * d ^ (α : ℝ) ∧
        |deriv (u k p₁.1) p₁.2 - deriv (u k p₂.1) p₂.2| ≤ C_h N * d ^ (α : ℝ)) :=
    fun N k hk ↦ (hspec N k hk).2
  let stepEx (N : ℕ) (s : ℕ → ℕ) (hs : StrictMono s) :=
    extract_subseq_on_box (isCompact_Icc.prod isCompact_Icc) hα₀ N
      (boxBcf N) (hbox_apply N) (hbox_bd N) hs
  let nextFn (N : ℕ) (s : ℕ → ℕ) : ℕ → ℕ :=
    if hs : StrictMono s then
      let τ := (stepEx N s hs).choose
      fun j ↦ s (τ j + N)
    else s
  let seq : ℕ → ℕ → ℕ := Nat.rec id nextFn
  have hseq_mono : ∀ N, StrictMono (seq N) := by
    intro N
    induction N with
    | zero => exact strictMono_id
    | succ N ih =>
      change StrictMono (nextFn N (seq N))
      simp only [nextFn, ih, ↓reduceDIte]
      let τ := (stepEx N (seq N) ih).choose
      have hτ : StrictMono τ := (stepEx N (seq N) ih).choose_spec.choose_spec.1
      exact ih.comp (strictMono_nat_of_lt_succ fun j ↦ by
        have h1 : τ j < τ (j + 1) := hτ (Nat.lt_succ_self j)
        change τ j + N < τ (j + 1) + N
        omega)
  have hseq_lim : ∀ N, ∃ L : exhaustionBox T_box N →ᵇ Jet4,
      Tendsto (fun j ↦ boxBcf N (seq (N + 1) j)) atTop (𝓝 L) := by
    intro N
    let L := (stepEx N (seq N) (hseq_mono N)).choose_spec.choose
    refine ⟨L, ?_⟩
    have hlim := (stepEx N (seq N) (hseq_mono N)).choose_spec.choose_spec.2
    have heq : (fun j ↦ seq (N + 1) j) =
        fun j ↦ seq N ((stepEx N (seq N) (hseq_mono N)).choose j + N) := by
      ext j
      change nextFn N (seq N) j = _
      simp only [nextFn, hseq_mono N, ↓reduceDIte]
    simp_rw [congrFun heq]
    exact hlim
  have hseq_shift : ∀ N d k, ∃ j ≥ k, seq (N + d) k = seq N j := by
    intro N d
    induction d with
    | zero => intro k; exact ⟨k, le_rfl, rfl⟩
    | succ d ih =>
      intro k
      have hstep_eq : seq (N + d + 1) k =
          seq (N + d) ((stepEx (N + d) (seq (N + d)) (hseq_mono (N + d))).choose k + (N + d)) := by
        change nextFn (N + d) (seq (N + d)) k = _
        simp only [nextFn, hseq_mono (N + d), ↓reduceDIte]
      let τ := (stepEx (N + d) (seq (N + d)) (hseq_mono (N + d))).choose
      have hτ : StrictMono τ :=
        (stepEx (N + d) (seq (N + d)) (hseq_mono (N + d))).choose_spec.choose_spec.1
      have h1 : k ≤ τ k := hτ.id_le k
      have hge : k ≤ τ k + (N + d) := by omega
      obtain ⟨j, hj_ge, hj_eq⟩ := ih (τ k + (N + d))
      exact ⟨j, hge.trans hj_ge, hstep_eq.trans hj_eq⟩
  have hseq_shift_le : ∀ N M k, N ≤ M → ∃ j ≥ k, seq M k = seq N j := by
    intro N M k hNM
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
    exact hseq_shift N d k
  let φ : ℕ → ℕ := fun k ↦ seq k k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hstep_eq : φ (k + 1) =
        seq k ((stepEx k (seq k) (hseq_mono k)).choose (k + 1) + k) := by
      dsimp only [φ]
      change nextFn k (seq k) (k + 1) = _
      simp only [nextFn, hseq_mono k, ↓reduceDIte]
    let τ := (stepEx k (seq k) (hseq_mono k)).choose
    have hτ : StrictMono τ := (stepEx k (seq k) (hseq_mono k)).choose_spec.choose_spec.1
    have h1 : k + 1 ≤ τ (k + 1) := hτ.id_le (k + 1)
    have hlt : k < τ (k + 1) + k := by omega
    rw [hstep_eq]
    exact hseq_mono k hlt
  have hφ_lim : ∀ N, ∃ L : exhaustionBox T_box N →ᵇ Jet4,
      Tendsto (fun k ↦ boxBcf N (φ k)) atTop (𝓝 L) := by
    intro N
    obtain ⟨L, hL⟩ := hseq_lim N
    refine ⟨L, ?_⟩
    let jfn : ℕ → ℕ := fun k ↦ if hk : N + 1 ≤ k then
      (hseq_shift_le (N + 1) k k hk).choose else 0
    have hj_atTop : Tendsto jfn atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      refine eventually_atTop.mpr ⟨max b (N + 1), fun k hk ↦ ?_⟩
      have hk1 : N + 1 ≤ k := le_trans (le_max_right _ _) hk
      simp only [jfn, hk1, ↓reduceDIte]
      have hge := (hseq_shift_le (N + 1) k k hk1).choose_spec.1
      exact (le_max_left b (N + 1)).trans (hk.trans hge)
    have hev : ∀ᶠ k in atTop, boxBcf N (φ k) = boxBcf N (seq (N + 1) (jfn k)) := by
      refine eventually_atTop.mpr ⟨N + 1, fun k hk ↦ ?_⟩
      simp only [jfn, φ, hk, ↓reduceDIte]
      exact congrArg (boxBcf N) (hseq_shift_le (N + 1) k k hk).choose_spec.2
    exact (hL.comp hj_atTop).congr' (hev.mono fun k hk ↦ hk.symm)
  let L_lim : ∀ N, exhaustionBox T_box N →ᵇ Jet4 := fun N ↦ (hφ_lim N).choose
  have hL_tend : ∀ N, Tendsto (fun k ↦ boxBcf N (φ k)) atTop (𝓝 (L_lim N)) :=
    fun N ↦ (hφ_lim N).choose_spec
  let U : ℝ → ℝ → ℝ := fun x t ↦ limUnder atTop (fun k ↦ u (φ k) x t)
  let Ux_fn : ℝ → ℝ → ℝ := fun x t ↦ limUnder atTop (fun k ↦ deriv (fun y ↦ u (φ k) y t) x)
  let Uxx_fn : ℝ → ℝ → ℝ := fun x t ↦
    limUnder atTop (fun k ↦ deriv (deriv (fun y ↦ u (φ k) y t)) x)
  let Ut : ℝ → ℝ → ℝ := fun x t ↦ limUnder atTop (fun k ↦ deriv (u (φ k) x) t)
  have hpt_tend : ∀ N x t (hp : (x, t) ∈ exhaustionBox T_box N),
      Tendsto (fun k ↦ u (φ k) x t) atTop (𝓝 (L_lim N ⟨(x, t), hp⟩).1) ∧
      Tendsto (fun k ↦ deriv (fun y ↦ u (φ k) y t) x) atTop
        (𝓝 (L_lim N ⟨(x, t), hp⟩).2.1) ∧
      Tendsto (fun k ↦ deriv (deriv (fun y ↦ u (φ k) y t)) x) atTop
        (𝓝 (L_lim N ⟨(x, t), hp⟩).2.2.1) ∧
      Tendsto (fun k ↦ deriv (u (φ k) x) t) atTop (𝓝 (L_lim N ⟨(x, t), hp⟩).2.2.2) := by
    intro N x t hp
    let p : exhaustionBox T_box N := ⟨(x, t), hp⟩
    have ht_eval : Tendsto (fun k ↦ boxBcf N (φ k) p) atTop (𝓝 (L_lim N p)) :=
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hL_tend N)).tendsto_at p
    have hev_eq : ∀ᶠ k in atTop, boxBcf N (φ k) p = jet4Of (u (φ k)) (x, t) := by
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      exact hbox_apply N (φ k) (hk.trans (hφ_mono.id_le k)) p
    have ht_jet : Tendsto (fun k ↦ jet4Of (u (φ k)) (x, t)) atTop (𝓝 (L_lim N p)) :=
      ht_eval.congr' hev_eq
    have h1 := continuousAt_fst.tendsto.comp ht_jet
    have h2 := (continuousAt_fst.comp continuousAt_snd).tendsto.comp ht_jet
    have h3 := (continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd)).tendsto.comp ht_jet
    have h4 := (continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd)).tendsto.comp ht_jet
    exact ⟨h1, h2, h3, h4⟩
  have hL_eq : ∀ N x t (hp : (x, t) ∈ exhaustionBox T_box N),
      (L_lim N ⟨(x, t), hp⟩).1 = U x t ∧
      (L_lim N ⟨(x, t), hp⟩).2.1 = Ux_fn x t ∧
      (L_lim N ⟨(x, t), hp⟩).2.2.1 = Uxx_fn x t ∧
      (L_lim N ⟨(x, t), hp⟩).2.2.2 = Ut x t := by
    intro N x t hp
    obtain ⟨h1, h2, h3, h4⟩ := hpt_tend N x t hp
    exact ⟨h1.limUnder_eq.symm, h2.limUnder_eq.symm, h3.limUnder_eq.symm, h4.limUnder_eq.symm⟩
  have hunif_jet : ∀ N,
      TendstoUniformlyOn (fun k q ↦ u (φ k) q.1 q.2) (fun q ↦ U q.1 q.2) atTop
        (exhaustionBox T_box N) ∧
      TendstoUniformlyOn (fun k q ↦ deriv (fun y ↦ u (φ k) y q.2) q.1) (fun q ↦ Ux_fn q.1 q.2)
        atTop (exhaustionBox T_box N) ∧
      TendstoUniformlyOn (fun k q ↦ deriv (deriv (fun y ↦ u (φ k) y q.2)) q.1)
        (fun q ↦ Uxx_fn q.1 q.2) atTop (exhaustionBox T_box N) ∧
      TendstoUniformlyOn (fun k q ↦ deriv (u (φ k) q.1) q.2) (fun q ↦ Ut q.1 q.2) atTop
        (exhaustionBox T_box N) := by
    intro N
    let F : ℕ → exhaustionBox T_box N →ᵇ Jet4 := fun k ↦ boxBcf N (φ k)
    have hf_ev : ∀ᶠ k in atTop, ∀ p : exhaustionBox T_box N, F k p = jet4Of (u (φ k)) p.1 :=
      eventually_atTop.mpr ⟨N, fun k hk p ↦ hbox_apply N (φ k) (hk.trans (hφ_mono.id_le k)) p⟩
    have hunif4 : TendstoUniformlyOn (fun k q ↦ jet4Of (u (φ k)) q)
        (fun q ↦ (U q.1 q.2, Ux_fn q.1 q.2, Uxx_fn q.1 q.2, Ut q.1 q.2)) atTop
        (exhaustionBox T_box N) :=
      tendstoUniformlyOn_of_bcf_tendsto (hL_tend N) (fun p ↦ by
        obtain ⟨e1, e2, e3, e4⟩ := hL_eq N p.1.1 p.1.2 p.2
        exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4)))
        (fun k q ↦ jet4Of (u (φ k)) q) hf_ev
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact uniformContinuous_fst.comp_tendstoUniformlyOn hunif4
    · exact (uniformContinuous_fst.comp uniformContinuous_snd).comp_tendstoUniformlyOn hunif4
    · exact (uniformContinuous_fst.comp
        (uniformContinuous_snd.comp uniformContinuous_snd)).comp_tendstoUniformlyOn hunif4
    · exact (uniformContinuous_snd.comp
        (uniformContinuous_snd.comp uniformContinuous_snd)).comp_tendstoUniformlyOn hunif4
  have hx_derivs : ∀ x (t : ℝ), (∃ N, t ∈ Set.Icc 0 (T_box N)) →
      HasDerivAt (fun y ↦ U y t) (Ux_fn x t) x ∧
      HasDerivAt (fun y ↦ Ux_fn y t) (Uxx_fn x t) x := by
    intro x t ⟨N₀, ht₀⟩
    let N := max N₀ (Nat.ceil |x| + 1)
    have hN₀ : N₀ ≤ N := le_max_left _ _
    have htN : t ∈ Set.Icc 0 (T_box N) := ⟨ht₀.1, ht₀.2.trans (hT_mono hN₀)⟩
    have hx_lt : |x| < (N : ℝ) + 1 := by
      have h1 : (Nat.ceil |x| : ℝ) + 1 ≤ N := by exact_mod_cast le_max_right N₀ (Nat.ceil |x| + 1)
      have h2 := Nat.le_ceil |x|
      linarith
    have hx_oo : x ∈ Set.Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1) := abs_lt.mp hx_lt
    let s : Set ℝ := Set.Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1)
    have hs_box : ∀ y ∈ s, (y, t) ∈ exhaustionBox T_box N := fun y hy ↦
      ⟨Set.Ioo_subset_Icc_self hy, htN⟩
    have hd1 : HasDerivAt (fun y ↦ U y t) (Ux_fn x t) x := by
      refine hasDerivAt_of_tendstoUniformlyOn (l := atTop)
        (f := fun k y ↦ u (φ k) y t) (f' := fun k y ↦ deriv (fun z ↦ u (φ k) z t) y)
        (g := fun y ↦ U y t) (g' := fun y ↦ Ux_fn y t)
        isOpen_Ioo ?_ ?_ ?_ hx_oo
      · exact ((hunif_jet N).2.1.comp (fun y ↦ (y, t))).mono (fun y hy ↦ hs_box y hy)
      · refine eventually_atTop.mpr ⟨N, fun k hk y hy ↦ ?_⟩
        have hcd := (hspec N (φ k) (hk.trans (hφ_mono.id_le k))).1 (y, t) (hs_box y hy)
        have hslice : ContDiffAt ℝ 3 (fun z ↦ u (φ k) z t) y :=
          hcd.comp y (contDiffAt_id.prodMk contDiffAt_const)
        exact (hslice.differentiableAt (by norm_num)).hasDerivAt
      · intro y hy
        have h := hpt_tend N y t (hs_box y hy)
        rw [(hL_eq N y t (hs_box y hy)).1] at h
        exact h.1
    have hd2 : HasDerivAt (fun y ↦ Ux_fn y t) (Uxx_fn x t) x := by
      refine hasDerivAt_of_tendstoUniformlyOn (l := atTop)
        (f := fun k y ↦ deriv (fun z ↦ u (φ k) z t) y)
        (f' := fun k y ↦ deriv (deriv (fun z ↦ u (φ k) z t)) y)
        (g := fun y ↦ Ux_fn y t) (g' := fun y ↦ Uxx_fn y t)
        isOpen_Ioo ?_ ?_ ?_ hx_oo
      · exact ((hunif_jet N).2.2.1.comp (fun y ↦ (y, t))).mono (fun y hy ↦ hs_box y hy)
      · refine eventually_atTop.mpr ⟨N, fun k hk y hy ↦ ?_⟩
        have hcd := (hspec N (φ k) (hk.trans (hφ_mono.id_le k))).1 (y, t) (hs_box y hy)
        have hslice : ContDiffAt ℝ 3 (fun z ↦ u (φ k) z t) y :=
          hcd.comp y (contDiffAt_id.prodMk contDiffAt_const)
        have hd_cd : ContDiffAt ℝ 2 (deriv (fun z ↦ u (φ k) z t)) y := by
          have hfd := (hslice.fderiv_right (m := 2) (by norm_num)).clm_apply
            (contDiffAt_const (c := (1 : ℝ)))
          refine hfd.congr_of_eventuallyEq ?_
          filter_upwards [hslice.eventually (by norm_num)] with z hz
          simp [fderiv_eq_smul_deriv]
        exact (hd_cd.differentiableAt (by norm_num)).hasDerivAt
      · intro y hy
        have h := hpt_tend N y t (hs_box y hy)
        rw [(hL_eq N y t (hs_box y hy)).2.1] at h
        exact h.2.1
    exact ⟨hd1, hd2⟩
  have hUx_eq : ∀ x (t : ℝ), (∃ N, t ∈ Set.Icc 0 (T_box N)) →
      deriv (fun y ↦ U y t) x = Ux_fn x t := fun x t ht ↦ (hx_derivs x t ht).1.deriv
  have hUxx_eq : ∀ x (t : ℝ), (∃ N, t ∈ Set.Icc 0 (T_box N)) →
      deriv (deriv (fun y ↦ U y t)) x = Uxx_fn x t := fun x t ht ↦ by
    have hev : (fun y ↦ deriv (fun z ↦ U z t) y) = fun y ↦ Ux_fn y t :=
      funext fun y ↦ hUx_eq y t ht
    rw [show deriv (fun y ↦ U y t) = fun y ↦ Ux_fn y t from hev]
    exact (hx_derivs x t ht).2.deriv
  have hcont_U : ∀ N, ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2) (exhaustionBox T_box N) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ Ux_fn p.1 p.2) (exhaustionBox T_box N) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ Uxx_fn p.1 p.2) (exhaustionBox T_box N) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ Ut p.1 p.2) (exhaustionBox T_box N) := by
    intro N
    have hcL : ContinuousOn (fun p : ℝ × ℝ ↦
        if hp : p ∈ exhaustionBox T_box N then L_lim N ⟨p, hp⟩ else (0, 0, 0, 0))
        (exhaustionBox T_box N) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (exhaustionBox T_box N).domRestrict
          (fun p : ℝ × ℝ ↦
            if hp : p ∈ exhaustionBox T_box N then L_lim N ⟨p, hp⟩ else (0, 0, 0, 0)) =
          L_lim N := by
        funext p
        simp only [Set.domRestrict_apply, p.2, ↓reduceDIte]
      rw [heq]
      exact (L_lim N).continuous
    have heq_on : Set.EqOn
        (fun p : ℝ × ℝ ↦ (U p.1 p.2, Ux_fn p.1 p.2, Uxx_fn p.1 p.2, Ut p.1 p.2))
        (fun p : ℝ × ℝ ↦
          if hp : p ∈ exhaustionBox T_box N then L_lim N ⟨p, hp⟩ else (0, 0, 0, 0))
        (exhaustionBox T_box N) := fun p hp ↦ by
      obtain ⟨e1, e2, e3, e4⟩ := hL_eq N p.1 p.2 hp
      simp only [hp, ↓reduceDIte]
      exact Prod.ext e1.symm (Prod.ext e2.symm (Prod.ext e3.symm e4.symm))
    have hc4 := hcL.congr heq_on
    exact ⟨continuous_fst.comp_continuousOn hc4,
      (continuous_fst.comp continuous_snd).comp_continuousOn hc4,
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hc4,
      (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hc4⟩
  have htime_deriv : ∀ (T : ℝ) (hT : 0 < T), (∃ N, T ≤ T_box N) → ∀ x (t : Set.Icc 0 T),
      HasDerivWithinAt (fun s ↦ U x (Set.projIcc 0 T hT.le s)) (Ut x t) (Set.Icc 0 T) t := by
    intro T hT ⟨N₀, hT_le⟩ x t
    let N := max N₀ (Nat.ceil |x| + 1)
    have hTN : T ≤ T_box N := hT_le.trans (hT_mono (le_max_left _ _))
    have hxN : |x| ≤ (N : ℝ) + 1 := by
      have h1 : (Nat.ceil |x| : ℝ) + 1 ≤ N := by exact_mod_cast le_max_right N₀ (Nat.ceil |x| + 1)
      linarith [Nat.le_ceil |x|]
    have hxs_box : ∀ s ∈ Set.Icc 0 T, (x, s) ∈ exhaustionBox T_box N := fun s hs ↦
      ⟨abs_le.mp hxN, ⟨hs.1, hs.2.trans hTN⟩⟩
    have hφ_ge : ∀ k, N ≤ φ (k + N) := fun k ↦
      le_trans (Nat.le_add_left N k) (hφ_mono.id_le (k + N))
    let g_val (k : ℕ) : Set.Icc 0 T →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun s : Set.Icc 0 T ↦ u (φ (k + N)) x s.1, by
          have hc : Continuous (fun s : Set.Icc 0 T ↦ jet4Of (u (φ (k + N))) (x, s.1)) :=
            (c21_jet4_continuousOn (hspec N (φ (k + N)) (hφ_ge k)).1).comp_continuous
              (continuous_const.prodMk continuous_subtype_val) fun s ↦ hxs_box s.1 s.2
          change Continuous (fun s : Set.Icc 0 T ↦ (jet4Of (u (φ (k + N))) (x, s.1)).1)
          exact continuous_fst.comp hc⟩
        (2 * M₀ N) (fun s₁ s₂ ↦ by
          have h1 := ((hbox_bd N (φ (k + N)) (hφ_ge k)).1 (x, s₁.1) (hxs_box s₁.1 s₁.2)).1
          have h2 := ((hbox_bd N (φ (k + N)) (hφ_ge k)).1 (x, s₂.1) (hxs_box s₂.1 s₂.2)).1
          dsimp only [ContinuousMap.coe_mk]
          rw [Real.dist_eq]
          exact (abs_sub _ _).trans (by linarith))
    let g_der (k : ℕ) : Set.Icc 0 T →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun s : Set.Icc 0 T ↦ deriv (u (φ (k + N)) x) s.1, by
          have hc : Continuous (fun s : Set.Icc 0 T ↦ jet4Of (u (φ (k + N))) (x, s.1)) :=
            (c21_jet4_continuousOn (hspec N (φ (k + N)) (hφ_ge k)).1).comp_continuous
              (continuous_const.prodMk continuous_subtype_val) fun s ↦ hxs_box s.1 s.2
          change Continuous (fun s : Set.Icc 0 T ↦
            (jet4Of (u (φ (k + N))) (x, s.1)).2.2.2)
          exact (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp hc⟩
        (2 * M_t N) (fun s₁ s₂ ↦ by
          have h1 := ((hbox_bd N (φ (k + N)) (hφ_ge k)).1 (x, s₁.1) (hxs_box s₁.1 s₁.2)).2.2.2
          have h2 := ((hbox_bd N (φ (k + N)) (hφ_ge k)).1 (x, s₂.1) (hxs_box s₂.1 s₂.2)).2.2.2
          dsimp only [ContinuousMap.coe_mk]
          rw [Real.dist_eq]
          exact (abs_sub _ _).trans (by linarith))
    let lim_val : Set.Icc 0 T →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun s : Set.Icc 0 T ↦ U x s.1,
          (hcont_U N).1.comp_continuous
            (continuous_const.prodMk continuous_subtype_val) fun s ↦ hxs_box s.1 s.2⟩
        (2 * M₀ N) (fun s₁ s₂ ↦ by
          have hbd_s : ∀ s : Set.Icc 0 T, |U x s.1| ≤ M₀ N := fun s ↦ by
            have ht_lim := (hpt_tend N x s.1 (hxs_box s.1 s.2)).1
            rw [(hL_eq N x s.1 (hxs_box s.1 s.2)).1] at ht_lim
            exact le_of_tendsto ht_lim.abs (eventually_atTop.mpr ⟨N, fun k hk ↦
              ((hbox_bd N (φ k) (hk.trans (hφ_mono.id_le k))).1 _ (hxs_box s.1 s.2)).1⟩)
          dsimp only [ContinuousMap.coe_mk]
          rw [Real.dist_eq]
          exact (abs_sub _ _).trans (by linarith [hbd_s s₁, hbd_s s₂]))
    let lim_der : Set.Icc 0 T →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun s : Set.Icc 0 T ↦ Ut x s.1,
          (hcont_U N).2.2.2.comp_continuous
            (continuous_const.prodMk continuous_subtype_val) fun s ↦ hxs_box s.1 s.2⟩
        (2 * M_t N) (fun s₁ s₂ ↦ by
          have hbd_s : ∀ s : Set.Icc 0 T, |Ut x s.1| ≤ M_t N := fun s ↦ by
            have ht_lim := (hpt_tend N x s.1 (hxs_box s.1 s.2)).2.2.2
            rw [(hL_eq N x s.1 (hxs_box s.1 s.2)).2.2.2] at ht_lim
            exact le_of_tendsto ht_lim.abs (eventually_atTop.mpr ⟨N, fun k hk ↦
              ((hbox_bd N (φ k) (hk.trans (hφ_mono.id_le k))).1 _ (hxs_box s.1 s.2)).2.2.2⟩)
          dsimp only [ContinuousMap.coe_mk]
          rw [Real.dist_eq]
          exact (abs_sub _ _).trans (by linarith [hbd_s s₁, hbd_s s₂]))
    have hg_val_tend : Tendsto g_val atTop (𝓝 lim_val) := by
      rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
        ((Metric.tendstoUniformlyOn_iff.mp (hunif_jet N).1) ε hε)
      refine eventually_atTop.mpr ⟨k₀, fun k hk s ↦ ?_⟩
      exact hk₀ (k + N) (by omega) (x, s.1) (hxs_box s.1 s.2)
    have hg_der_tend : Tendsto g_der atTop (𝓝 lim_der) := by
      rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
        ((Metric.tendstoUniformlyOn_iff.mp (hunif_jet N).2.2.2) ε hε)
      refine eventually_atTop.mpr ⟨k₀, fun k hk s ↦ ?_⟩
      exact hk₀ (k + N) (by omega) (x, s.1) (hxs_box s.1 s.2)
    have hmem_graph : ∀ k (s : Set.Icc 0 T),
        HasDerivWithinAt (fun r : ℝ ↦ g_val k (Set.projIcc 0 T hT.le r)) (g_der k s)
          (Set.Icc 0 T) s := fun k s ↦ by
      have hcd := (hspec N (φ (k + N)) (hφ_ge k)).1 (x, s.1) (hxs_box s.1 s.2)
      have hd : HasDerivAt (u (φ (k + N)) x) (deriv (u (φ (k + N)) x) s.1) s.1 :=
        ((hcd.comp s.1 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          (by norm_num)).hasDerivAt
      refine hd.hasDerivWithinAt.congr (fun r hr ↦ ?_) ?_
      · simp [g_val, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
          Set.projIcc_of_mem hT.le hr]
      · simp [g_val, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
          Set.projIcc_of_mem hT.le s.2]
    have hlim_in := (TauCeti.isClosed_setOf_hasDerivWithinAt_Icc hT).mem_of_tendsto
      (hg_val_tend.prodMk_nhds hg_der_tend) (Eventually.of_forall hmem_graph)
    simpa [lim_val, lim_der, BoundedContinuousFunction.mkOfBound_coe] using hlim_in t
  have htime_open : ∀ x t, 0 < t → (∃ N, t < T_box N) →
      HasDerivAt (U x) (Ut x t) t ∧ deriv (U x) t = Ut x t := by
    intro x t ht_pos ⟨N, htN⟩
    have hT : 0 < T_box N := hT_pos N
    have hd_within := htime_deriv (T_box N) hT ⟨N, le_rfl⟩ x
      ⟨t, Set.Ioo_subset_Icc_self ⟨ht_pos, htN⟩⟩
    have hd_proj : HasDerivAt (fun s ↦ U x (Set.projIcc 0 (T_box N) hT.le s)) (Ut x t) t :=
      hd_within.hasDerivAt (Icc_mem_nhds ht_pos htN)
    have hev : (fun s ↦ U x (Set.projIcc 0 (T_box N) hT.le s)) =ᶠ[𝓝 t] U x := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ht_pos, htN⟩] with s hs
      have hs' : (Set.projIcc 0 (T_box N) hT.le s : ℝ) = s :=
        congrArg Subtype.val (Set.projIcc_of_mem hT.le (Set.Ioo_subset_Icc_self hs))
      rw [hs']
    have hd : HasDerivAt (U x) (Ut x t) t := hd_proj.congr_of_eventuallyEq hev.symm
    exact ⟨hd, hd.deriv⟩
  refine ⟨φ, U, Ut, hφ_mono, ?_, ?_, ?_, htime_deriv, htime_open⟩
  · intro N x t hp
    have h1 := hpt_tend N x t hp
    obtain ⟨e1, e2, e3, e4⟩ := hL_eq N x t hp
    have ht_N : (∃ M, t ∈ Set.Icc 0 (T_box M)) := ⟨N, hp.2⟩
    rw [e1, e2, e3, e4, ← hUx_eq x t ht_N, ← hUxx_eq x t ht_N] at h1
    exact h1
  · intro N
    have h_N : ∀ p : ℝ × ℝ, p ∈ exhaustionBox T_box N → ∃ M, p.2 ∈ Set.Icc 0 (T_box M) :=
      fun p hp ↦ ⟨N, hp.2⟩
    refine ⟨(hcont_U N).1, ?_, ?_, (hcont_U N).2.2.2⟩
    · exact (hcont_U N).2.1.congr fun p hp ↦ hUx_eq p.1 p.2 (h_N p hp)
    · exact (hcont_U N).2.2.1.congr fun p hp ↦ hUxx_eq p.1 p.2 (h_N p hp)
  · intro x t ht
    refine ⟨?_, ?_⟩
    · rw [hUx_eq x t ht]; exact (hx_derivs x t ht).1
    · rw [hUxx_eq x t ht, show deriv (fun z ↦ U z t) = fun z ↦ Ux_fn z t from
        funext fun z ↦ hUx_eq z t ht]
      exact (hx_derivs x t ht).2

/-- Promote `ContinuousOn` from exhaustion boxes `[-((N : ℝ) + 1), N + 1] × [0, T_box N]` to
`Set.univ ×ˢ Set.Icc 0 T` whenever `∃ N, T ≤ T_box N`. -/
theorem continuousOn_univ_Icc_of_exhaustionBox {T_box : ℕ → ℝ} (hT_mono : Monotone T_box)
    {T : ℝ} (hT_le : ∃ N, T ≤ T_box N) {F : ℝ × ℝ → ℝ}
    (hcont : ∀ N, ContinuousOn F (exhaustionBox T_box N)) :
    ContinuousOn F (Set.univ ×ˢ Set.Icc 0 T) := by
  intro p hp
  obtain ⟨N₀, hN₀⟩ := hT_le
  let N := max N₀ (Nat.ceil |p.1| + 1)
  have hTN : T ≤ T_box N := hN₀.trans (hT_mono (le_max_left _ _))
  have hx_lt : |p.1| < (N : ℝ) + 1 := by
    have h1 : (Nat.ceil |p.1| : ℝ) + 1 ≤ N := by exact_mod_cast le_max_right N₀ (Nat.ceil |p.1| + 1)
    linarith [Nat.le_ceil |p.1|]
  have hp_mem : p ∈ exhaustionBox T_box N :=
    ⟨Set.Ioo_subset_Icc_self (abs_lt.mp hx_lt), ⟨hp.2.1, hp.2.2.trans hTN⟩⟩
  have hnhds : exhaustionBox T_box N ∈ 𝓝[Set.univ ×ˢ Set.Icc 0 T] p := by
    refine mem_nhdsWithin.mpr ⟨Set.Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1) ×ˢ Set.univ,
      isOpen_Ioo.prod isOpen_univ, ⟨abs_lt.mp hx_lt, trivial⟩, fun q ⟨hq1, hq2⟩ ↦ ?_⟩
    exact ⟨Set.Ioo_subset_Icc_self hq1.1, ⟨hq2.2.1, hq2.2.2.trans hTN⟩⟩
  exact (hcont N p hp_mem).mono_of_mem_nhdsWithin hnhds

end

end Papers.arxiv_2401_02768
