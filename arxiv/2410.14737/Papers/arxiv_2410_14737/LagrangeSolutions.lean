module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Drory, "Pair Space in Classical
   Mechanics I. The Three-Body Problem", arXiv:2410.14737 (v1),
   https://arxiv.org/abs/2410.14737. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14737.Equilateral

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Explicit Lagrange Equilateral Construction and Circular Solutions

Formalization of Section 5 (explicit equilateral Lagrange construction, local Picard–Lindelöf
existence, and circular Lagrange solutions) of Alon Drory's *Pair Space in Classical Mechanics I.
The Three-Body Problem* (`arXiv:2410.14737v1`) under standard Lean axioms (see also
`Equilateral.lean` and `EquilateralGlobal.lean`):

- **Explicit Lagrange equilateral construction**: from any $xy$-planar `IsTwoBodyPairCurve`
  $\mathbf{q}_{12}$, setting $\mathbf{q}_{23} = \mathfrak{R}\mathbf{q}_{12}$ and
  $\mathbf{q}_{31} = \mathfrak{R}\mathbf{q}_{23}$ yields an equilateral
  `IsThreeBodyPairSolution` with $\boldsymbol{\phi} = 0$ and constant pair angular momenta.
- **Local Picard–Lindelöf existence**: for any $n \in \mathbb{R}$, positive masses $m$, and
  nonzero $xy$-planar initial pair data $(\mathbf{q}_0, \mathbf{v}_0)$, there exists $\delta > 0$
  and a local equilateral `IsThreeBodyPairSolution` on $(-\delta, \delta)$ with
  $\mathbf{q}_{12}(0) = \mathbf{q}_0$ and $\dot{\mathbf{q}}_{12}(0) = \mathbf{v}_0$.
- **Global circular Lagrange solutions**: `circularLagrangeQ12` defines uniform circular motion
  in the $xy$-plane with $\omega^2 = n M / R^{n+2}$, giving a global non-collinear equilateral
  `IsThreeBodyPairSolution` on `Set.univ` and a power-law central configuration at every time.

## Source correspondence

From `main.tex` (`arXiv:2410.14737v1`):
- Section 5 (L285-316, Eqs. `kepLag`, circular Lagrange solutions):
  `isThreeBodyPairSolution_equilateral_of_twoBody`,
  `threeBodyPairSolution_equilateral_of_twoBody`, `exists_local_equilateral_solution`,
  `circularLagrangeQ12`, `circularLagrangeQ12_isTwoBody`,
  `equilateral_isPowerLawCentralConfigWith`, `circularLagrange_isThreeBodyPairSolution`,
  `circularLagrange_isPowerLawCentralConfigWith`, `exists_circularLagrange_solution`.
-/

public section

namespace Papers.arxiv_2410_14737

open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

/-! ### Private planar-embedding and power-law helpers -/

private abbrev Space2 : Type := EuclideanSpace ℝ (Fin 2)

private noncomputable def embedXY : Space2 →ₗᵢ[ℝ] Space3 where
  toLinearMap :=
    { toFun u := WithLp.toLp 2 ![u.ofLp 0, u.ofLp 1, 0]
      map_add' u v := by
        ext i; fin_cases i <;> simp
      map_smul' c u := by
        ext i; fin_cases i <;> simp }
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_two]
    simp

private lemma embedXY_ofLp_two (u : Space2) : (embedXY u).ofLp 2 = 0 := rfl

private noncomputable def projXY : Space3 →L[ℝ] Space2 :=
  LinearMap.toContinuousLinearMap
    { toFun v := WithLp.toLp 2 ![v.ofLp 0, v.ofLp 1]
      map_add' u v := by
        ext i; fin_cases i <;> simp
      map_smul' c u := by
        ext i; fin_cases i <;> simp }

private lemma embedXY_projXY_of_z_eq_zero {v : Space3} (hz : v.ofLp 2 = 0) :
    embedXY (projXY v) = v := by
  ext i; fin_cases i <;> first | rfl | exact hz.symm

private lemma norm_projXY_of_z_eq_zero {v : Space3} (hz : v.ofLp 2 = 0) :
    ‖projXY v‖ = ‖v‖ := by
  rw [← embedXY.norm_map (projXY v), embedXY_projXY_of_z_eq_zero hz]

private lemma rpow_norm_sq_eq_inv_rpow {E : Type*} [NormedAddCommGroup E] (n : ℝ) {x : E}
    (hx : x ≠ 0) : (‖x‖ ^ 2) ^ (-(n + 2) / 2) = 1 / ‖x‖ ^ (n + 2) := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [one_div, ← Real.rpow_neg hpos.le, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hpos.le]
  congr 1
  ring

/-! ### Explicit Lagrange construction and Picard–Lindelöf local existence -/

/-- Given any $xy$-planar `IsTwoBodyPairCurve` $\mathbf{q}_{12}$ with mass parameter $M$, setting
$\mathbf{q}_{23} = \mathfrak{R}\mathbf{q}_{12}$ and
$\mathbf{q}_{31} = \mathfrak{R}\mathbf{q}_{23}$ yields an equilateral `IsThreeBodyPairSolution`
with $\boldsymbol{\phi} = 0$. -/
theorem isThreeBodyPairSolution_equilateral_of_twoBody {n : ℝ} {m : Fin 3 → ℝ}
    {q12 : ℝ → Space3} {I : Set ℝ} (hq : IsTwoBodyPairCurve n (Dynamics.totalMass m) q12 I)
    (hxy : ∀ t ∈ I, (q12 t).ofLp 2 = 0) :
    let q23 : ℝ → Space3 := fun t ↦ rot120 (q12 t)
    let q31 : ℝ → Space3 := fun t ↦ rot120 (q23 t)
    IsThreeBodyPairSolution n m q12 q23 q31 I ∧
      ∀ t ∈ I, ‖q23 t‖ = ‖q12 t‖ ∧ ‖q31 t‖ = ‖q12 t‖ ∧
        threeBodyPhi n m (q12 t) (q23 t) (q31 t) = 0 := by
  intro q23 q31
  rw [isTwoBodyPairCurve_iff] at hq
  have heq : ∀ t ∈ I, ‖q23 t‖ = ‖q12 t‖ ∧ ‖q31 t‖ = ‖q12 t‖ ∧
      threeBodyPhi n m (q12 t) (q23 t) (q31 t) = 0 := by
    intro t ht
    have hn23 : ‖q23 t‖ = ‖q12 t‖ := rot120_norm (q12 t)
    have hn31 : ‖q31 t‖ = ‖q12 t‖ := (rot120_norm (q23 t)).trans hn23
    exact ⟨hn23, hn31, threeBodyPhi_eq_zero_of_equilateral n m (hn23.trans hn31.symm) hn31
      (rot120_xy_sum_eq_zero (hxy t ht))⟩
  refine ⟨?_, heq⟩
  rw [isThreeBodyPairSolution_iff]
  intro t ht
  obtain ⟨hq12_ne, hd12, hode12⟩ := hq t ht
  obtain ⟨hn23, hn31, hphi⟩ := heq t ht
  have htri : q12 t + q23 t + q31 t = 0 := rot120_xy_sum_eq_zero (hxy t ht)
  have hq23_ne : q23 t ≠ 0 := by simpa [q23] using hq12_ne
  have hq31_ne : q31 t ≠ 0 := by simpa [q31, q23] using hq12_ne
  have hd23 : DifferentiableAt ℝ q23 t := differentiableAt_rot120 hd12
  have hd31 : DifferentiableAt ℝ q31 t := differentiableAt_rot120 hd23
  have hode23 : HasDerivAt (deriv q23)
      (-(n * Dynamics.totalMass m / ‖q23 t‖ ^ (n + 2)) • q23 t) t := by
    rw [show deriv q23 = fun s ↦ rot120 (deriv q12 s) from funext (deriv_comp_rot120 q12), hn23]
    convert hasDerivAt_rot120 hode12 using 1
    rw [map_smul]
  have hode31 : HasDerivAt (deriv q31)
      (-(n * Dynamics.totalMass m / ‖q31 t‖ ^ (n + 2)) • q31 t) t := by
    rw [show deriv q31 = fun s ↦ rot120 (deriv q23 s) from funext (deriv_comp_rot120 q23),
      hn31, ← hn23]
    convert hasDerivAt_rot120 hode23 using 1
    rw [map_smul]
  simp only [hphi, smul_zero, add_zero]
  exact ⟨hq12_ne, hq23_ne, hq31_ne, htri, hd12, hd23, hd31, hode12, hode23, hode31⟩

/-- Full Lagrange equilateral construction from an $xy$-planar `IsTwoBodyPairCurve` on an
`OrdConnected` set `I`, yielding `IsThreeBodyPairSolution`, equal pair distances,
$\boldsymbol{\phi} = 0$, and constant pair angular momenta. -/
theorem threeBodyPairSolution_equilateral_of_twoBody {n : ℝ} {m : Fin 3 → ℝ}
    {q12 : ℝ → Space3} {I : Set ℝ} (hIc : I.OrdConnected)
    (hq : IsTwoBodyPairCurve n (Dynamics.totalMass m) q12 I)
    (hxy : ∀ t ∈ I, (q12 t).ofLp 2 = 0) :
    let q23 : ℝ → Space3 := fun t ↦ rot120 (q12 t)
    let q31 : ℝ → Space3 := fun t ↦ rot120 (q23 t)
    IsThreeBodyPairSolution n m q12 q23 q31 I ∧
      (∀ t ∈ I, ‖q23 t‖ = ‖q12 t‖ ∧ ‖q31 t‖ = ‖q12 t‖ ∧
        threeBodyPhi n m (q12 t) (q23 t) (q31 t) = 0) ∧
      (∃ L₁, ∀ t ∈ I, pairAngMom (pairReducedMass m 0 1) (q12 t) (deriv q12 t) = L₁) ∧
      (∃ L₂, ∀ t ∈ I, pairAngMom (pairReducedMass m 1 2) (q23 t) (deriv q23 t) = L₂) ∧
      (∃ L₃, ∀ t ∈ I, pairAngMom (pairReducedMass m 2 0) (q31 t) (deriv q31 t) = L₃) := by
  intro q23 q31
  obtain ⟨hsol, heq⟩ := isThreeBodyPairSolution_equilateral_of_twoBody hq hxy
  have hsol' := (isThreeBodyPairSolution_iff.mp hsol)
  have h23 : IsTwoBodyPairCurve n (Dynamics.totalMass m) q23 I := by
    rw [isTwoBodyPairCurve_iff]
    intro t ht
    obtain ⟨_, hq23_ne, _, _, _, hd23, _, _, hode23, _⟩ := hsol' t ht
    rw [(heq t ht).2.2, smul_zero, add_zero] at hode23
    exact ⟨hq23_ne, hd23, hode23⟩
  have h31 : IsTwoBodyPairCurve n (Dynamics.totalMass m) q31 I := by
    rw [isTwoBodyPairCurve_iff]
    intro t ht
    obtain ⟨_, _, hq31_ne, _, _, _, hd31, _, _, hode31⟩ := hsol' t ht
    rw [(heq t ht).2.2, smul_zero, add_zero] at hode31
    exact ⟨hq31_ne, hd31, hode31⟩
  obtain ⟨c₁, hc₁⟩ := twoBody_angMom_const hIc hq
  obtain ⟨c₂, hc₂⟩ := twoBody_angMom_const hIc h23
  obtain ⟨c₃, hc₃⟩ := twoBody_angMom_const hIc h31
  refine ⟨hsol, heq, ⟨pairReducedMass m 0 1 • c₁, fun t ht ↦ ?_⟩,
    ⟨pairReducedMass m 1 2 • c₂, fun t ht ↦ ?_⟩,
    ⟨pairReducedMass m 2 0 • c₃, fun t ht ↦ ?_⟩⟩ <;>
    simp only [pairAngMom_apply, hc₁, hc₂, hc₃, ht]

/-- **Local Picard–Lindelöf existence of equilateral Lagrange solutions**: for any
$n \in \mathbb{R}$, positive masses $m$, and $xy$-planar initial pair data
$(\mathbf{q}_0, \mathbf{v}_0)$ with $\mathbf{q}_0 \ne 0$, there exists $\delta > 0$ and curves
$(q_{12}, q_{23}, q_{31})$ on $(-\delta, \delta)$ forming an equilateral
`IsThreeBodyPairSolution` with $q_{12}(0) = \mathbf{q}_0$ and $\dot{q}_{12}(0) = \mathbf{v}_0$.
-/
theorem exists_local_equilateral_solution (n : ℝ) {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {q₀ v₀ : Space3} (hq₀ : q₀ ≠ 0) (hq₀_z : q₀.ofLp 2 = 0) (hv₀_z : v₀.ofLp 2 = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ q12 q23 q31 : ℝ → Space3,
      (∀ t ∈ Set.Ioo (-δ) δ, q23 t = rot120 (q12 t) ∧ q31 t = rot120 (q23 t) ∧
        ‖q23 t‖ = ‖q12 t‖ ∧ ‖q31 t‖ = ‖q12 t‖ ∧
        Dynamics.IsCollisionFree
          (posFromPair m 0 (threeBodyPairCoords (q12 t) (q23 t) (q31 t)))) ∧
      q12 0 = q₀ ∧ deriv q12 0 = v₀ ∧
      IsThreeBodyPairSolution n m q12 q23 q31 (Set.Ioo (-δ) δ) := by
  let M : ℝ := Dynamics.totalMass m
  let x₀ : Space2 := projXY q₀
  let y₀ : Space2 := projXY v₀
  let z₀ : Space2 × Space2 := (x₀, y₀)
  have hx₀ : x₀ ≠ 0 := by
    intro h0
    dsimp only [x₀] at h0
    have hnorm : ‖q₀‖ = 0 := by rw [← norm_projXY_of_z_eq_zero hq₀_z, h0, norm_zero]
    exact hq₀ (norm_eq_zero.mp hnorm)
  let F : Space2 × Space2 → Space2 × Space2 :=
    fun p ↦ (p.2, (-(n * M) * (‖p.1‖ ^ 2) ^ (-(n + 2) / 2)) • p.1)
  have hF_cd : ContDiffAt ℝ 1 F z₀ := by
    have hfst : ContDiffAt ℝ 1 (fun p : Space2 × Space2 ↦ p.1) z₀ :=
      (ContinuousLinearMap.fst ℝ Space2 Space2).contDiff.contDiffAt
    have hsnd : ContDiffAt ℝ 1 (fun p : Space2 × Space2 ↦ p.2) z₀ :=
      (ContinuousLinearMap.snd ℝ Space2 Space2).contDiff.contDiffAt
    have hnsq : ContDiffAt ℝ 1 (fun p : Space2 × Space2 ↦ ‖p.1‖ ^ 2) z₀ :=
      (contDiff_norm_sq (𝕜 := ℝ) (E := Space2)).contDiffAt.comp z₀ hfst
    have hnz : ‖z₀.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀)
    have hrpow : ContDiffAt ℝ 1 (fun p : Space2 × Space2 ↦ (‖p.1‖ ^ 2) ^ (-(n + 2) / 2)) z₀ :=
      hnsq.rpow_const_of_ne hnz
    have hcoef : ContDiffAt ℝ 1
        (fun p : Space2 × Space2 ↦ -(n * M) * (‖p.1‖ ^ 2) ^ (-(n + 2) / 2)) z₀ :=
      contDiffAt_const.mul hrpow
    exact hsnd.prodMk (hcoef.smul hfst)
  obtain ⟨ε, hε, a, r, L, K, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hF_cd
  have hPL0 := hPL 0
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL0 (Metric.mem_closedBall_self hr.le)
  let β : ℝ → Space2 × Space2 :=
    (ODE.FunSpace.next hPL0 (Metric.mem_closedBall_self hr.le) α).compProj
  have h0_icc : (0 : ℝ) ∈ Set.Icc (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
  have hβ0 : β 0 = z₀ := by
    dsimp only [β]
    rw [ODE.FunSpace.compProj_of_mem h0_icc, ODE.FunSpace.next_apply₀]
  have hβ_cont : Continuous β := ODE.FunSpace.continuous_compProj _
  have hβ_mem : ∀ t, β t ∈ Metric.closedBall z₀ a := fun t ↦
    ODE.FunSpace.compProj_mem_closedBall _ hPL0.mul_max_le
  have hβ_picard : ∀ t ∈ Set.Icc (0 - ε) (0 + ε), β t = ODE.picard (fun _ ↦ F) 0 z₀ β t := by
    intro t ht
    dsimp only [β]
    rw [ODE.FunSpace.compProj_of_mem ht, ODE.FunSpace.next_apply, hα]
  have hβ_deriv : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt β (F (β t)) t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 - ε) (0 + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hpic : HasDerivWithinAt (ODE.picard (fun _ ↦ F) 0 z₀ β) (F (β t))
        (Set.Icc (0 - ε) (0 + ε)) t :=
      ODE.hasDerivWithinAt_picard_Icc h0_icc hPL0.continuousOn_uncurry hβ_cont.continuousOn
        (fun s _ ↦ hβ_mem s) z₀ ht_icc
    have hwin : HasDerivWithinAt β (F (β t)) (Set.Icc (0 - ε) (0 + ε)) t :=
      hpic.congr (fun s hs ↦ hβ_picard s hs) (hβ_picard t ht_icc)
    exact hwin.hasDerivAt (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  have hne_nhds : {t : ℝ | (β t).1 ≠ 0} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_ne.preimage (continuous_fst.comp hβ_cont)).mem_nhds (by simp [hβ0, z₀, hx₀])
  obtain ⟨δ', hδ'_pos, hδ'_ball⟩ := Metric.mem_nhds_iff.mp hne_nhds
  let δ : ℝ := min ε δ'
  have hδ : 0 < δ := lt_min hε hδ'_pos
  have hIoo_sub_ε' : Set.Ioo (-δ) δ ⊆ Set.Ioo (-ε) ε := fun t ht ↦
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left ε δ')) ht.1,
      lt_of_lt_of_le ht.2 (min_le_left ε δ')⟩
  have hIoo_sub_δ' : ∀ t ∈ Set.Ioo (-δ) δ, (β t).1 ≠ 0 := fun t ht ↦ by
    apply hδ'_ball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right ε δ')) ht.1,
      lt_of_lt_of_le ht.2 (min_le_right ε δ')⟩
  let q12 : ℝ → Space3 := fun t ↦ embedXY (β t).1
  let q23 : ℝ → Space3 := fun t ↦ rot120 (q12 t)
  let q31 : ℝ → Space3 := fun t ↦ rot120 (q23 t)
  have hderiv_p : ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt (fun s ↦ (β s).1) (β t).2 t := fun t ht ↦
    (ContinuousLinearMap.fst ℝ Space2 Space2).hasFDerivAt.comp_hasDerivAt t
      (hβ_deriv t (hIoo_sub_ε' ht))
  have hderiv_v : ∀ t ∈ Set.Ioo (-δ) δ,
      HasDerivAt (fun s ↦ (β s).2) (-(n * M / ‖(β t).1‖ ^ (n + 2)) • (β t).1) t := by
    intro t ht
    have hv := (ContinuousLinearMap.snd ℝ Space2 Space2).hasFDerivAt.comp_hasDerivAt t
      (hβ_deriv t (hIoo_sub_ε' ht))
    change HasDerivAt (fun s ↦ (β s).2) (F (β t)).2 t at hv
    convert hv using 1
    dsimp [F]
    rw [rpow_norm_sq_eq_inv_rpow n (hIoo_sub_δ' t ht)]
    congr 1
    ring
  have hderiv_q12_eq : ∀ t ∈ Set.Ioo (-δ) δ, deriv q12 t = embedXY (β t).2 := fun t ht ↦
    (embedXY.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hderiv_p t ht)).deriv
  have htwo_body : IsTwoBodyPairCurve n (Dynamics.totalMass m) q12 (Set.Ioo (-δ) δ) := by
    rw [isTwoBodyPairCurve_iff]
    intro t ht
    have hpt_ne : (β t).1 ≠ 0 := hIoo_sub_δ' t ht
    have hq12_ne : q12 t ≠ 0 := by
      simpa [q12, map_eq_zero_iff embedXY embedXY.injective] using hpt_ne
    have hdiff_q12 : DifferentiableAt ℝ q12 t :=
      (embedXY.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (hderiv_p t ht)).differentiableAt
    have hev : deriv q12 =ᶠ[𝓝 t] fun s ↦ embedXY (β s).2 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hderiv_q12_eq s hs
    have hode_q12 : HasDerivAt (deriv q12)
        (-(n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)) • q12 t) t := by
      have hcomp := embedXY.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hderiv_v t ht)
      change HasDerivAt (fun s ↦ embedXY (β s).2)
        (embedXY (-(n * M / ‖(β t).1‖ ^ (n + 2)) • (β t).1)) t at hcomp
      rw [map_smul, ← embedXY.norm_map (β t).1] at hcomp
      exact hcomp.congr_of_eventuallyEq hev
    exact ⟨hq12_ne, hdiff_q12, hode_q12⟩
  have hxy : ∀ t ∈ Set.Ioo (-δ) δ, (q12 t).ofLp 2 = 0 := fun t _ ↦ embedXY_ofLp_two (β t).1
  obtain ⟨hsol, heq⟩ := isThreeBodyPairSolution_equilateral_of_twoBody htwo_body hxy
  have hM_ne : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (by decide) hm
  have hcf : ∀ t ∈ Set.Ioo (-δ) δ,
      Dynamics.IsCollisionFree
        (posFromPair m 0 (threeBodyPairCoords (q12 t) (q23 t) (q31 t))) := by
    intro t ht
    obtain ⟨hq12_ne, hq23_ne, hq31_ne, htri, _⟩ := (isThreeBodyPairSolution_iff.mp hsol) t ht
    exact isCollisionFree_posFromPair_threeBodyPairCoords hM_ne 0 hq12_ne hq23_ne hq31_ne htri
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hq0_eq : q12 0 = q₀ := by
    simp only [q12, hβ0, z₀, x₀]
    exact embedXY_projXY_of_z_eq_zero hq₀_z
  have hv0_eq : deriv q12 0 = v₀ := by
    rw [hderiv_q12_eq 0 h0_mem, hβ0]
    exact embedXY_projXY_of_z_eq_zero hv₀_z
  exact ⟨δ, hδ, q12, q23, q31,
    fun t ht ↦ ⟨rfl, rfl, (heq t ht).1, (heq t ht).2.1, hcf t ht⟩,
    hq0_eq, hv0_eq, hsol⟩

/-! ### Global circular Lagrange solutions -/

/-- Circular relative position curve
$\mathbf{q}_{12}(t) = R (\cos(\omega t)\mathbf{e}_1 + \sin(\omega t)\mathbf{e}_2)$ in the
$xy$-plane. -/
noncomputable def circularLagrangeQ12 (R ω t : ℝ) : Space3 :=
  R • (Real.cos (ω * t) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
    Real.sin (ω * t) • EuclideanSpace.basisFun (Fin 3) ℝ 1)

lemma circularLagrangeQ12_def (R ω t : ℝ) :
    circularLagrangeQ12 R ω t =
      R • (Real.cos (ω * t) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
        Real.sin (ω * t) • EuclideanSpace.basisFun (Fin 3) ℝ 1) := by rfl

@[simp]
lemma circularLagrangeQ12_ofLp_zero (R ω t : ℝ) :
    (circularLagrangeQ12 R ω t).ofLp 0 = R * Real.cos (ω * t) := by
  simp [circularLagrangeQ12_def, EuclideanSpace.basisFun_apply]

@[simp]
lemma circularLagrangeQ12_ofLp_one (R ω t : ℝ) :
    (circularLagrangeQ12 R ω t).ofLp 1 = R * Real.sin (ω * t) := by
  simp [circularLagrangeQ12_def, EuclideanSpace.basisFun_apply]

@[simp]
lemma circularLagrangeQ12_ofLp_two (R ω t : ℝ) :
    (circularLagrangeQ12 R ω t).ofLp 2 = 0 := by
  simp [circularLagrangeQ12_def, EuclideanSpace.basisFun_apply]

lemma norm_circularLagrangeQ12 {R : ℝ} (hR : 0 ≤ R) (ω t : ℝ) :
    ‖circularLagrangeQ12 R ω t‖ = R := by
  refine (sq_eq_sq₀ (norm_nonneg _) hR).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [circularLagrangeQ12_ofLp_zero, circularLagrangeQ12_ofLp_one,
    circularLagrangeQ12_ofLp_two, Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, add_zero]
  calc
    (R * Real.cos (ω * t)) ^ 2 + (R * Real.sin (ω * t)) ^ 2
      = R ^ 2 * (Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2) := by ring
    _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- The circular curve `circularLagrangeQ12 R ω` satisfies `IsTwoBodyPairCurve` when
$\omega^2 = n M / R^{n + 2}$. -/
theorem circularLagrangeQ12_isTwoBody {n : ℝ} {m : Fin 3 → ℝ} {R ω : ℝ}
    (hR : 0 < R) (hω : ω ^ 2 = n * Dynamics.totalMass m / R ^ (n + 2)) :
    IsTwoBodyPairCurve n (Dynamics.totalMass m) (circularLagrangeQ12 R ω) Set.univ := by
  let e1 := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let e2 := EuclideanSpace.basisFun (Fin 3) ℝ 1
  let v12 : ℝ → Space3 := fun t ↦
    R • ((-ω * Real.sin (ω * t)) • e1 + (ω * Real.cos (ω * t)) • e2)
  have hmul : ∀ t : ℝ, HasDerivAt (fun s ↦ ω * s) ω t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul ω
  have hd1 : ∀ t : ℝ, HasDerivAt (circularLagrangeQ12 R ω) (v12 t) t := by
    intro t
    have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
      convert (hmul t).cos using 1; ring
    have hsin : HasDerivAt (fun s ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
      convert (hmul t).sin using 1; ring
    exact ((hcos.smul_const e1).add (hsin.smul_const e2)).const_smul R
  have hderiv_eq : deriv (circularLagrangeQ12 R ω) = v12 := funext fun t ↦ (hd1 t).deriv
  have hd2 : ∀ t : ℝ, HasDerivAt v12 (-(ω ^ 2) • circularLagrangeQ12 R ω t) t := by
    intro t
    have hsin' : HasDerivAt (fun s ↦ -ω * Real.sin (ω * s))
        (-(ω ^ 2) * Real.cos (ω * t)) t := by
      convert (hmul t).sin.const_mul (-ω) using 1; ring
    have hcos' : HasDerivAt (fun s ↦ ω * Real.cos (ω * s))
        (-(ω ^ 2) * Real.sin (ω * t)) t := by
      convert (hmul t).cos.const_mul ω using 1; ring
    convert ((hsin'.smul_const e1).add (hcos'.smul_const e2)).const_smul R using 1
    rw [circularLagrangeQ12_def]
    change -(ω ^ 2) • R • (Real.cos (ω * t) • e1 + Real.sin (ω * t) • e2) =
      R • ((-(ω ^ 2) * Real.cos (ω * t)) • e1 + (-(ω ^ 2) * Real.sin (ω * t)) • e2)
    module
  rw [isTwoBodyPairCurve_iff]
  intro t _
  have hnorm : ‖circularLagrangeQ12 R ω t‖ = R := norm_circularLagrangeQ12 hR.le ω t
  have hne : circularLagrangeQ12 R ω t ≠ 0 := fun h0 ↦ by
    have : ‖circularLagrangeQ12 R ω t‖ = 0 := by rw [h0, norm_zero]
    linarith [hnorm, hR]
  refine ⟨hne, (hd1 t).differentiableAt, ?_⟩
  rw [hderiv_eq, hnorm, ← hω]
  exact hd2 t

/-- Any equilateral configuration $\mathbf{q}_{12} + \mathbf{q}_{23} + \mathbf{q}_{31} = 0$ with
common pair length $R > 0$ and nonzero total mass $M$ lifts via `posFromPair` to a power-law
central configuration with multiplier $n M / R^{n + 2}$. -/
theorem equilateral_isPowerLawCentralConfigWith (n : ℝ) {m : Fin 3 → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) {R : ℝ} (hR : 0 < R) {q12 q23 q31 : Space3}
    (htri : q12 + q23 + q31 = 0) (hn12 : ‖q12‖ = R) (hn23 : ‖q23‖ = R) (hn31 : ‖q31‖ = R) :
    Dynamics.IsPowerLawCentralConfigWith n m
      (posFromPair m 0 (threeBodyPairCoords q12 q23 q31))
      (n * Dynamics.totalMass m / R ^ (n + 2)) := by
  have hq12 : q12 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hn12; linarith
  have hq23 : q23 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hn23; linarith
  have hq31 : q31 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hn31; linarith
  let r := posFromPair m 0 (threeBodyPairCoords q12 q23 q31)
  have hcf : Dynamics.IsCollisionFree r :=
    isCollisionFree_posFromPair_threeBodyPairCoords hm 0 hq12 hq23 hq31 htri
  have hr01 : r 0 - r 1 = q12 := posFromPair_threeBodyPairCoords_sub_01 hm 0 htri
  have hr12 : r 1 - r 2 = q23 := posFromPair_threeBodyPairCoords_sub_12 hm 0 htri
  have hr20 : r 2 - r 0 = q31 := posFromPair_threeBodyPairCoords_sub_20 hm 0 htri
  have hdist : ∀ k j : Fin 3, k ≠ j → ‖r k - r j‖ = R := by
    intro k j hkj
    fin_cases k <;> fin_cases j <;> dsimp
    all_goals first | exact absurd rfl hkj | rw [hr01, hn12] | rw [hr12, hn23] |
      rw [hr20, hn31] | rw [norm_sub_rev, hr01, hn12] | rw [norm_sub_rev, hr12, hn23] |
      rw [norm_sub_rev, hr20, hn31]
  rw [Dynamics.isPowerLawCentralConfigWith_iff_pairwise hm]
  refine ⟨hcf, fun k ↦ Finset.sum_eq_zero fun j hj ↦ ?_⟩
  have hkj : k ≠ j := (Finset.ne_of_mem_erase hj).symm
  rw [hdist k j hkj]
  have hcoef :
      n / R ^ (n + 2) - n * Dynamics.totalMass m / R ^ (n + 2) / Dynamics.totalMass m = 0 := by
    field_simp [hm]; ring
  rw [hcoef, mul_zero, zero_smul]

/-- **Global circular Lagrange solution on `Set.univ`**: for $R > 0$ and angular frequency
$\omega$ satisfying $\omega^2 = n M / R^{n+2}$, the triple `(circularLagrangeQ12 R ω, ...)`
is a global non-collinear equilateral `IsThreeBodyPairSolution` with equal pair distances $R$. -/
theorem circularLagrange_isThreeBodyPairSolution {n : ℝ} {m : Fin 3 → ℝ} {R ω : ℝ}
    (hR : 0 < R) (hω : ω ^ 2 = n * Dynamics.totalMass m / R ^ (n + 2)) :
    let q12 := circularLagrangeQ12 R ω
    let q23 := fun t ↦ rot120 (q12 t)
    let q31 := fun t ↦ rot120 (q23 t)
    IsThreeBodyPairSolution n m q12 q23 q31 Set.univ ∧
      ∀ t : ℝ, ‖q12 t‖ = R ∧ ‖q23 t‖ = R ∧ ‖q31 t‖ = R ∧
        InnerProductGeometry.cross3 (q12 t) (q23 t) ≠ 0 := by
  intro q12 q23 q31
  have h2b := circularLagrangeQ12_isTwoBody (n := n) (m := m) hR hω
  obtain ⟨hsol, heq⟩ := isThreeBodyPairSolution_equilateral_of_twoBody h2b
    (fun t _ ↦ circularLagrangeQ12_ofLp_two R ω t)
  refine ⟨hsol, fun t ↦ ?_⟩
  have hn12 : ‖q12 t‖ = R := norm_circularLagrangeQ12 hR.le ω t
  have hq12_ne : q12 t ≠ 0 := fun h0 ↦ by
    have hnorm0 : ‖q12 t‖ = 0 := by rw [h0, norm_zero]
    linarith [hn12, hR]
  exact ⟨hn12, (heq t (Set.mem_univ t)).1.trans hn12, (heq t (Set.mem_univ t)).2.1.trans hn12,
    cross3_self_rot120_ne_zero hq12_ne (circularLagrangeQ12_ofLp_two R ω t)⟩

/-- **Central-configuration bridge for circular Lagrange configurations**: at every time $t$,
the reconstructed particle positions with zero center of mass form an $n$-power-law central
configuration with multiplier $n M / R^{n+2}$ and zero barycenter. -/
theorem circularLagrange_isPowerLawCentralConfigWith (n : ℝ) {m : Fin 3 → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) {R : ℝ} (hR : 0 < R) (ω t : ℝ) :
    let q12 := circularLagrangeQ12 R ω
    let q23 := fun s ↦ rot120 (q12 s)
    let q31 := fun s ↦ rot120 (q23 s)
    let r := posFromPair m 0 (threeBodyPairCoords (q12 t) (q23 t) (q31 t))
    Dynamics.barycenter m r = 0 ∧
      Dynamics.IsPowerLawCentralConfigWith n m r (n * Dynamics.totalMass m / R ^ (n + 2)) := by
  intro q12 q23 q31 r
  have htri : q12 t + q23 t + q31 t = 0 :=
    rot120_xy_sum_eq_zero (circularLagrangeQ12_ofLp_two R ω t)
  have hn12 : ‖q12 t‖ = R := norm_circularLagrangeQ12 hR.le ω t
  have hn23 : ‖q23 t‖ = R := (rot120_norm (q12 t)).trans hn12
  have hn31 : ‖q31 t‖ = R := (rot120_norm (q23 t)).trans hn23
  exact ⟨barycenter_posFromPair hm 0 _,
    equilateral_isPowerLawCentralConfigWith n hm hR htri hn12 hn23 hn31⟩

/-- Existence of a non-collinear circular Lagrange solution on `Set.univ` for every $n > 0$,
positive masses $m$, and triangle side length $R > 0$. -/
theorem exists_circularLagrange_solution {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) {R : ℝ} (hR : 0 < R) :
    ∃ (ω : ℝ) (q12 q23 q31 : ℝ → Space3),
      0 < ω ∧ IsThreeBodyPairSolution n m q12 q23 q31 Set.univ ∧
      ∀ t : ℝ, ‖q12 t‖ = R ∧ ‖q23 t‖ = R ∧ ‖q31 t‖ = R ∧
        InnerProductGeometry.cross3 (q12 t) (q23 t) ≠ 0 ∧
        Dynamics.IsPowerLawCentralConfigWith n m
          (posFromPair m 0 (threeBodyPairCoords (q12 t) (q23 t) (q31 t)))
          (n * Dynamics.totalMass m / R ^ (n + 2)) := by
  have hM_pos : 0 < Dynamics.totalMass m := Dynamics.totalMass_pos (by decide) hm
  have hval_pos : 0 < n * Dynamics.totalMass m / R ^ (n + 2) :=
    div_pos (mul_pos hn hM_pos) (Real.rpow_pos_of_pos hR _)
  let ω := Real.sqrt (n * Dynamics.totalMass m / R ^ (n + 2))
  have hω_sq : ω ^ 2 = n * Dynamics.totalMass m / R ^ (n + 2) := Real.sq_sqrt hval_pos.le
  obtain ⟨hsol, hprop⟩ := circularLagrange_isThreeBodyPairSolution hR hω_sq
  refine ⟨ω, circularLagrangeQ12 R ω, fun t ↦ rot120 (circularLagrangeQ12 R ω t),
    fun t ↦ rot120 (rot120 (circularLagrangeQ12 R ω t)), Real.sqrt_pos.mpr hval_pos, hsol,
    fun t ↦ ?_⟩
  obtain ⟨h1, h2, h3, hnc⟩ := hprop t
  have hcc := (circularLagrange_isPowerLawCentralConfigWith n hM_pos.ne' hR ω t).2
  exact ⟨h1, h2, h3, hnc, hcc⟩

end Papers.arxiv_2410_14737

end
