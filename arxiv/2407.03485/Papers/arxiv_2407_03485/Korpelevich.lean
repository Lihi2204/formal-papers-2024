module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, J. E. Navarro Caballero,
   M. Geremia, R. T. Marcavillaca, "A strongly convergent inertial inexact proximal-point
   algorithm for monotone inclusions with applications to variational inequalities",
   arXiv:2407.03485, https://arxiv.org/abs/2407.03485. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Papers.arxiv_2407_03485.InertialPPA

/-!
# Inertial Korpelevich Extragradient Method for Variational Inequalities (`arXiv:2407.03485`, §4)

This module formalizes Section 4 of Marques Alves, Navarro Caballero, Geremia, and Marcavillaca
(`arXiv:2407.03485`), deriving a strongly convergent inertial variant of Korpelevich's extragradient
method (`alg:korp`) for Stampacchia variational inequalities via Algorithm 1:

- Inclusion formulation `0 ∈ (F|_D + N_C)(x)` and its equivalence to
  `GameTheory.IsVariationalInequalitySol C F x`
  (`mem_zeroSet_vipOp_iff_isVariationalInequalitySol`), together with maximal monotonicity of
  `F|_D + N_C` under assumptions B1–B2 (`isMaximalMonotone_vipOp`);
- Algorithm 2 specification (`IsKorpSeq`, `alg:korp`) and unconditional infinite-sequence existence
  (`exists_korpSeq`);
- Reduction to Algorithm 1 (`pr_korp_sp`, Proposition 4.1) via normal-cone $\varepsilon$-enlargement
  transport (`mem_enlargement_convexNormalCone_of_mem`);
- Strong convergence and pointwise iteration-complexity (`th_korp`, Theorem 4.2) and the
  $\beta_k \equiv 0$ complexity bound (`rm_chris`, Remark 4.3).

## Main declarations

- `Papers.arxiv_2407_03485.mem_zeroSet_vipOp_iff_isVariationalInequalitySol`
- `Papers.arxiv_2407_03485.isMaximalMonotone_vipOp`
- `Papers.arxiv_2407_03485.IsKorpSeq`, `Papers.arxiv_2407_03485.exists_korpSeq`
- `Papers.arxiv_2407_03485.pr_korp_sp`
- `Papers.arxiv_2407_03485.th_korp`, `Papers.arxiv_2407_03485.rm_chris`
-/

public section

namespace Papers.arxiv_2407_03485

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Variational Inequality Monotone-Inclusion Equivalence (§4, B1–B3) -/

section VIPEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equivalence between Stampacchia variational inequality solutions
`IsVariationalInequalitySol C F x` and zeros of the domain-restricted sum `F|_D + N_C` whenever
$C \subseteq D$. -/
theorem mem_zeroSet_vipOp_iff_isVariationalInequalitySol {D C : Set H} {F : H → H} (hCD : C ⊆ D)
    {x : H} :
    x ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (MonotoneOperator.ofFunOn D F)
          (VariationalAnalysis.convexNormalCone C)) ↔
      GameTheory.IsVariationalInequalitySol C F x := by
  rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff,
    GameTheory.isVariationalInequalitySol_iff]
  constructor
  · rintro ⟨_, ⟨_, rfl⟩, q, hq, hsum⟩
    have hq_eq : q = -F x := eq_neg_of_add_eq_zero_right hsum
    rw [hq_eq, VariationalAnalysis.mem_convexNormalCone_iff] at hq
    refine ⟨hq.1, fun y hy ↦ ?_⟩
    have hin := hq.2 y hy
    rw [inner_neg_left] at hin
    linarith
  · rintro ⟨hxC, hvi⟩
    refine ⟨F x, ⟨hCD hxC, rfl⟩, -F x, ?_, add_neg_cancel _⟩
    rw [VariationalAnalysis.mem_convexNormalCone_iff]
    exact ⟨hxC, fun y hy ↦ by rw [inner_neg_left]; linarith [hvi y hy]⟩

/-- Set-level equality between `zeroSet (F|_D + N_C)` and `{x | IsVariationalInequalitySol C F x}`
whenever $C \subseteq D$. -/
theorem zeroSet_vipOp_eq {D C : Set H} {F : H → H} (hCD : C ⊆ D) :
    MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (MonotoneOperator.ofFunOn D F)
          (VariationalAnalysis.convexNormalCone C)) =
      {x | GameTheory.IsVariationalInequalitySol C F x} := by
  ext x
  exact mem_zeroSet_vipOp_iff_isVariationalInequalitySol hCD

/-- Maximal monotonicity of $F|_D + N_C$ under assumptions B1–B2: $C \subseteq D$ nonempty closed
convex, $F$ monotone and $L$-Lipschitz continuous on $D$. -/
theorem isMaximalMonotone_vipOp [CompleteSpace H] {D C : Set H} {F : H → H} {L : ℝ}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hCD : C ⊆ D)
    (hF_mono : GameTheory.IsMonotoneOperatorOn D F) (hL : 0 < L)
    (hF_lip : ∀ ⦃x y : H⦄, x ∈ D → y ∈ D → ‖F x - F y‖ ≤ L * ‖x - y‖) :
    MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opAdd (MonotoneOperator.ofFunOn D F)
        (VariationalAnalysis.convexNormalCone C)) := by
  have hF_lipOn : LipschitzOnWith (Real.toNNReal L) F D := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal L hL.le, dist_eq_norm, dist_eq_norm]
    exact hF_lip hx hy
  have hB : MonotoneOperator.IsMaximalMonotone (VariationalAnalysis.convexNormalCone C) :=
    MonotoneOperator.isMaximalMonotone_convexNormalCone hC_ne hC_closed hC_conv
  have hdom : MonotoneOperator.effectiveDomain (VariationalAnalysis.convexNormalCone C) ⊆ C :=
    fun x ⟨_, hv⟩ ↦ (VariationalAnalysis.mem_convexNormalCone_iff.mp hv).1
  exact hB.opAdd_ofFunOn_of_continuousOn hC_closed hCD hF_mono hF_lipOn.continuousOn hdom

end VIPEquivalence

/-! ### Algorithm 2 (`alg:korp`): Strongly Convergent Inertial Korpelevich Method -/

section KorpDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Specification of sequences generated by Algorithm 2 (`alg:korp`), eqs. `(30)`–`(33)`. -/
def IsKorpSeq (C : Set H) (F : H → H) (σ L : ℝ) (α β : ℕ → ℝ) (x y yTilde q v : ℕ → H)
    (ε : ℕ → ℝ) : Prop :=
  0 < σ ∧ σ < 1 ∧ 0 < L ∧ ∀ k,
    0 ≤ α k ∧ 0 ≤ β k ∧
    let wTilde := MonotoneOperator.inertialTilde α β x k
    let w' := Metric.nearestPointProj C wTilde
    let lam := σ / L
    y k = Metric.nearestPointProj C (wTilde - lam • F w') ∧
    yTilde k = Metric.nearestPointProj C (wTilde - lam • F (y k)) ∧
    q k = lam⁻¹ • (wTilde - yTilde k) - F (y k) ∧
    v k = F (y k) + q k ∧
    ε k = ⟪q k, yTilde k - y k⟫_ℝ ∧
    x (k + 1) = Metric.nearestPointProj
      (proxSeparator (y k) (v k) (ε k) ∩ MonotoneOperator.haugazeauHalfspace (x 0) (x k)) (x 0)

/-- Definitional unfolding of `IsKorpSeq`. -/
theorem isKorpSeq_def (C : Set H) (F : H → H) (σ L : ℝ) (α β : ℕ → ℝ) (x y yTilde q v : ℕ → H)
    (ε : ℕ → ℝ) :
    IsKorpSeq C F σ L α β x y yTilde q v ε ↔
      0 < σ ∧ σ < 1 ∧ 0 < L ∧ ∀ k,
        0 ≤ α k ∧ 0 ≤ β k ∧
        let wTilde := MonotoneOperator.inertialTilde α β x k
        let w' := Metric.nearestPointProj C wTilde
        let lam := σ / L
        y k = Metric.nearestPointProj C (wTilde - lam • F w') ∧
        yTilde k = Metric.nearestPointProj C (wTilde - lam • F (y k)) ∧
        q k = lam⁻¹ • (wTilde - yTilde k) - F (y k) ∧
        v k = F (y k) + q k ∧
        ε k = ⟪q k, yTilde k - y k⟫_ℝ ∧
        x (k + 1) = Metric.nearestPointProj
          (proxSeparator (y k) (v k) (ε k) ∩ MonotoneOperator.haugazeauHalfspace (x 0) (x k))
          (x 0) := by
  rw [IsKorpSeq]

/-- Logical characterization of `IsKorpSeq`. -/
@[simp, grind =]
theorem isKorpSeq_iff {C : Set H} {F : H → H} {σ L : ℝ} {α β : ℕ → ℝ} {x y yTilde q v : ℕ → H}
    {ε : ℕ → ℝ} :
    IsKorpSeq C F σ L α β x y yTilde q v ε ↔
      0 < σ ∧ σ < 1 ∧ 0 < L ∧ ∀ k,
        0 ≤ α k ∧ 0 ≤ β k ∧
        let wTilde := MonotoneOperator.inertialTilde α β x k
        let w' := Metric.nearestPointProj C wTilde
        let lam := σ / L
        y k = Metric.nearestPointProj C (wTilde - lam • F w') ∧
        yTilde k = Metric.nearestPointProj C (wTilde - lam • F (y k)) ∧
        q k = lam⁻¹ • (wTilde - yTilde k) - F (y k) ∧
        v k = F (y k) + q k ∧
        ε k = ⟪q k, yTilde k - y k⟫_ℝ ∧
        x (k + 1) = Metric.nearestPointProj
          (proxSeparator (y k) (v k) (ε k) ∩ MonotoneOperator.haugazeauHalfspace (x 0) (x k))
          (x 0) := by
  rw [IsKorpSeq]

/-- Unconditional existence of infinite sequences evolved by Algorithm 2 (`alg:korp`) from any
starting point $x_0 \in \mathcal{H}$ and valid parameters $\sigma \in (0, 1)$, $L > 0$,
$\alpha_k, \beta_k \ge 0$. -/
theorem exists_korpSeq (C : Set H) (F : H → H) {σ L : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hL : 0 < L)
    (α β : ℕ → ℝ) (x₀ : H) (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k) :
    ∃ x y yTilde q v : ℕ → H, ∃ ε : ℕ → ℝ, x 0 = x₀ ∧ IsKorpSeq C F σ L α β x y yTilde q v ε := by
  let lam := σ / L
  let step : ℕ → H × H → H × H := fun k p ↦
    let xₖ := p.1
    let xPrev := p.2
    let wₖ := xₖ + α k • (xₖ - xPrev)
    let wTilde := wₖ + β k • (wₖ - x₀)
    let w' := Metric.nearestPointProj C wTilde
    let yₖ := Metric.nearestPointProj C (wTilde - lam • F w')
    let yTildeₖ := Metric.nearestPointProj C (wTilde - lam • F yₖ)
    let qₖ := lam⁻¹ • (wTilde - yTildeₖ) - F yₖ
    let vₖ := F yₖ + qₖ
    let εₖ := ⟪qₖ, yTildeₖ - yₖ⟫_ℝ
    let xNext := Metric.nearestPointProj
      (proxSeparator yₖ vₖ εₖ ∩ MonotoneOperator.haugazeauHalfspace x₀ xₖ) x₀
    (xNext, xₖ)
  let pair : ℕ → H × H := fun k ↦ Nat.rec (x₀, x₀) (fun j p ↦ step j p) k
  let x : ℕ → H := fun k ↦ (pair k).1
  have hx0 : x 0 = x₀ := rfl
  have hprev : ∀ k, (pair k).2 = x (k - 1) := fun k ↦ by
    cases k with
    | zero => rfl
    | succ k => rfl
  have hwTilde : ∀ k,
      MonotoneOperator.inertialTilde α β x k =
        (x k + α k • (x k - (pair k).2)) + β k • ((x k + α k • (x k - (pair k).2)) - x₀) := by
    intro k
    rw [MonotoneOperator.inertialTilde_apply, hx0, hprev k]
  let y : ℕ → H := fun k ↦
    Metric.nearestPointProj C
      (MonotoneOperator.inertialTilde α β x k -
        lam • F (Metric.nearestPointProj C (MonotoneOperator.inertialTilde α β x k)))
  let yTilde : ℕ → H := fun k ↦
    Metric.nearestPointProj C (MonotoneOperator.inertialTilde α β x k - lam • F (y k))
  let q : ℕ → H := fun k ↦ lam⁻¹ • (MonotoneOperator.inertialTilde α β x k - yTilde k) - F (y k)
  let v : ℕ → H := fun k ↦ F (y k) + q k
  let ε : ℕ → ℝ := fun k ↦ ⟪q k, yTilde k - y k⟫_ℝ
  refine ⟨x, y, yTilde, q, v, ε, hx0, ?_⟩
  rw [isKorpSeq_iff]
  refine ⟨hσ₀, hσ₁, hL, fun k ↦ ⟨hα k, hβ k, rfl, rfl, rfl, rfl, rfl, ?_⟩⟩
  change (step k (pair k)).1 = _
  dsimp only [step]
  rw [← hwTilde k, ← hx0]

end KorpDef

/-! ### Reduction to Algorithm 1, Convergence & Complexity (`pr:korp_sp`, `th:korp`, `rm:chris`) -/

section KorpAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Proposition 4.1 (`pr:korp_sp`): every sequence evolved by Algorithm 2 satisfies eq. `(34)` at
each iteration $k \ge 0$ and is therefore an instance of Algorithm 1 (`IsInertialPPASeq`) for
$T = F|_D + N_C$ with constant step size $\lambda_k \equiv \sigma / L$. -/
theorem pr_korp_sp {D C : Set H} {F : H → H} {σ L : ℝ} {α β : ℕ → ℝ}
    {x y yTilde q v : ℕ → H} {ε : ℕ → ℝ}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hCD : C ⊆ D)
    (hF_mono : GameTheory.IsMonotoneOperatorOn D F)
    (hF_lip : ∀ ⦃x y : H⦄, x ∈ D → y ∈ D → ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hseq : IsKorpSeq C F σ L α β x y yTilde q v ε) :
    (∀ k, v k ∈
        MonotoneOperator.opAdd (MonotoneOperator.ofFunOn D F)
          (MonotoneOperator.enlargement (ε k) (VariationalAnalysis.convexNormalCone C)) (y k)) ∧
      (∀ k, v k ∈
        MonotoneOperator.enlargement (ε k)
          (MonotoneOperator.opAdd (MonotoneOperator.ofFunOn D F)
            (VariationalAnalysis.convexNormalCone C))
          (y k)) ∧
      (∀ k, ‖(σ / L) • v k + y k - MonotoneOperator.inertialTilde α β x k‖ ^ 2 +
          2 * (σ / L) * ε k ≤
        σ ^ 2 * ‖y k - MonotoneOperator.inertialTilde α β x k‖ ^ 2) ∧
      IsInertialPPASeq
        (MonotoneOperator.opAdd (MonotoneOperator.ofFunOn D F)
          (VariationalAnalysis.convexNormalCone C))
        σ α β (fun _ ↦ σ / L) x y v ε := by
  obtain ⟨hσ₀, hσ₁, hL, hsteps⟩ := isKorpSeq_iff.mp hseq
  set lam : ℝ := σ / L
  have hlam_pos : 0 < lam := div_pos hσ₀ hL
  have hunp_univ : ∀ z : H, z ∈ Metric.unpSet C := fun z ↦
    Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv ▸ mem_univ z
  have h_all : ∀ k,
      v k ∈ MonotoneOperator.opAdd (MonotoneOperator.ofFunOn D F)
          (MonotoneOperator.enlargement (ε k) (VariationalAnalysis.convexNormalCone C)) (y k) ∧
        v k ∈ MonotoneOperator.enlargement (ε k)
          (MonotoneOperator.opAdd (MonotoneOperator.ofFunOn D F)
            (VariationalAnalysis.convexNormalCone C))
          (y k) ∧
        0 ≤ ε k ∧
        ‖lam • v k + y k - MonotoneOperator.inertialTilde α β x k‖ ^ 2 + 2 * lam * ε k ≤
          σ ^ 2 * ‖y k - MonotoneOperator.inertialTilde α β x k‖ ^ 2 := by
    intro k
    obtain ⟨hαk, hβk, hy_eq, hyT_eq, hq_eq, hv_eq, hε_eq, _⟩ := hsteps k
    set wTilde : H := MonotoneOperator.inertialTilde α β x k
    set w' : H := Metric.nearestPointProj C wTilde
    have hw'_C : w' ∈ C := Metric.nearestPointProj_mem_of_mem_unpSet (hunp_univ wTilde)
    have hy_C : y k ∈ C := hy_eq ▸ Metric.nearestPointProj_mem_of_mem_unpSet (hunp_univ _)
    have hyT_C : yTilde k ∈ C := hyT_eq ▸ Metric.nearestPointProj_mem_of_mem_unpSet (hunp_univ _)
    have hq_mem : q k ∈ VariationalAnalysis.convexNormalCone C (yTilde k) := by
      have hsub_nc :=
        VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hC_ne hC_closed hC_conv
          (wTilde - lam • F (y k))
      rw [← hyT_eq] at hsub_nc
      have hsmul := VariationalAnalysis.smul_mem_convexNormalCone (inv_nonneg.mpr hlam_pos.le)
        hsub_nc
      have hrew : lam⁻¹ • (wTilde - lam • F (y k) - yTilde k) = q k := by
        rw [hq_eq, show wTilde - lam • F (y k) - yTilde k = (wTilde - yTilde k) - lam • F (y k) by
          abel, smul_sub, inv_smul_smul₀ hlam_pos.ne']
      rwa [hrew] at hsmul
    have hq_enl :
        q k ∈ MonotoneOperator.enlargement (ε k)
          (VariationalAnalysis.convexNormalCone C) (y k) := by
      rw [hε_eq]
      exact mem_enlargement_convexNormalCone_of_mem hC_ne hC_closed hC_conv hq_mem hy_C
    have hε_nn : 0 ≤ ε k := by
      rw [hε_eq]
      have hin := (VariationalAnalysis.mem_convexNormalCone_iff.mp hq_mem).2 (y k) hy_C
      rw [show y k - yTilde k = -(yTilde k - y k) by abel, inner_neg_right] at hin
      linarith
    have hv_add : v k ∈ MonotoneOperator.opAdd (MonotoneOperator.ofFunOn D F)
        (MonotoneOperator.enlargement (ε k) (VariationalAnalysis.convexNormalCone C)) (y k) :=
      ⟨F (y k), ⟨hCD hy_C, rfl⟩, q k, hq_enl, hv_eq.symm⟩
    have hv_enl : v k ∈ MonotoneOperator.enlargement (ε k)
        (MonotoneOperator.opAdd (MonotoneOperator.ofFunOn D F)
          (VariationalAnalysis.convexNormalCone C)) (y k) := by
      have hF0 : F (y k) ∈ MonotoneOperator.enlargement 0 (MonotoneOperator.ofFunOn D F) (y k) := by
        rw [← MonotoneOperator.isSetMonotone_ofFunOn_iff] at hF_mono
        have hg : (y k, F (y k)) ∈ MonotoneOperator.graph (MonotoneOperator.ofFunOn D F) :=
          ⟨hCD hy_C, rfl⟩
        exact (pr_teps_c (MonotoneOperator.ofFunOn D F)).mp hF_mono hg
      have hsub := pr_teps_b (MonotoneOperator.ofFunOn D F)
        (VariationalAnalysis.convexNormalCone C) (y k) 0 (ε k)
      rw [zero_add] at hsub
      exact hsub ⟨F (y k), hF0, q k, hq_enl, hv_eq.symm⟩
    let pₖ : H := lam⁻¹ • (wTilde - y k) - F w'
    have hp_mem : pₖ ∈ VariationalAnalysis.convexNormalCone C (y k) := by
      have hsub_nc :=
        VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hC_ne hC_closed hC_conv
          (wTilde - lam • F w')
      rw [← hy_eq] at hsub_nc
      have hsmul := VariationalAnalysis.smul_mem_convexNormalCone (inv_nonneg.mpr hlam_pos.le)
        hsub_nc
      have hrew : lam⁻¹ • (wTilde - lam • F w' - y k) = pₖ := by
        dsimp only [pₖ]
        rw [show wTilde - lam • F w' - y k = (wTilde - y k) - lam • F w' by abel,
          smul_sub, inv_smul_smul₀ hlam_pos.ne']
      rwa [hrew] at hsmul
    have hp_in : ⟪pₖ, yTilde k - y k⟫_ℝ ≤ 0 :=
      (VariationalAnalysis.mem_convexNormalCone_iff.mp hp_mem).2 (yTilde k) hyT_C
    have hε_le : ε k ≤ ⟪q k - pₖ, yTilde k - y k⟫_ℝ := by
      rw [hε_eq, inner_sub_left]
      linarith
    have hres_eq : lam • v k + y k - wTilde = y k - yTilde k := by
      rw [hv_eq, hq_eq, smul_add, smul_sub, smul_inv_smul₀ hlam_pos.ne']
      abel
    have hdiff_eq : (y k - yTilde k) - lam • (q k - pₖ) = lam • (F (y k) - F w') := by
      have hq_lam : lam • q k = wTilde - yTilde k - lam • F (y k) := by
        rw [hq_eq, smul_sub, smul_inv_smul₀ hlam_pos.ne']
      have hp_lam : lam • pₖ = wTilde - y k - lam • F w' := by
        dsimp only [pₖ]
        rw [smul_sub, smul_inv_smul₀ hlam_pos.ne']
      rw [smul_sub, hq_lam, hp_lam, smul_sub]
      abel
    have hproj_y : Metric.nearestPointProj C (y k) = y k := by
      have hmp : y k ∈ Metric.metricProjSet C (y k) :=
        (Metric.mem_metricProjSet_iff_inner_le_zero hC_conv).mpr ⟨hy_C, fun _ _ ↦ by simp⟩
      exact (Metric.eq_nearestPointProj_of_mem_unpSet (hunp_univ (y k)) hmp).symm
    have hproj_dist : ‖y k - w'‖ ^ 2 ≤ ‖y k - wTilde‖ ^ 2 := by
      have hfe := proj_firmly_nonexpansive hC_ne hC_closed hC_conv (y k) wTilde
      rw [hproj_y] at hfe
      linarith [sq_nonneg ‖y k - y k - (wTilde - Metric.nearestPointProj C wTilde)‖]
    have hF_bound : ‖lam • (F (y k) - F w')‖ ^ 2 ≤ σ ^ 2 * ‖y k - wTilde‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hlam_pos.le, mul_pow]
      have hlip_sq : ‖F (y k) - F w'‖ ^ 2 ≤ (L * ‖y k - w'‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hF_lip (hCD hy_C) (hCD hw'_C)) 2
      have h1 : lam ^ 2 * ‖F (y k) - F w'‖ ^ 2 ≤ lam ^ 2 * (L * ‖y k - w'‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hlip_sq (sq_nonneg lam)
      have h2 : lam ^ 2 * (L * ‖y k - w'‖) ^ 2 = σ ^ 2 * ‖y k - w'‖ ^ 2 := by
        dsimp only [lam]
        field_simp [hL.ne']
      have h3 : σ ^ 2 * ‖y k - w'‖ ^ 2 ≤ σ ^ 2 * ‖y k - wTilde‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hproj_dist (sq_nonneg σ)
      linarith
    have hpol : ‖(y k - yTilde k) - lam • (q k - pₖ)‖ ^ 2 =
        ‖y k - yTilde k‖ ^ 2 + 2 * lam * ⟪q k - pₖ, yTilde k - y k⟫_ℝ +
          ‖lam • (q k - pₖ)‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right,
        show y k - yTilde k = -(yTilde k - y k) by abel, inner_neg_left, real_inner_comm]
      ring
    have hineq : ‖lam • v k + y k - wTilde‖ ^ 2 + 2 * lam * ε k ≤
        σ ^ 2 * ‖y k - wTilde‖ ^ 2 := by
      rw [hres_eq]
      have h1 : ‖y k - yTilde k‖ ^ 2 + 2 * lam * ε k ≤
          ‖y k - yTilde k‖ ^ 2 + 2 * lam * ⟪q k - pₖ, yTilde k - y k⟫_ℝ := by
        linarith [mul_le_mul_of_nonneg_left hε_le (by positivity : 0 ≤ 2 * lam)]
      have h2 : ‖y k - yTilde k‖ ^ 2 + 2 * lam * ⟪q k - pₖ, yTilde k - y k⟫_ℝ ≤
          ‖(y k - yTilde k) - lam • (q k - pₖ)‖ ^ 2 := by
        have hnn : 0 ≤ ‖lam • (q k - pₖ)‖ ^ 2 := sq_nonneg _
        linarith [hpol]
      rw [← hdiff_eq] at hF_bound
      linarith
    exact ⟨hv_add, hv_enl, hε_nn, hineq⟩
  refine ⟨fun k ↦ (h_all k).1, fun k ↦ (h_all k).2.1, fun k ↦ (h_all k).2.2.2, ?_⟩
  rw [isInertialPPASeq_iff]
  intro k
  obtain ⟨hαk, hβk, _, _, _, _, _, hx_eq⟩ := hsteps k
  refine ⟨hαk, hβk, ?_, hx_eq⟩
  rw [isApproxProxSol_iff]
  refine ⟨hσ₀.le, hσ₁, hlam_pos, (h_all k).2.2.1, (h_all k).2.1, ?_⟩
  have hle_ext : σ ^ 2 * ‖y k - MonotoneOperator.inertialTilde α β x k‖ ^ 2 ≤
      σ ^ 2 * (‖lam • v k‖ ^ 2 + ‖y k - MonotoneOperator.inertialTilde α β x k‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg σ)
  exact (h_all k).2.2.2.trans hle_ext

/-- Theorem 4.2 (`th:korp`, Strong convergence and iteration-complexity of Algorithm 2):
under assumptions B1–B3 and Assumption 3.2, $\{x_k\}$ and $\{y_k\}$ converge strongly to
$x^* = P_{\mathcal{S}}(x_0)$, and for every $k \ge 0$ there exists $j \le k$ satisfying
`(36)`–`(38)`. -/
theorem th_korp {D C : Set H} {F : H → H} {σ L : ℝ} {α β : ℕ → ℝ}
    {x y yTilde q v : ℕ → H} {ε : ℕ → ℝ}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hCD : C ⊆ D)
    (hF_mono : GameTheory.IsMonotoneOperatorOn D F) (hL : 0 < L)
    (hF_lip : ∀ ⦃x y : H⦄, x ∈ D → y ∈ D → ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hS_ne : {z | GameTheory.IsVariationalInequalitySol C F z}.Nonempty)
    (hseq : IsKorpSeq C F σ L α β x y yTilde q v ε) (hab : IsBoundedAndL2Inertial α β) :
    let S : Set H := {z | GameTheory.IsVariationalInequalitySol C F z}
    let d₀ : ℝ := ‖Metric.nearestPointProj S (x 0) - x 0‖
    let Ω : ℝ :=
      (1 + alphaBar α) * ((1 + betaBar β) * (1 + alphaBar α * (1 + betaBar β)) + sBar β)
    (Tendsto x atTop (𝓝 (Metric.nearestPointProj S (x 0))) ∧
      Tendsto y atTop (𝓝 (Metric.nearestPointProj S (x 0)))) ∧
    ∀ k, ∃ j ≤ k,
      v j ∈ MonotoneOperator.opAdd (MonotoneOperator.ofFunOn D F)
        (MonotoneOperator.enlargement (ε j) (VariationalAnalysis.convexNormalCone C)) (y j) ∧
      ‖v j‖ ≤
        (2 * d₀ * L / Real.sqrt ((k : ℝ) + 1)) * (Real.sqrt Ω / ((1 - σ ^ 2) * σ)) ∧
      ε j ≤
        (d₀ ^ 2 * L / ((k : ℝ) + 1)) * (4 * σ * Ω / (1 - σ ^ 2) ^ 2) := by
  intro S d₀ Ω
  have hT_max := isMaximalMonotone_vipOp hC_ne hC_closed hC_conv hCD hF_mono hL hF_lip
  have hzero_eq : MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (MonotoneOperator.ofFunOn D F)
        (VariationalAnalysis.convexNormalCone C)) = S := zeroSet_vipOp_eq hCD
  have hzero_ne : (MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (MonotoneOperator.ofFunOn D F)
        (VariationalAnalysis.convexNormalCone C))).Nonempty := hzero_eq ▸ hS_ne
  obtain ⟨hv_add, _, _, hppa⟩ := pr_korp_sp hC_ne hC_closed hC_conv hCD hF_mono hF_lip hseq
  obtain ⟨hσ₀, hσ₁, _, _⟩ := isKorpSeq_iff.mp hseq
  have hlam_pos : 0 < σ / L := div_pos hσ₀ hL
  have hconv := th_sconv hT_max hzero_ne hppa hab hlam_pos fun _ ↦ le_rfl
  rw [hzero_eq] at hconv
  refine ⟨hconv, fun k ↦ ?_⟩
  obtain ⟨j, hj_le, _, hj_v, hj_ε⟩ := th_pcom hT_max hzero_ne hppa hab hlam_pos (fun _ ↦ le_rfl) k
  have h1σ_pos : 0 < 1 - σ ^ 2 := by nlinarith
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine ⟨j, hj_le, hv_add j, ?_, ?_⟩
  · refine hj_v.trans_eq ?_
    dsimp only [d₀, Ω]
    rw [hzero_eq]
    field_simp [h1σ_pos.ne', hσ₀.ne', hL.ne', (Real.sqrt_pos.mpr hk_pos).ne']
  · refine hj_ε.trans_eq ?_
    dsimp only [d₀, Ω]
    rw [hzero_eq]
    field_simp [h1σ_pos.ne', hσ₀.ne', hL.ne', hk_pos.ne']

/-- Remark 4.3 (`rm:chris`): when $\beta_k \equiv 0$, Algorithm 2 achieves reduced pointwise bounds
and finds a triple $(y, v, \varepsilon)$ with $v \in (F + N_C^\varepsilon)(y)$ and
$\max\{\|v\|, \varepsilon\} \le \rho$ in explicit $O(\lceil \dots \rceil)$ iterations. -/
theorem rm_chris {D C : Set H} {F : H → H} {σ L : ℝ} {α β : ℕ → ℝ}
    {x y yTilde q v : ℕ → H} {ε : ℕ → ℝ}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hCD : C ⊆ D)
    (hF_mono : GameTheory.IsMonotoneOperatorOn D F) (hL : 0 < L)
    (hF_lip : ∀ ⦃x y : H⦄, x ∈ D → y ∈ D → ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hS_ne : {z | GameTheory.IsVariationalInequalitySol C F z}.Nonempty)
    (hseq : IsKorpSeq C F σ L α β x y yTilde q v ε)
    (hα_nn : ∀ k, 0 ≤ α k) (hα_bdd : BddAbove (Set.range α)) (hβ0 : ∀ k, β k = 0) :
    let S : Set H := {z | GameTheory.IsVariationalInequalitySol C F z}
    let d₀ : ℝ := ‖Metric.nearestPointProj S (x 0) - x 0‖
    (∀ k, ∃ j ≤ k,
      v j ∈ MonotoneOperator.opAdd (MonotoneOperator.ofFunOn D F)
        (MonotoneOperator.enlargement (ε j) (VariationalAnalysis.convexNormalCone C)) (y j) ∧
      ‖v j‖ ≤ 2 * (1 + alphaBar α) * d₀ * L / (Real.sqrt ((k : ℝ) + 1) * (1 - σ ^ 2) * σ) ∧
      ε j ≤ 4 * σ * (1 + alphaBar α) ^ 2 * d₀ ^ 2 * L / (((k : ℝ) + 1) * (1 - σ ^ 2) ^ 2)) ∧
    ∀ ρ : ℝ, 0 < ρ →
      let K : ℕ := Nat.ceil (((1 + alphaBar α) / (1 - σ ^ 2)) ^ 2 *
        max ((2 * d₀ * L / (σ * ρ)) ^ 2) (4 * σ * d₀ ^ 2 * L / ρ))
      ∃ j ≤ K,
        v j ∈ MonotoneOperator.opAdd (MonotoneOperator.ofFunOn D F)
          (MonotoneOperator.enlargement (ε j) (VariationalAnalysis.convexNormalCone C)) (y j) ∧
        max ‖v j‖ (ε j) ≤ ρ := by
  intro S d₀
  have hβ_eq : β = fun _ ↦ 0 := funext hβ0
  subst hβ_eq
  obtain ⟨hab, hbb, hsb, hΩ⟩ := rm_ab_zero_beta hα_nn hα_bdd
  obtain ⟨_, hk_bound⟩ := th_korp hC_ne hC_closed hC_conv hCD hF_mono hL hF_lip hS_ne hseq hab
  obtain ⟨hσ₀, hσ₁, _, _⟩ := isKorpSeq_iff.mp hseq
  have h1σ_pos : 0 < 1 - σ ^ 2 := by nlinarith
  have hα_sup_nn : 0 ≤ 1 + alphaBar α := by linarith [hab.alphaBar_nonneg]
  have hred : ∀ k, ∃ j ≤ k,
      v j ∈ MonotoneOperator.opAdd (MonotoneOperator.ofFunOn D F)
        (MonotoneOperator.enlargement (ε j) (VariationalAnalysis.convexNormalCone C)) (y j) ∧
      ‖v j‖ ≤ 2 * (1 + alphaBar α) * d₀ * L / (Real.sqrt ((k : ℝ) + 1) * (1 - σ ^ 2) * σ) ∧
      ε j ≤ 4 * σ * (1 + alphaBar α) ^ 2 * d₀ ^ 2 * L / (((k : ℝ) + 1) * (1 - σ ^ 2) ^ 2) := by
    intro k
    obtain ⟨j, hj_le, hj_mem, hj_v, hj_ε⟩ := hk_bound k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine ⟨j, hj_le, hj_mem, ?_, ?_⟩
    · refine hj_v.trans_eq ?_
      dsimp only [d₀, S]
      rw [hΩ, Real.sqrt_sq hα_sup_nn]
      field_simp [h1σ_pos.ne', hσ₀.ne', (Real.sqrt_pos.mpr hk_pos).ne']
    · refine hj_ε.trans_eq ?_
      dsimp only [d₀, S]
      rw [hΩ]
      field_simp [h1σ_pos.ne', hk_pos.ne']
  refine ⟨hred, fun ρ hρ ↦ ?_⟩
  intro K
  obtain ⟨j, hj_le, hj_mem, hj_v, hj_ε⟩ := hred K
  have hK_ge : ((1 + alphaBar α) / (1 - σ ^ 2)) ^ 2 *
      max ((2 * d₀ * L / (σ * ρ)) ^ 2) (4 * σ * d₀ ^ 2 * L / ρ) ≤ (K : ℝ) + 1 :=
    (Nat.le_ceil _).trans (by linarith)
  have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hv_le_ρ : ‖v j‖ ≤ ρ := by
    have hm : ((1 + alphaBar α) / (1 - σ ^ 2)) ^ 2 * (2 * d₀ * L / (σ * ρ)) ^ 2 ≤ (K : ℝ) + 1 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)).trans hK_ge
    have hsq : (2 * (1 + alphaBar α) * d₀ * L / ((1 - σ ^ 2) * σ * ρ)) ^ 2 ≤ (K : ℝ) + 1 := by
      refine le_trans (le_of_eq ?_) hm
      field_simp [h1σ_pos.ne', hσ₀.ne', hρ.ne']
    have hsqrt : 2 * (1 + alphaBar α) * d₀ * L / ((1 - σ ^ 2) * σ * ρ) ≤
        Real.sqrt ((K : ℝ) + 1) := by
      rw [← Real.sq_sqrt hK_pos.le] at hsq
      exact (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _)).2
    have hden1 : 0 < (1 - σ ^ 2) * σ * ρ := by positivity
    have hmul := (div_le_iff₀ hden1).mp hsqrt
    have hden2 : 0 < Real.sqrt ((K : ℝ) + 1) * (1 - σ ^ 2) * σ := by positivity
    exact hj_v.trans ((div_le_iff₀ hden2).mpr (by linarith))
  have hε_le_ρ : ε j ≤ ρ := by
    have hm : ((1 + alphaBar α) / (1 - σ ^ 2)) ^ 2 * (4 * σ * d₀ ^ 2 * L / ρ) ≤ (K : ℝ) + 1 :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)).trans hK_ge
    have hnum : 4 * σ * (1 + alphaBar α) ^ 2 * d₀ ^ 2 * L / (1 - σ ^ 2) ^ 2 ≤
        ((K : ℝ) + 1) * ρ := by
      have hmul := mul_le_mul_of_nonneg_right hm hρ.le
      refine le_trans (le_of_eq ?_) hmul
      field_simp [h1σ_pos.ne', hρ.ne']
    have hden : 0 < ((K : ℝ) + 1) * (1 - σ ^ 2) ^ 2 := by positivity
    have hbound : 4 * σ * (1 + alphaBar α) ^ 2 * d₀ ^ 2 * L / (((K : ℝ) + 1) * (1 - σ ^ 2) ^ 2) ≤
        ρ := by
      rw [div_le_iff₀ hden]
      have h1 : 4 * σ * (1 + alphaBar α) ^ 2 * d₀ ^ 2 * L / (1 - σ ^ 2) ^ 2 * (1 - σ ^ 2) ^ 2 =
          4 * σ * (1 + alphaBar α) ^ 2 * d₀ ^ 2 * L := by
        field_simp [h1σ_pos.ne']
      have h2 := mul_le_mul_of_nonneg_right hnum (sq_nonneg (1 - σ ^ 2))
      linarith
    exact hj_ε.trans hbound
  exact ⟨j, hj_le, hj_mem, max_le hv_le_ρ hε_le_ρ⟩

end KorpAnalysis

end Papers.arxiv_2407_03485
