module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \\ the Gauss-Green Formula\\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.CauchyFluxConsequences
import Mathlib.MeasureTheory.Measure.OuterMeasure
import Mathlib.MeasureTheory.OuterMeasure.Caratheodory
import Mathlib.MeasureTheory.OuterMeasure.OfFunction
import Mathlib.Topology.Connected.Basic
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Physical Balance Laws, Production Functionals, and Divergence-Form PDE Systems

This module formalizes Sections 12.1 and 12.2 (`\label{sec:conversionlaws}`, Equations 12.1–12.12
and Theorem 12.1, `main.tex` lines 4891–5031) of Gui-Qiang G. Chen, Christopher Irving, and Monica
Torres, *Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes*
(`arXiv:2410.09214v1`), under standard Lean axioms (Section 12.3 on entropy solutions is formalized
in `Papers.arxiv_2410_09214.ConservationLaws`).

## Main declarations & source correspondence

- **Section 12.1: Production functionals and Fuglede measure representation (`main.tex` lines
  4900–4929, Eqs. 12.1–12.4)**:
  `IsProductionFunctionalLiteral`, `exists_isProductionFunctionalLiteral_no_measure_dim_two`,
  `IsProductionFunctional`, `isProductionFunctional_of_signedMeasures`,
  `existsUnique_productionMeasure`, `IsPhysicalBalanceLaw`.
- **Section 12.2: Equivalence between physical balance laws and divergence-form PDEs (`main.tex`
  lines 4930–5026, Eqs. 12.5–12.12, Theorem 12.1)**:
  `IsMatrixExtendedDivMeasure`, `matrixDivMeasure`, `IsVectorCauchyFlux`,
  `constitutiveFluxField`, `constitutiveSourceMeasure`, `spaceTimeVec`, `spaceTimeFluxRow`,
  `spaceTimeConservationField`, `IsWeakSolutionConservationLaw`,
  `balance_law_iff_div_pde_system`, `representing_matrixExtendedDivMeasure_of_isVectorCauchyFlux`,
  `weak_rankine_hugoniot_matrixExtendedDivMeasure`.

## Formalization notes

- **Section 12.1 Fuglede open-set extension (`main.tex` lines 4911–4922, Eqs. 12.1–12.3)**:
  disjoint open additivity (12.1) and the Radon measure bound $|\mathcal{P}(U)| \le
  \widetilde{\mu}(U)$ (12.2) alone do not force $\mathcal{P}$ to extend to a measure $\sigma \in
  \mathcal{M}(\Omega; \mathbb{R}^N)$ satisfying $\mathcal{P}(U) = \sigma(U)$ on open $U \Subset
  \Omega$: on $\Omega = (0, 1)^2 \subset \mathbb{R}^2$ ($n = 2 \ge 2$) with $\widetilde{\mu} =
  \delta_{(1/3, 1/2)} + \delta_{(2/3, 1/2)}$, the connected-component indicator $\mathcal{P}(U) :=
  1$ when $(1/3, 1/2), (2/3, 1/2)$ lie in the same connected component of $U$ (and $0$ otherwise)
  satisfies (12.1)–(12.2) yet admits no representing signed measure
  (`exists_isProductionFunctionalLiteral_no_measure_dim_two`). Adding $\widetilde{\mu}$-null
  boundary excision (`IsProductionFunctional`, which holds automatically for every signed measure
  and every Cauchy flux balance functional) yields existence, uniqueness, and $\sigma \ll
  \widetilde{\mu}$ (`existsUnique_productionMeasure`).
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory MeasureTheory.Measure Metric Set
  TopologicalSpace
open scoped ContDiff Distributions ENNReal MeasureTheory NNReal RealInnerProductSpace Topology
  Papers.arxiv_2410_09214

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

/-! ### 1. Section 12.1: Production Functionals and Fuglede Measure Representation -/

section ProductionFunctionals

variable {n N : ℕ}

/-- **Literal production functional** (`main.tex` lines 4909–4915, Eqs. 12.1–12.2 verbatim):
a functional $\mathcal{P}$ on open sets $U \Subset \Omega$ taking values in $\mathbb{R}^N$,
additive on disjoint open $U_1, U_2 \Subset \Omega$ and bounded by $\widetilde{\mu}(U)$ for a
finite Radon measure $\widetilde{\mu}$ concentrated on $\Omega$. -/
def IsProductionFunctionalLiteral (Ω : Set (Euc (Fin n))) (μ_tilde : Measure (Euc (Fin n)))
    (P : Set (Euc (Fin n)) → Euc (Fin N)) : Prop :=
  IsOpen Ω ∧ IsMeasureConcentratedOn μ_tilde Ω ∧ IsFiniteMeasure μ_tilde ∧
  (∀ U₁ U₂, IsOpen U₁ → IsOpen U₂ → IsCompactlyContained U₁ Ω → IsCompactlyContained U₂ Ω →
    Disjoint U₁ U₂ → P (U₁ ∪ U₂) = P U₁ + P U₂) ∧
  ∀ U, IsOpen U → IsCompactlyContained U Ω → ‖P U‖ ≤ μ_tilde.real U

theorem isProductionFunctionalLiteral_def (Ω : Set (Euc (Fin n)))
    (μ_tilde : Measure (Euc (Fin n))) (P : Set (Euc (Fin n)) → Euc (Fin N)) :
    IsProductionFunctionalLiteral Ω μ_tilde P =
      (IsOpen Ω ∧ IsMeasureConcentratedOn μ_tilde Ω ∧ IsFiniteMeasure μ_tilde ∧
        (∀ U₁ U₂, IsOpen U₁ → IsOpen U₂ → IsCompactlyContained U₁ Ω →
          IsCompactlyContained U₂ Ω → Disjoint U₁ U₂ → P (U₁ ∪ U₂) = P U₁ + P U₂) ∧
        ∀ U, IsOpen U → IsCompactlyContained U Ω → ‖P U‖ ≤ μ_tilde.real U) := (rfl)

@[grind =] theorem isProductionFunctionalLiteral_iff {Ω : Set (Euc (Fin n))}
    {μ_tilde : Measure (Euc (Fin n))} {P : Set (Euc (Fin n)) → Euc (Fin N)} :
    IsProductionFunctionalLiteral Ω μ_tilde P ↔
      IsOpen Ω ∧ IsMeasureConcentratedOn μ_tilde Ω ∧ IsFiniteMeasure μ_tilde ∧
      (∀ U₁ U₂, IsOpen U₁ → IsOpen U₂ → IsCompactlyContained U₁ Ω →
        IsCompactlyContained U₂ Ω → Disjoint U₁ U₂ → P (U₁ ∪ U₂) = P U₁ + P U₂) ∧
      ∀ U, IsOpen U → IsCompactlyContained U Ω → ‖P U‖ ≤ μ_tilde.real U := Iff.rfl

private lemma connectedComponentIn_union_disjoint_open {α : Type*} [TopologicalSpace α]
    {U₁ U₂ : Set α} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hd : Disjoint U₁ U₂) {x : α}
    (hx : x ∈ U₁) : connectedComponentIn (U₁ ∪ U₂) x = connectedComponentIn U₁ x := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono x subset_union_left)
  have hsub_U₁ : connectedComponentIn (U₁ ∪ U₂) x ⊆ U₁ := fun y hy ↦ by
    rcases connectedComponentIn_subset (U₁ ∪ U₂) x hy with hy₁ | hy₂
    · exact hy₁
    · exfalso
      obtain ⟨z, hzC, hz₁, hz₂⟩ := isPreconnected_connectedComponentIn U₁ U₂ hU₁ hU₂
        (connectedComponentIn_subset (U₁ ∪ U₂) x)
        ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩ ⟨y, hy, hy₂⟩
      exact disjoint_left.mp hd hz₁ hz₂
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (Or.inl hx)) hsub_U₁

/-- **Two-dimensional counterexample ($n = 2 \ge 2$) to literal Fuglede open-set extension**
(`main.tex` lines 4911–4922, Eqs. 12.1–12.3): on $\Omega = (0, 1)^2 \subset \mathbb{R}^2$, there
exist a finite Radon measure $\widetilde{\mu}$ concentrated on $\Omega$ and a functional
$\mathcal{P} : \mathcal{P}(\mathbb{R}^2) \to \mathbb{R}^1$ satisfying literal Eqs. (12.1)–(12.2),
yet no vector/signed measure $\sigma$ satisfies $\mathcal{P}(U) = \sigma(U)$ for all open
$U \Subset \Omega$. -/
theorem exists_isProductionFunctionalLiteral_no_measure_dim_two :
    let Ω : Set (Euc (Fin 2)) := {y | y.ofLp 0 ∈ Ioo 0 1 ∧ y.ofLp 1 ∈ Ioo 0 1}
    ∃ (μ_tilde : Measure (Euc (Fin 2))) (P : Set (Euc (Fin 2)) → Euc (Fin 1)),
      IsProductionFunctionalLiteral Ω μ_tilde P ∧
      ¬ ∃ σ : Fin 1 → SignM 2,
        ∀ U, IsOpen U → IsCompactlyContained U Ω →
          P U = WithLp.toLp 2 (fun i ↦ σ i U) := by
  intro Ω
  have hΩ : IsOpen Ω :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)
  let p₀ : Euc (Fin 2) := !₂[1 / 3, 1 / 2]
  let p₁ : Euc (Fin 2) := !₂[2 / 3, 1 / 2]
  have hp₀ : p₀ ∈ Ω := ⟨by norm_num [p₀], by norm_num [p₀]⟩
  have hp₁ : p₁ ∈ Ω := ⟨by norm_num [p₁], by norm_num [p₁]⟩
  let μ_tilde : Measure (Euc (Fin 2)) := Measure.dirac p₀ + Measure.dirac p₁
  have hμ_fin : IsFiniteMeasure μ_tilde := inferInstance
  have hμ_conc : IsMeasureConcentratedOn μ_tilde Ω := by
    rw [isMeasureConcentratedOn_iff, add_apply,
      Measure.dirac_apply' p₀ hΩ.measurableSet.compl,
      Measure.dirac_apply' p₁ hΩ.measurableSet.compl,
      indicator_of_notMem (not_not_intro hp₀), indicator_of_notMem (not_not_intro hp₁), add_zero]
  classical
  let e₀ : Euc (Fin 1) := EuclideanSpace.single 0 1
  let P : Set (Euc (Fin 2)) → Euc (Fin 1) := fun U ↦
    if p₀ ∈ U ∧ p₁ ∈ connectedComponentIn U p₀ then e₀ else 0
  refine ⟨μ_tilde, P, isProductionFunctionalLiteral_iff.mpr ⟨hΩ, hμ_conc, hμ_fin, ?_, ?_⟩, ?_⟩
  · intro U₁ U₂ hU₁ hU₂ _ _ hd
    by_cases hp₀₁ : p₀ ∈ U₁
    · have hp₀₂ : p₀ ∉ U₂ := disjoint_left.mp hd hp₀₁
      have hp₀u : p₀ ∈ U₁ ∪ U₂ := Or.inl hp₀₁
      have hcc := connectedComponentIn_union_disjoint_open hU₁ hU₂ hd hp₀₁
      simp only [P, hp₀₁, hp₀₂, hp₀u, hcc, false_and, ↓reduceIte, add_zero]
    · by_cases hp₀₂ : p₀ ∈ U₂
      · have hp₀u : p₀ ∈ U₁ ∪ U₂ := Or.inr hp₀₂
        have hcc : connectedComponentIn (U₁ ∪ U₂) p₀ = connectedComponentIn U₂ p₀ := by
          rw [union_comm]
          exact connectedComponentIn_union_disjoint_open hU₂ hU₁ hd.symm hp₀₂
        simp only [P, hp₀₁, hp₀₂, hp₀u, hcc, false_and, ↓reduceIte, zero_add]
      · have hp₀u : p₀ ∉ U₁ ∪ U₂ := fun h ↦ h.elim hp₀₁ hp₀₂
        simp only [P, hp₀₁, hp₀₂, hp₀u, false_and, ↓reduceIte, add_zero]
  · intro U hU _
    by_cases hcond : p₀ ∈ U ∧ p₁ ∈ connectedComponentIn U p₀
    · have he₀_norm : ‖e₀‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [e₀, EuclideanSpace.single]
      rw [show P U = e₀ from ite_eq_left hcond, he₀_norm]
      have hle : (1 : ℝ≥0∞) ≤ μ_tilde U := by
        rw [add_apply, Measure.dirac_apply' p₀ hU.measurableSet, indicator_of_mem hcond.1]
        exact self_le_add_right 1 _
      have htr := ENNReal.toReal_mono (measure_ne_top μ_tilde U) hle
      simpa only [ENNReal.toReal_one, Measure.real] using htr
    · simp only [P, hcond, ↓reduceIte, norm_zero]
      exact measureReal_nonneg
  · rintro ⟨σ, hσ⟩
    let W₁ : Set (Euc (Fin 2)) :=
      {y | y.ofLp 0 ∈ Ioo (1 / 6) (1 / 2) ∧ y.ofLp 1 ∈ Ioo (1 / 4) (3 / 4)}
    let W₂ : Set (Euc (Fin 2)) :=
      {y | y.ofLp 0 ∈ Ioo (5 / 12) (5 / 6) ∧ y.ofLp 1 ∈ Ioo (1 / 4) (3 / 4)}
    let W : Set (Euc (Fin 2)) :=
      {y | y.ofLp 0 ∈ Ioo (1 / 6) (5 / 6) ∧ y.ofLp 1 ∈ Ioo (1 / 4) (3 / 4)}
    have hrect_open (a b c d : ℝ) :
        IsOpen {y : Euc (Fin 2) | y.ofLp 0 ∈ Ioo a b ∧ y.ofLp 1 ∈ Ioo c d} :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)
    have hrect_cc (a b c d : ℝ) (ha : 0 < a) (hb : b < 1) (hc : 0 < c) (hd : d < 1) :
        IsCompactlyContained {y : Euc (Fin 2) | y.ofLp 0 ∈ Ioo a b ∧ y.ofLp 1 ∈ Ioo c d} Ω := by
      let K : Set (Euc (Fin 2)) := closedBall 0 2 ∩
        {y : Euc (Fin 2) | y.ofLp 0 ∈ Icc a b ∧ y.ofLp 1 ∈ Icc c d}
      have hK_closed : IsClosed K := isClosed_closedBall.inter
        ((isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
          (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous))
      have hK_cpt : IsCompact K := isCompact_closedBall 0 2 |>.inter_right
        ((isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
          (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous))
      have hsub_K : {y : Euc (Fin 2) | y.ofLp 0 ∈ Ioo a b ∧ y.ofLp 1 ∈ Ioo c d} ⊆ K :=
        fun y ⟨hy0, hy1⟩ ↦ ⟨by
          rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
          have h0 : |y.ofLp 0| ≤ 1 := abs_le.mpr ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
          have h1 : |y.ofLp 1| ≤ 1 := abs_le.mpr ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          simp only [Real.norm_eq_abs, sq_abs]
          have h0s : y.ofLp 0 ^ 2 ≤ 1 := by nlinarith [abs_le.mp h0]
          have h1s : y.ofLp 1 ^ 2 ≤ 1 := by nlinarith [abs_le.mp h1]
          linarith,
          ⟨Ioo_subset_Icc_self hy0, Ioo_subset_Icc_self hy1⟩⟩
      have hK_Ω : K ⊆ Ω := fun y ⟨_, hy0, hy1⟩ ↦
        ⟨⟨lt_of_lt_of_le ha hy0.1, lt_of_le_of_lt hy0.2 hb⟩,
          ⟨lt_of_lt_of_le hc hy1.1, lt_of_le_of_lt hy1.2 hd⟩⟩
      exact isCompactlyContained_iff.mpr
        ⟨hK_cpt.of_isClosed_subset isClosed_closure (closure_minimal hsub_K hK_closed),
          (closure_minimal hsub_K hK_closed).trans hK_Ω⟩
    have hW₁_open : IsOpen W₁ := hrect_open _ _ _ _
    have hW₂_open : IsOpen W₂ := hrect_open _ _ _ _
    have hW_open : IsOpen W := hrect_open _ _ _ _
    have hW₁_cc : IsCompactlyContained W₁ Ω := hrect_cc _ _ _ _ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hW₂_cc : IsCompactlyContained W₂ Ω := hrect_cc _ _ _ _ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hW_cc : IsCompactlyContained W Ω := hrect_cc _ _ _ _ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hunion : W₁ ∪ W₂ = W := by
      ext y; simp only [W₁, W₂, W, mem_union, Set.mem_ofPred_eq, mem_Ioo]
      exact ⟨fun h ↦ h.elim (fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, by linarith⟩, h3⟩)
        (fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, h2⟩, h3⟩),
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ (lt_or_ge (y.ofLp 0) (1 / 2)).imp
          (fun hlt ↦ ⟨⟨h1, hlt⟩, h3⟩) (fun hge ↦ ⟨⟨by linarith, h2⟩, h3⟩)⟩
    have hp₁_not_W₁ : p₁ ∉ W₁ := fun h ↦ by norm_num [W₁, p₁] at h
    have hp₀_not_W₂ : p₀ ∉ W₂ := fun h ↦ by norm_num [W₂, p₀] at h
    have hp₀_not_inter : p₀ ∉ W₁ ∩ W₂ := fun h ↦ hp₀_not_W₂ h.2
    have hPW₁ : P W₁ = 0 := by
      have hnot : ¬ (p₀ ∈ W₁ ∧ p₁ ∈ connectedComponentIn W₁ p₀) := fun ⟨_, hm⟩ ↦
        hp₁_not_W₁ (connectedComponentIn_subset W₁ p₀ hm)
      simp only [P, hnot, ↓reduceIte]
    have hPW₂ : P W₂ = 0 := by simp only [P, hp₀_not_W₂, false_and, ↓reduceIte]
    have hPinter : P (W₁ ∩ W₂) = 0 := by simp only [P, hp₀_not_inter, false_and, ↓reduceIte]
    have hW_conv : Convex ℝ W := by
      have hconv_Ioo {l u s t a b : ℝ} (hs : s ∈ Ioo l u) (ht : t ∈ Ioo l u)
          (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : a * s + b * t ∈ Ioo l u := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using ht
        · have hal : a * l + b * l = l := by rw [← add_mul, hab, one_mul]
          have hau : a * u + b * u = u := by rw [← add_mul, hab, one_mul]
          exact ⟨by linarith [mul_lt_mul_of_pos_left hs.1 ha',
              mul_le_mul_of_nonneg_left ht.1.le hb],
            by linarith [mul_lt_mul_of_pos_left hs.2 ha',
              mul_le_mul_of_nonneg_left ht.2.le hb]⟩
      intro x hx y hy a b ha hb hab
      simp only [W, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨hconv_Ioo hx.1 hy.1 ha hb hab, hconv_Ioo hx.2 hy.2 ha hb hab⟩
    have hp₀_W : p₀ ∈ W := ⟨by norm_num [p₀], by norm_num [p₀]⟩
    have hp₁_W : p₁ ∈ W := ⟨by norm_num [p₁], by norm_num [p₁]⟩
    have hPW : P W = e₀ := by
      have hcc : connectedComponentIn W p₀ = W := hW_conv.isPreconnected.connectedComponentIn hp₀_W
      simp only [P, hp₀_W, hcc, hp₁_W, and_self, ↓reduceIte]
    have he1 := congrArg (fun v : Euc (Fin 1) ↦ v.ofLp 0) (hσ W₁ hW₁_open hW₁_cc)
    have he2 := congrArg (fun v : Euc (Fin 1) ↦ v.ofLp 0) (hσ W₂ hW₂_open hW₂_cc)
    have heI := congrArg (fun v : Euc (Fin 1) ↦ v.ofLp 0)
      (hσ (W₁ ∩ W₂) (hW₁_open.inter hW₂_open) (hW₁_cc.mono_left inter_subset_left))
    have heU := congrArg (fun v : Euc (Fin 1) ↦ v.ofLp 0) (hσ W hW_open hW_cc)
    rw [hPW₁] at he1; rw [hPW₂] at he2; rw [hPinter] at heI; rw [hPW] at heU
    have hmeas_add : σ 0 W + σ 0 (W₁ ∩ W₂) = σ 0 W₁ + σ 0 W₂ := by
      rw [← hunion,
        show W₁ ∪ W₂ = W₁ ∪ (W₂ \ W₁) by ext x; simp only [mem_union, Set.mem_sdiff]; tauto,
        (σ 0).of_union disjoint_sdiff_self_right hW₁_open.measurableSet
          (hW₂_open.measurableSet.diff hW₁_open.measurableSet)]
      have hW₂_split : σ 0 W₂ = σ 0 (W₁ ∩ W₂) + σ 0 (W₂ \ W₁) := by
        conv_lhs => rw [show W₂ = W₁ ∩ W₂ ∪ (W₂ \ W₁) by
          ext x; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto]
        exact (σ 0).of_union (disjoint_sdiff_self_right.mono_left inter_subset_left)
          (hW₁_open.inter hW₂_open).measurableSet
          (hW₂_open.measurableSet.diff hW₁_open.measurableSet)
      linarith
    have he₀0 : e₀.ofLp 0 = 1 := by simp [e₀, EuclideanSpace.single]
    change (0 : ℝ) = σ 0 W₁ at he1
    change (0 : ℝ) = σ 0 W₂ at he2
    change (0 : ℝ) = σ 0 (W₁ ∩ W₂) at heI
    change e₀.ofLp 0 = σ 0 W at heU
    linarith

/-- **Production functional** (`main.tex` lines 4909–4922, Eqs. 12.1–12.3, repaired with
$\widetilde{\mu}$-null boundary excision): a literal production functional satisfying
$\mathcal{P}(U) = \mathcal{P}(U \cap V) + \mathcal{P}(U \setminus \overline{V})$ whenever
$U, V \Subset \Omega$ are open and $\widetilde{\mu}(U \cap \partial V) = 0$. -/
def IsProductionFunctional (Ω : Set (Euc (Fin n))) (μ_tilde : Measure (Euc (Fin n)))
    (P : Set (Euc (Fin n)) → Euc (Fin N)) : Prop :=
  IsProductionFunctionalLiteral Ω μ_tilde P ∧
  ∀ U V, IsOpen U → IsOpen V → IsCompactlyContained U Ω → IsCompactlyContained V Ω →
    μ_tilde (U ∩ frontier V) = 0 → P U = P (U ∩ V) + P (U \ closure V)

theorem isProductionFunctional_def (Ω : Set (Euc (Fin n))) (μ_tilde : Measure (Euc (Fin n)))
    (P : Set (Euc (Fin n)) → Euc (Fin N)) :
    IsProductionFunctional Ω μ_tilde P =
      (IsProductionFunctionalLiteral Ω μ_tilde P ∧
        ∀ U V, IsOpen U → IsOpen V → IsCompactlyContained U Ω → IsCompactlyContained V Ω →
          μ_tilde (U ∩ frontier V) = 0 → P U = P (U ∩ V) + P (U \ closure V)) := (rfl)

@[grind =] theorem isProductionFunctional_iff {Ω : Set (Euc (Fin n))}
    {μ_tilde : Measure (Euc (Fin n))} {P : Set (Euc (Fin n)) → Euc (Fin N)} :
    IsProductionFunctional Ω μ_tilde P ↔
      IsProductionFunctionalLiteral Ω μ_tilde P ∧
      ∀ U V, IsOpen U → IsOpen V → IsCompactlyContained U Ω → IsCompactlyContained V Ω →
        μ_tilde (U ∩ frontier V) = 0 → P U = P (U ∩ V) + P (U \ closure V) := Iff.rfl

private lemma signedMeasure_apply_eq_zero_of_variation_zero {σ : SignM n} {E : Set (Euc (Fin n))}
    (h0 : σ.variation E = 0) : σ E = 0 :=
  eNorm_eq_zero.mp <| nonpos_iff_eq_zero.mp <| (σ.eNorm_measure_le_variation E).trans_eq h0

private lemma abs_signedMeasure_apply_le_variation_real (σ : SignM n) (E : Set (Euc (Fin n))) :
    |σ E| ≤ σ.variation.real E := by
  have htr := ENNReal.toReal_mono (measure_ne_top σ.variation E) (σ.eNorm_measure_le_variation E)
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real] at htr

private lemma finset_sum_measure_apply {ι : Type*} (s : Finset ι)
    (m : ι → Measure (Euc (Fin n))) (B : Set (Euc (Fin n))) :
    (∑ i ∈ s, m i) B = ∑ i ∈ s, m i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Every $\sigma \in \mathcal{M}(\Omega; \mathbb{R}^N)$ satisfying $\sum_i |\sigma_i| \le
\widetilde{\mu}$
defines a genuine `IsProductionFunctional` via $\mathcal{P}(U) := \sigma(U)$. -/
theorem isProductionFunctional_of_signedMeasures {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ_tilde : Measure (Euc (Fin n))} [IsFiniteMeasure μ_tilde]
    (hμ_conc : IsMeasureConcentratedOn μ_tilde Ω) {σ : Fin N → SignM n}
    (hvar_le : ∑ i : Fin N, (σ i).variation ≤ μ_tilde) :
    IsProductionFunctional Ω μ_tilde (fun U ↦ WithLp.toLp 2 (fun i ↦ σ i U)) := by
  have hvar_i (i : Fin N) : (σ i).variation ≤ μ_tilde := fun s ↦ by
    refine le_trans ?_ (hvar_le s)
    rw [finset_sum_measure_apply]
    exact Finset.single_le_sum (f := fun j ↦ (σ j).variation s) (fun _ _ ↦ zero_le)
      (Finset.mem_univ i)
  refine isProductionFunctional_iff.mpr ⟨isProductionFunctionalLiteral_iff.mpr
    ⟨hΩ, hμ_conc, inferInstance, ?_, ?_⟩, ?_⟩
  · intro U₁ U₂ hU₁ hU₂ _ _ hd
    ext i
    exact (σ i).of_union hd hU₁.measurableSet hU₂.measurableSet
  · intro U hU _
    have hsum_le : ∑ i : Fin N, |σ i U| ≤ μ_tilde.real U := by
      have h1 : ∑ i : Fin N, |σ i U| ≤ ∑ i : Fin N, (σ i).variation.real U :=
        Finset.sum_le_sum fun i _ ↦ abs_signedMeasure_apply_le_variation_real (σ i) U
      refine h1.trans ?_
      have h2 : (∑ i : Fin N, (σ i).variation U) ≤ μ_tilde U := by
        simpa only [finset_sum_measure_apply] using hvar_le U
      have htr := ENNReal.toReal_mono (measure_ne_top μ_tilde U) h2
      rw [ENNReal.toReal_sum (fun i _ ↦ measure_ne_top (σ i).variation U)] at htr
      exact htr
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨measureReal_nonneg, ?_⟩
    have hsq : ∑ i : Fin N, ‖σ i U‖ ^ 2 ≤ (∑ i : Fin N, |σ i U|) ^ 2 := by
      simpa only [Real.norm_eq_abs] using
        Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun i _ ↦ abs_nonneg (σ i U)
    exact hsq.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_le 2)
  · intro U V hU hV _ _ h0
    ext i
    have hpart : U = U ∩ V ∪ U ∩ frontier V ∪ (U \ closure V) := by
      ext x
      simp only [mem_union, mem_inter_iff, Set.mem_sdiff, hV.frontier_eq]
      exact ⟨fun hxU ↦ (em (x ∈ V)).elim (fun hxV ↦ Or.inl (Or.inl ⟨hxU, hxV⟩)) fun hxV ↦
        (em (x ∈ closure V)).elim (fun hxcl ↦ Or.inl (Or.inr ⟨hxU, hxcl, hxV⟩))
          (fun hxcl ↦ Or.inr ⟨hxU, hxcl⟩),
        fun h ↦ h.elim (fun h' ↦ h'.elim And.left And.left) And.left⟩
    have hd1 : Disjoint (U ∩ V) (U ∩ frontier V) :=
      disjoint_left.mpr fun _ ⟨_, hxV⟩ ⟨_, hxfr⟩ ↦ (hV.frontier_eq ▸ hxfr).2 hxV
    have hd2 : Disjoint (U ∩ V ∪ U ∩ frontier V) (U \ closure V) :=
      disjoint_left.mpr fun _ h ⟨_, hxcl⟩ ↦ hxcl <| h.elim
        (fun ⟨_, hxV⟩ ↦ subset_closure hxV) (fun ⟨_, hxfr⟩ ↦ frontier_subset_closure hxfr)
    have hfr0 : σ i (U ∩ frontier V) = 0 :=
      signedMeasure_apply_eq_zero_of_variation_zero
        (nonpos_iff_eq_zero.mp ((hvar_i i (U ∩ frontier V)).trans_eq h0))
    have hm1 : MeasurableSet (U ∩ V) := hU.measurableSet.inter hV.measurableSet
    have hm2 : MeasurableSet (U ∩ frontier V) :=
      hU.measurableSet.inter isClosed_frontier.measurableSet
    have hm3 : MeasurableSet (U \ closure V) := hU.measurableSet.diff isClosed_closure.measurableSet
    simp only [PiLp.add_apply]
    change σ i U = σ i (U ∩ V) + σ i (U \ closure V)
    conv_lhs => rw [hpart]
    rw [(σ i).of_union hd2 (hm1.union hm2) hm3, (σ i).of_union hd1 hm1 hm2, hfr0, add_zero]

private lemma exists_exhaustionDomain_frontier_null {μ : Measure (Euc (Fin n))}
    [IsFiniteMeasure μ] {W : Set (Euc (Fin n))} (hW : IsOpen W) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) : ∃ δ ∈ Ioo a b, μ (frontier (exhaustionDomain W δ)) = 0 := by
  let S : Set {r : ℝ // 0 < r} := {r | μ (frontier (exhaustionDomain W r.1)) ≠ 0}
  have hdisj : Pairwise (Disjoint on fun r : {r : ℝ // 0 < r} ↦
      frontier (exhaustionDomain W r.1)) := by
    intro r₁ r₂ hne
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hgt
    · refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      dsimp only at hx₁ hx₂
      rw [(isOpen_exhaustionDomain hW r₁.1).frontier_eq] at hx₁
      exact hx₁.2 ((isCompactlyContained_exhaustionDomain_of_lt hW r₁.2 hlt).closure_subset
        (frontier_subset_closure hx₂))
    · refine (disjoint_left.mpr fun x hx₂ hx₁ ↦ ?_).symm
      dsimp only at hx₁ hx₂
      rw [(isOpen_exhaustionDomain hW r₂.1).frontier_eq] at hx₂
      exact hx₂.2 ((isCompactlyContained_exhaustionDomain_of_lt hW r₂.2 hgt).closure_subset
        (frontier_subset_closure hx₁))
  have hcnt_sub : S.Countable :=
    (Measure.countable_meas_pos_of_disjoint_iUnion
      (fun _ ↦ isClosed_frontier.measurableSet) hdisj).mono
      fun _ hne ↦ pos_iff_ne_zero.mpr hne
  by_contra! hall
  have hsub_img : Ioo a b ⊆ Subtype.val '' S := fun δ hδI ↦
    Set.mem_image_of_mem Subtype.val (show (⟨δ, ha.trans hδI.1⟩ : {r : ℝ // 0 < r}) ∈ S from
      hall δ hδI)
  have hvol0 : volume (Ioo a b) = 0 :=
    ((hcnt_sub.image Subtype.val).mono hsub_img).measure_zero volume
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
  linarith

private lemma exists_exhaustionDomain_diff_lt_and_frontier_null {μ : Measure (Euc (Fin n))}
    [IsFiniteMeasure μ] {V : Set (Euc (Fin n))} (hV : IsOpen V) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, μ (frontier (exhaustionDomain V δ)) = 0 ∧
      μ.real (V \ exhaustionDomain V δ) < ε := by
  let E : ℕ → Set (Euc (Fin n)) := fun k ↦ V \ exhaustionDomain V (1 / ((k : ℝ) + 1))
  have hE_meas (k : ℕ) : MeasurableSet (E k) :=
    hV.measurableSet.diff (isOpen_exhaustionDomain hV _).measurableSet
  have hE_anti : Antitone E := fun i j hij ↦
    sdiff_subset_sdiff subset_rfl (exhaustionDomain_antitoneOn V (by positivity)
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)))
  have hE_inter : (⋂ k, E k) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have hxV : x ∈ V := (mem_iInter.mp hx 0).1
    obtain ⟨r, hr_pos, hxr⟩ := mem_iUnion₂.mp (biUnion_exhaustionDomain_pos hV ▸ hxV)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr_pos
    exact (mem_iInter.mp hx k).2 (exhaustionDomain_antitoneOn V (by positivity) hk.le hxr)
  have htend : Tendsto (fun k ↦ μ.real (E k)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (s := E) (fun k ↦ (hE_meas k).nullMeasurableSet)
      hE_anti ⟨0, measure_ne_top μ (E 0)⟩
    rw [hE_inter, measure_empty] at ht
    simpa only [Measure.real, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).2 ε hε).exists
  let b : ℝ := 1 / ((k : ℝ) + 1)
  have hb : 0 < b := by positivity
  obtain ⟨δ, ⟨hδ_gt, hδ_lt⟩, hfr0⟩ :=
    exists_exhaustionDomain_frontier_null (μ := μ) hV (half_pos hb) (half_lt_self hb)
  have hδ_pos : 0 < δ := (half_pos hb).trans hδ_gt
  refine ⟨δ, hδ_pos, hfr0, ?_⟩
  exact (measureReal_mono (sdiff_subset_sdiff subset_rfl
    (exhaustionDomain_antitoneOn V hδ_pos hδ_lt.le)) (measure_ne_top μ _)).trans_lt hk

private lemma existsUnique_scalar_productionMeasure {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμ_conc : IsMeasureConcentratedOn μ Ω)
    {P : Set (Euc (Fin n)) → ℝ}
    (hadd : ∀ U₁ U₂, IsOpen U₁ → IsOpen U₂ → IsCompactlyContained U₁ Ω →
      IsCompactlyContained U₂ Ω → Disjoint U₁ U₂ → P (U₁ ∪ U₂) = P U₁ + P U₂)
    (hbdd : ∀ U, IsOpen U → IsCompactlyContained U Ω → |P U| ≤ μ.real U)
    (hexc : ∀ U V, IsOpen U → IsOpen V → IsCompactlyContained U Ω → IsCompactlyContained V Ω →
      μ (U ∩ frontier V) = 0 → P U = P (U ∩ V) + P (U \ closure V)) :
    ∃! σ : SignM n, IsConcentratedOn σ Ω ∧
      (∀ U, IsOpen U → IsCompactlyContained U Ω → σ U = P U) ∧
      σ.variation ≤ 2 • μ := by
  have hP_empty : P ∅ = 0 := by
    have h0 := hadd ∅ ∅ isOpen_empty isOpen_empty (isCompactlyContained_empty Ω)
      (isCompactlyContained_empty Ω) (disjoint_empty ∅)
    rw [empty_union] at h0; linarith
  have mk_pos_meas : ∀ Q : Set (Euc (Fin n)) → ℝ,
      (∀ U₁ U₂, IsOpen U₁ → IsOpen U₂ → IsCompactlyContained U₁ Ω →
        IsCompactlyContained U₂ Ω → Disjoint U₁ U₂ → Q (U₁ ∪ U₂) = Q U₁ + Q U₂) →
      (∀ U, IsOpen U → IsCompactlyContained U Ω → |Q U| ≤ μ.real U) →
      (∀ U V, IsOpen U → IsOpen V → IsCompactlyContained U Ω → IsCompactlyContained V Ω →
        μ (U ∩ frontier V) = 0 → Q U = Q (U ∩ V) + Q (U \ closure V)) →
      ∃ ν : Measure (Euc (Fin n)), ν ≤ μ ∧
        ∀ W, IsOpen W → W ⊆ Ω →
          ν.real W = sSup ((fun V ↦ Q V) '' {V | IsOpen V ∧ IsCompactlyContained V Ω ∧ V ⊆ W}) := by
    intro Q hQ_add hQ_bdd hQ_exc
    have hQ_empty : Q ∅ = 0 := by
      have h0 := hQ_add ∅ ∅ isOpen_empty isOpen_empty (isCompactlyContained_empty Ω)
        (isCompactlyContained_empty Ω) (disjoint_empty ∅)
      rw [empty_union] at h0; linarith
    let SQ (W : Set (Euc (Fin n))) : Set ℝ :=
      (fun V ↦ Q V) '' {V | IsOpen V ∧ IsCompactlyContained V Ω ∧ V ⊆ W}
    let QPlus (W : Set (Euc (Fin n))) : ℝ := sSup (SQ W)
    have hSQ_zero (W : Set (Euc (Fin n))) : (0 : ℝ) ∈ SQ W :=
      ⟨∅, ⟨isOpen_empty, isCompactlyContained_empty Ω, empty_subset W⟩, hQ_empty⟩
    have hSQ_bdd (W : Set (Euc (Fin n))) : BddAbove (SQ W) := ⟨μ.real W, by
      rintro _ ⟨V, ⟨hV, hVΩ, hVW⟩, rfl⟩
      exact (le_abs_self _).trans ((hQ_bdd V hV hVΩ).trans
        (measureReal_mono hVW (measure_ne_top μ W)))⟩
    have hQP_nn (W : Set (Euc (Fin n))) : 0 ≤ QPlus W := le_csSup (hSQ_bdd W) (hSQ_zero W)
    have hQP_le_mu (W : Set (Euc (Fin n))) : QPlus W ≤ μ.real W :=
      csSup_le ⟨0, hSQ_zero W⟩ (by
        rintro _ ⟨V, ⟨hV, hVΩ, hVW⟩, rfl⟩
        exact (le_abs_self _).trans ((hQ_bdd V hV hVΩ).trans
          (measureReal_mono hVW (measure_ne_top μ W))))
    have hQP_empty : QPlus ∅ = 0 :=
      le_antisymm ((hQP_le_mu ∅).trans_eq measureReal_empty) (hQP_nn ∅)
    have hQP_mono {W₁ W₂ : Set (Euc (Fin n))} (hsub : W₁ ⊆ W₂) : QPlus W₁ ≤ QPlus W₂ :=
      csSup_le_csSup (hSQ_bdd W₂) ⟨0, hSQ_zero W₁⟩
        (image_mono fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.trans hsub⟩)
    have hQP_disj_ge {W₁ W₂ : Set (Euc (Fin n))} (hd : Disjoint W₁ W₂) :
        QPlus W₁ + QPlus W₂ ≤ QPlus (W₁ ∪ W₂) := by
      suffices h1 : ∀ v₁ ∈ SQ W₁, v₁ + QPlus W₂ ≤ QPlus (W₁ ∪ W₂) by
        have h2 : QPlus W₁ ≤ QPlus (W₁ ∪ W₂) - QPlus W₂ :=
          csSup_le ⟨0, hSQ_zero W₁⟩ fun v₁ hv₁ ↦ le_sub_iff_add_le.mpr (h1 v₁ hv₁)
        linarith
      rintro _ ⟨V₁, ⟨hV₁, hV₁Ω, hV₁W⟩, rfl⟩
      suffices h2 : ∀ v₂ ∈ SQ W₂, Q V₁ + v₂ ≤ QPlus (W₁ ∪ W₂) by
        have h3 : QPlus W₂ ≤ QPlus (W₁ ∪ W₂) - Q V₁ :=
          csSup_le ⟨0, hSQ_zero W₂⟩ fun v₂ hv₂ ↦ le_sub_iff_add_le'.mpr (h2 v₂ hv₂)
        linarith
      rintro _ ⟨V₂, ⟨hV₂, hV₂Ω, hV₂W⟩, rfl⟩
      rw [← hQ_add V₁ V₂ hV₁ hV₂ hV₁Ω hV₂Ω (hd.mono hV₁W hV₂W)]
      exact le_csSup (hSQ_bdd (W₁ ∪ W₂))
        ⟨V₁ ∪ V₂, ⟨hV₁.union hV₂, hV₁Ω.union hV₂Ω, union_subset_union hV₁W hV₂W⟩, rfl⟩
    have hshrink {V : Set (Euc (Fin n))} (hV : IsOpen V) (hVΩ : IsCompactlyContained V Ω)
        {ε : ℝ} (hε : 0 < ε) :
        ∃ V' : Set (Euc (Fin n)), IsOpen V' ∧ IsCompactlyContained V' V ∧
          μ (frontier V') = 0 ∧ Q V ≤ Q V' + ε := by
      obtain ⟨δ, hδ_pos, hfr0, hdiff_lt⟩ :=
        exists_exhaustionDomain_diff_lt_and_frontier_null (μ := μ) hV hε
      let V' := exhaustionDomain V δ
      have hV'_open : IsOpen V' := isOpen_exhaustionDomain hV δ
      have hV'_cc : IsCompactlyContained V' V := isCompactlyContained_exhaustionDomain hV hδ_pos
      have hexc_V := hQ_exc V V' hV hV'_open hVΩ (hV'_cc.mono_right hVΩ.subset)
        (measure_mono_null inter_subset_right hfr0)
      rw [inter_eq_self_of_subset_right hV'_cc.subset] at hexc_V
      have hrem_le : |Q (V \ closure V')| ≤ ε :=
        ((hQ_bdd _ (hV.sdiff isClosed_closure) (hVΩ.mono_left sdiff_subset)).trans
          (measureReal_mono (sdiff_subset_sdiff subset_rfl subset_closure)
            (measure_ne_top μ _))).trans hdiff_lt.le
      exact ⟨V', hV'_open, hV'_cc, hfr0, by linarith [(abs_le.mp hrem_le).2]⟩
    have hQP_subadd₂ {W₁ W₂ : Set (Euc (Fin n))} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
        (hW₁Ω : W₁ ⊆ Ω) : QPlus (W₁ ∪ W₂) ≤ QPlus W₁ + QPlus W₂ := by
      refine csSup_le ⟨0, hSQ_zero _⟩ ?_
      rintro _ ⟨V, ⟨hV, hVΩ, hVW⟩, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨V', hV'_open, hV'V, hfrV', hQV⟩ := hshrink hV hVΩ hε
      have hK_cpt : IsCompact (closure V' \ W₂) := hV'V.isCompact_closure.diff hW₂
      have hK_W₁ : closure V' \ W₂ ⊆ W₁ := fun x ⟨hxcl, hx₂⟩ ↦
        (hVW (hV'V.closure_subset hxcl)).resolve_right hx₂
      have hcov_W₁ : closure V' \ W₂ ⊆ ⋃ m : ℕ, exhaustionDomain W₁ (1 / ((m : ℝ) + 1)) :=
        fun x hx ↦ by
          obtain ⟨r, hr_pos, hxr⟩ := mem_iUnion₂.mp (biUnion_exhaustionDomain_pos hW₁ ▸ hK_W₁ hx)
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr_pos
          exact mem_iUnion.mpr ⟨m, exhaustionDomain_antitoneOn W₁ (by positivity) hm.le hxr⟩
      have hdir : Directed (· ⊆ ·)
          (fun m : ℕ ↦ exhaustionDomain W₁ (1 / ((m : ℝ) + 1))) := fun i j ↦
        ⟨max i j,
          exhaustionDomain_antitoneOn W₁ (by positivity) (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (le_max_left i j) 1)),
          exhaustionDomain_antitoneOn W₁ (by positivity) (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (le_max_right i j) 1))⟩
      obtain ⟨m, hm⟩ := hK_cpt.elim_directed_cover _ (fun _ ↦ isOpen_exhaustionDomain hW₁ _)
        hcov_W₁ hdir
      let b : ℝ := 1 / ((m : ℝ) + 1)
      have hb : 0 < b := by positivity
      obtain ⟨r, ⟨hr_gt, hr_lt⟩, hfrG⟩ :=
        exists_exhaustionDomain_frontier_null (μ := μ) hW₁ (half_pos hb) (half_lt_self hb)
      have hr_pos : 0 < r := (half_pos hb).trans hr_gt
      let G := exhaustionDomain W₁ r
      have hG_open : IsOpen G := isOpen_exhaustionDomain hW₁ r
      have hG_cc : IsCompactlyContained G Ω :=
        (isCompactlyContained_exhaustionDomain hW₁ hr_pos).mono_right hW₁Ω
      have hKG : closure V' \ W₂ ⊆ G := hm.trans (exhaustionDomain_antitoneOn W₁ hr_pos hr_lt.le)
      have hexc_G := hQ_exc V' G hV'_open hG_open (hV'V.mono_right hVΩ.subset) hG_cc
        (measure_mono_null inter_subset_right hfrG)
      have h1 : Q (V' ∩ G) ≤ QPlus W₁ := le_csSup (hSQ_bdd W₁)
        ⟨V' ∩ G, ⟨hV'_open.inter hG_open, hG_cc.mono_left inter_subset_right,
          inter_subset_right.trans (exhaustionDomain_subset_self W₁ hr_pos.le)⟩, rfl⟩
      have h2 : Q (V' \ closure G) ≤ QPlus W₂ := le_csSup (hSQ_bdd W₂)
        ⟨V' \ closure G, ⟨hV'_open.sdiff isClosed_closure,
          (hV'V.mono_right hVΩ.subset).mono_left sdiff_subset,
          fun x ⟨hxV', hxclG⟩ ↦ by_contra fun hxW₂ ↦
            hxclG (subset_closure (hKG ⟨subset_closure hxV', hxW₂⟩))⟩, rfl⟩
      linarith
    have hQP_fin_subadd : ∀ (N₀ : ℕ) (W : ℕ → Set (Euc (Fin n))),
        (∀ i, IsOpen (W i) ∧ W i ⊆ Ω) →
        ENNReal.ofReal (QPlus (⋃ i ∈ Finset.range N₀, W i)) ≤
          ∑ i ∈ Finset.range N₀, ENNReal.ofReal (QPlus (W i)) := by
      intro N₀ W hW_all
      induction N₀ with
      | zero => simp [hQP_empty]
      | succ M ih =>
        have hunion_M : (⋃ i ∈ Finset.range (M + 1), W i) =
            W M ∪ (⋃ i ∈ Finset.range M, W i) := by
          ext x
          simp only [mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, le_iff_eq_or_lt, mem_union]
          exact ⟨fun ⟨i, hi, hx⟩ ↦ hi.elim (fun h ↦ Or.inl (h ▸ hx)) (fun h ↦ Or.inr ⟨i, h, hx⟩),
            fun h ↦ h.elim (fun hx ↦ ⟨M, Or.inl rfl, hx⟩) (fun ⟨i, hi, hx⟩ ↦ ⟨i, Or.inr hi, hx⟩)⟩
        rw [hunion_M, Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range M, _)]
        refine (ENNReal.ofReal_le_ofReal (hQP_subadd₂ (hW_all M).1
          (isOpen_biUnion fun i _ ↦ (hW_all i).1) (hW_all M).2)).trans ?_
        rw [ENNReal.ofReal_add (hQP_nn _) (hQP_nn _)]
        exact add_le_add le_rfl ih
    have hQP_tsum {W : ℕ → Set (Euc (Fin n))} (hW_all : ∀ i, IsOpen (W i) ∧ W i ⊆ Ω) :
        ENNReal.ofReal (QPlus (⋃ i, W i)) ≤ ∑' i, ENNReal.ofReal (QPlus (W i)) := by
      suffices hle_real : ∀ v ∈ SQ (⋃ i, W i),
          ENNReal.ofReal v ≤ ∑' i, ENNReal.ofReal (QPlus (W i)) by
        by_cases htop : (∑' i, ENNReal.ofReal (QPlus (W i))) = ⊤
        · rw [htop]; exact le_top
        · rw [← ENNReal.ofReal_toReal htop]
          refine ENNReal.ofReal_le_ofReal (csSup_le ⟨0, hSQ_zero _⟩ fun v hv ↦ ?_)
          by_cases hv0 : 0 ≤ v
          · exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
              ((hle_real v hv).trans_eq (ENNReal.ofReal_toReal htop).symm)
          · linarith [ENNReal.toReal_nonneg (a := ∑' i, ENNReal.ofReal (QPlus (W i)))]
      rintro _ ⟨V, ⟨hV, hVΩ, hVW⟩, rfl⟩
      have hreal_bound : ∀ ε > (0 : ℝ),
          ENNReal.ofReal (Q V - ε) ≤ ∑' i, ENNReal.ofReal (QPlus (W i)) := fun ε hε ↦ by
        obtain ⟨V', hV'_open, hV'V, _, hQV⟩ := hshrink hV hVΩ hε
        obtain ⟨s, hs⟩ := hV'V.isCompact_closure.elim_finite_subcover W (fun i ↦ (hW_all i).1)
          (hV'V.closure_subset.trans hVW)
        let M : ℕ := s.sup id + 1
        have hs_M : V' ⊆ ⋃ i ∈ Finset.range M, W i :=
          subset_closure.trans (hs.trans fun x hx ↦ by
            obtain ⟨i, his, hxi⟩ := mem_iUnion₂.mp hx
            exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Finset.le_sup (f := id) his)), hxi⟩)
        have hQV' : Q V - ε ≤ QPlus (⋃ i ∈ Finset.range M, W i) :=
          (sub_le_iff_le_add.mpr hQV).trans <| le_csSup (hSQ_bdd _)
            ⟨V', ⟨hV'_open, hV'V.mono_right hVΩ.subset, hs_M⟩, rfl⟩
        exact (ENNReal.ofReal_le_ofReal hQV').trans
          ((hQP_fin_subadd M W hW_all).trans (sum_le_tsum (Finset.range M)))
      by_cases htop : (∑' i, ENNReal.ofReal (QPlus (W i))) = ⊤
      · rw [htop]; exact le_top
      · rw [← ENNReal.ofReal_toReal htop]
        refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        have hb := hreal_bound ε hε
        rw [← ENNReal.ofReal_toReal htop] at hb
        by_cases hpos : 0 ≤ Q V - ε
        · linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hb]
        · linarith [ENNReal.toReal_nonneg (a := ∑' i, ENNReal.ofReal (QPlus (W i)))]
    classical
    let f : Set (Euc (Fin n)) → ℝ≥0∞ :=
      fun s ↦ if IsOpen s then ENNReal.ofReal (QPlus (s ∩ Ω)) else ⊤
    have hf_empty : f ∅ = 0 := by simp [f, hQP_empty]
    let m_out : OuterMeasure (Euc (Fin n)) := OuterMeasure.ofFunction f hf_empty
    have hm_open {U : Set (Euc (Fin n))} (hU : IsOpen U) :
        m_out U = ENNReal.ofReal (QPlus (U ∩ Ω)) := by
      refine le_antisymm ?_ ?_
      · simpa only [m_out, f, hU, ↓reduceIte] using OuterMeasure.ofFunction_le (m := f) U
      · dsimp only [m_out]; rw [OuterMeasure.ofFunction_apply]
        refine le_iInf fun t ↦ le_iInf fun hUt ↦ ?_
        by_cases hall : ∀ i, IsOpen (t i)
        · simp only [f, hall, ↓reduceIte]
          have hsub_u : U ∩ Ω ⊆ ⋃ i, (t i ∩ Ω) := by
            rw [← iUnion_inter]; exact inter_subset_inter_left Ω hUt
          exact (ENNReal.ofReal_le_ofReal (hQP_mono hsub_u)).trans
            (hQP_tsum fun i ↦ ⟨(hall i).inter hΩ, inter_subset_right⟩)
        · push Not at hall
          obtain ⟨i₀, hi₀⟩ := hall
          have htop_i : f (t i₀) = ⊤ := by simp [f, hi₀]
          exact le_top.trans (htop_i ▸ le_tsum (fun i ↦ f (t i)) i₀)
    have hcar_open {G : Set (Euc (Fin n))} (hG : IsOpen G) :
        MeasurableSet[m_out.caratheodory] G := by
      rw [OuterMeasure.isCaratheodory_iff_le]
      have hopen_car {W : Set (Euc (Fin n))} (hW : IsOpen W) :
          m_out (W ∩ G) + m_out (W \ G) ≤ f W := by
        simp only [f, hW, ↓reduceIte, hm_open (hW.inter hG)]
        suffices hle_v : ∀ v ∈ SQ (W ∩ G ∩ Ω),
            ENNReal.ofReal v + m_out (W \ G) ≤ ENNReal.ofReal (QPlus (W ∩ Ω)) by
          have hfin_W : m_out (W \ G) ≤ ENNReal.ofReal (QPlus (W ∩ Ω)) := by
            simpa using hle_v 0 (hSQ_zero _)
          have hnt : m_out (W \ G) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin_W
          rw [← ENNReal.ofReal_toReal hnt, ← ENNReal.ofReal_add (hQP_nn _) ENNReal.toReal_nonneg]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcs : QPlus (W ∩ G ∩ Ω) ≤ QPlus (W ∩ Ω) - (m_out (W \ G)).toReal :=
            csSup_le ⟨0, hSQ_zero _⟩ fun v hv ↦ le_sub_iff_add_le.mpr <| by
              by_cases hv0 : 0 ≤ v
              · have hb := hle_v v hv
                rw [← ENNReal.ofReal_toReal hnt, ← ENNReal.ofReal_add hv0 ENNReal.toReal_nonneg]
                  at hb
                exact (ENNReal.ofReal_le_ofReal_iff (hQP_nn _)).mp hb
              · have htr_le : (m_out (W \ G)).toReal ≤ QPlus (W ∩ Ω) :=
                  (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin_W).trans_eq
                    (ENNReal.toReal_ofReal (hQP_nn _))
                linarith
          linarith
        rintro _ ⟨V, ⟨hV, hVΩ, hV_sub⟩, rfl⟩
        have hstep : ∀ ε > (0 : ℝ),
            ENNReal.ofReal (Q V - ε) + m_out (W \ G) ≤ ENNReal.ofReal (QPlus (W ∩ Ω)) :=
          fun ε hε ↦ by
            obtain ⟨V', hV'_open, hV'V, _, hQV⟩ := hshrink hV hVΩ hε
            have hcl_G : closure V' ⊆ G :=
              hV'V.closure_subset.trans (hV_sub.trans (inter_subset_left.trans inter_subset_right))
            have hdiff_sub : W \ G ⊆ W \ closure V' := sdiff_subset_sdiff subset_rfl hcl_G
            have hm_diff : m_out (W \ G) ≤ ENNReal.ofReal (QPlus ((W \ closure V') ∩ Ω)) :=
              (m_out.mono hdiff_sub).trans_eq (hm_open (hW.sdiff isClosed_closure))
            have hd_V' : Disjoint V' ((W \ closure V') ∩ Ω) :=
              disjoint_left.mpr fun _ hxV' ⟨⟨_, hxcl⟩, _⟩ ↦ hxcl (subset_closure hxV')
            have hsum_QP : Q V - ε + QPlus ((W \ closure V') ∩ Ω) ≤ QPlus (W ∩ Ω) := by
              have hle1 : Q V - ε ≤ QPlus V' :=
                (sub_le_iff_le_add.mpr hQV).trans <| le_csSup (hSQ_bdd V')
                  ⟨V', ⟨hV'_open, hV'V.mono_right hVΩ.subset, subset_rfl⟩, rfl⟩
              have hsub_u : V' ∪ ((W \ closure V') ∩ Ω) ⊆ W ∩ Ω :=
                union_subset (hV'V.subset.trans (hV_sub.trans
                  (inter_subset_inter_left Ω inter_subset_left)))
                  (inter_subset_inter_left Ω sdiff_subset)
              exact (add_le_add hle1 le_rfl).trans
                ((hQP_disj_ge hd_V').trans (hQP_mono hsub_u))
            by_cases hpos : 0 ≤ Q V - ε
            · exact (add_le_add le_rfl hm_diff).trans
                ((ENNReal.ofReal_add hpos (hQP_nn _)).symm.trans_le
                  (ENNReal.ofReal_le_ofReal hsum_QP))
            · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hpos), zero_add]
              exact hm_diff.trans (ENNReal.ofReal_le_ofReal
                (hQP_mono (inter_subset_inter_left Ω sdiff_subset)))
        have hfin_W : m_out (W \ G) ≤ ENNReal.ofReal (QPlus (W ∩ Ω)) := by
          have hb := hstep (|Q V| + 1) (by positivity)
          rwa [ENNReal.ofReal_of_nonpos (by linarith [le_abs_self (Q V)]), zero_add] at hb
        have hnt : m_out (W \ G) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin_W
        by_cases hQV0 : 0 ≤ Q V
        · rw [← ENNReal.ofReal_toReal hnt, ← ENNReal.ofReal_add hQV0 ENNReal.toReal_nonneg]
          refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
          by_cases hε_lt : ε ≤ Q V
          · have hb := hstep ε hε
            rw [← ENNReal.ofReal_toReal hnt,
              ← ENNReal.ofReal_add (sub_nonneg.mpr hε_lt) ENNReal.toReal_nonneg] at hb
            linarith [(ENNReal.ofReal_le_ofReal_iff (hQP_nn _)).mp hb]
          · have htr_le : (m_out (W \ G)).toReal ≤ QPlus (W ∩ Ω) :=
              (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin_W).trans_eq
                (ENNReal.toReal_ofReal (hQP_nn _))
            linarith
        · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hQV0), zero_add]
          exact hfin_W
      intro t
      dsimp only [m_out]; rw [OuterMeasure.ofFunction_apply]
      refine le_iInf fun u ↦ le_iInf fun htu ↦ ?_
      by_cases hu_open : ∀ i, IsOpen (u i)
      · have h1 : m_out (t ∩ G) ≤ ∑' i, m_out (u i ∩ G) :=
          (m_out.mono (show t ∩ G ⊆ ⋃ i, (u i ∩ G) by
            rw [← iUnion_inter]; exact inter_subset_inter_left G htu)).trans
            (measure_iUnion_le (μ := m_out) (fun i ↦ u i ∩ G))
        have h2 : m_out (t \ G) ≤ ∑' i, m_out (u i \ G) :=
          (m_out.mono (show t \ G ⊆ ⋃ i, (u i \ G) by
            intro x ⟨hxt, hxG⟩
            obtain ⟨i, hxi⟩ := mem_iUnion.mp (htu hxt)
            exact mem_iUnion.mpr ⟨i, hxi, hxG⟩)).trans
            (measure_iUnion_le (μ := m_out) (fun i ↦ u i \ G))
        exact (add_le_add h1 h2).trans
          (tsum_add.symm.trans_le (tsum_le_tsum fun i ↦ hopen_car (hu_open i)))
      · push Not at hu_open
        obtain ⟨i₀, hi₀⟩ := hu_open
        have htop_i : f (u i₀) = ⊤ := by simp [f, hi₀]
        exact le_top.trans (htop_i ▸ le_tsum (fun i ↦ f (u i)) i₀)
    have hle_car : (inferInstance : MeasurableSpace (Euc (Fin n))) ≤ m_out.caratheodory := by
      rw [BorelSpace.measurable_eq (α := Euc (Fin n)), borel_eq_generateFrom_isClosed]
      exact MeasurableSpace.generateFrom_le fun F hF ↦
        by simpa using (hcar_open hF.isOpen_compl).compl
    let ν : Measure (Euc (Fin n)) := m_out.toMeasure hle_car
    have hν_le_mu' : ν ≤ μ := fun B ↦ by
      refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
      obtain ⟨O, hBO, hO_open, hμO⟩ := Set.exists_isOpen_lt_of_lt B r hr
      have hνO : ν O = ENNReal.ofReal (QPlus (O ∩ Ω)) := by
        rw [toMeasure_apply m_out hle_car hO_open.measurableSet, hm_open hO_open]
      have hQP_O : ENNReal.ofReal (QPlus (O ∩ Ω)) ≤ μ O := by
        refine (ENNReal.ofReal_le_ofReal (hQP_le_mu (O ∩ Ω))).trans ?_
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact measure_mono inter_subset_left
      exact ((measure_mono hBO).trans (hνO.trans_le hQP_O)).trans hμO.le
    refine ⟨ν, hν_le_mu', fun W hW hWΩ ↦ ?_⟩
    have hνW : ν W = ENNReal.ofReal (QPlus W) := by
      rw [toMeasure_apply m_out hle_car hW.measurableSet, hm_open hW,
        inter_eq_self_of_subset_left hWΩ]
    rw [Measure.real, hνW, ENNReal.toReal_ofReal (hQP_nn W)]
  obtain ⟨μp, hμp_le, hμp_open⟩ := mk_pos_meas P hadd hbdd hexc
  obtain ⟨μm, hμm_le, hμm_open⟩ := mk_pos_meas (fun U ↦ -P U)
    (fun U₁ U₂ hU₁ hU₂ h1 h2 hd ↦ by rw [hadd U₁ U₂ hU₁ hU₂ h1 h2 hd]; ring)
    (fun U hU hUΩ ↦ by rw [abs_neg]; exact hbdd U hU hUΩ)
    (fun U V hU hV h1 h2 h0 ↦ by rw [hexc U V hU hV h1 h2 h0]; ring)
  have : IsFiniteMeasure μp := ⟨(hμp_le univ).trans_lt (measure_lt_top μ univ)⟩
  have : IsFiniteMeasure μm := ⟨(hμm_le univ).trans_lt (measure_lt_top μ univ)⟩
  let σ : SignM n := μp.toSignedMeasure - μm.toSignedMeasure
  have hvar_σ : σ.variation ≤ 2 • μ := fun B ↦ by
    have hv := (VectorMeasure.variation_sub_le (μ := μp.toSignedMeasure)
      (ν := μm.toSignedMeasure)) B
    rw [add_apply, Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure] at hv
    simpa only [two_smul, add_apply] using hv.trans (add_le_add (hμp_le B) (hμm_le B))
  have hσ_conc : IsConcentratedOn σ Ω := by
    rw [isConcentratedOn_iff]
    refine nonpos_iff_eq_zero.mp ((hvar_σ Ωᶜ).trans_eq ?_)
    simp [isMeasureConcentratedOn_iff.mp hμ_conc]
  have hdiff_le : ∀ (Q : Set (Euc (Fin n)) → ℝ),
      (∀ U₁ U₂, IsOpen U₁ → IsOpen U₂ → IsCompactlyContained U₁ Ω →
        IsCompactlyContained U₂ Ω → Disjoint U₁ U₂ → Q (U₁ ∪ U₂) = Q U₁ + Q U₂) →
      (∀ U, IsOpen U → IsCompactlyContained U Ω → |Q U| ≤ μ.real U) →
      (∀ U V, IsOpen U → IsOpen V → IsCompactlyContained U Ω → IsCompactlyContained V Ω →
        μ (U ∩ frontier V) = 0 → Q U = Q (U ∩ V) + Q (U \ closure V)) →
      ∀ U, IsOpen U → IsCompactlyContained U Ω →
        sSup ((fun V ↦ Q V) '' {V | IsOpen V ∧ IsCompactlyContained V Ω ∧ V ⊆ U}) - Q U ≤
          sSup ((fun V ↦ -Q V) '' {V | IsOpen V ∧ IsCompactlyContained V Ω ∧ V ⊆ U}) := by
    intro Q hQ_add hQ_bdd hQ_exc U hU hUΩ
    have hQ0 : Q ∅ = 0 := by
      have h0 := hQ_add ∅ ∅ isOpen_empty isOpen_empty (isCompactlyContained_empty Ω)
        (isCompactlyContained_empty Ω) (disjoint_empty ∅)
      rw [empty_union] at h0; linarith
    have hbdd_m : BddAbove
        ((fun V ↦ -Q V) '' {V | IsOpen V ∧ IsCompactlyContained V Ω ∧ V ⊆ U}) := ⟨μ.real U, by
      rintro _ ⟨V, ⟨hV, hVΩ, hVU⟩, rfl⟩
      exact (le_abs_self _).trans ((abs_neg (Q V)).trans_le ((hQ_bdd V hV hVΩ).trans
        (measureReal_mono hVU (measure_ne_top μ U))))⟩
    suffices h1 : ∀ v ∈ (fun V ↦ Q V) '' {V | IsOpen V ∧ IsCompactlyContained V Ω ∧ V ⊆ U},
        v - Q U ≤ sSup ((fun V ↦ -Q V) '' {V | IsOpen V ∧ IsCompactlyContained V Ω ∧ V ⊆ U}) by
      have h0_mem : (0 : ℝ) ∈
          (fun V ↦ Q V) '' {V | IsOpen V ∧ IsCompactlyContained V Ω ∧ V ⊆ U} :=
        ⟨∅, ⟨isOpen_empty, isCompactlyContained_empty Ω, empty_subset U⟩, hQ0⟩
      have h2 := csSup_le ⟨0, h0_mem⟩ fun v hv ↦ sub_le_iff_le_add.mp (h1 v hv)
      linarith
    rintro _ ⟨V, ⟨hV, hVΩ, hVU⟩, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hfr0, hdiff_lt⟩ :=
      exists_exhaustionDomain_diff_lt_and_frontier_null (μ := μ) hV hε
    let V' := exhaustionDomain V δ
    have hV'_open : IsOpen V' := isOpen_exhaustionDomain hV δ
    have hV'V : IsCompactlyContained V' V := isCompactlyContained_exhaustionDomain hV hδ_pos
    have hexc_V := hQ_exc V V' hV hV'_open hVΩ (hV'V.mono_right hVΩ.subset)
      (measure_mono_null inter_subset_right hfr0)
    rw [inter_eq_self_of_subset_right hV'V.subset] at hexc_V
    have hrem : |Q (V \ closure V')| ≤ ε :=
      ((hQ_bdd _ (hV.sdiff isClosed_closure) (hVΩ.mono_left sdiff_subset)).trans
        (measureReal_mono (sdiff_subset_sdiff subset_rfl subset_closure)
          (measure_ne_top μ _))).trans hdiff_lt.le
    have hexc_U := hQ_exc U V' hU hV'_open hUΩ (hV'V.mono_right hVΩ.subset)
      (measure_mono_null inter_subset_right hfr0)
    rw [inter_eq_self_of_subset_right (hV'V.subset.trans hVU)] at hexc_U
    have hle_m : -Q (U \ closure V') ≤
        sSup ((fun W ↦ -Q W) '' {W | IsOpen W ∧ IsCompactlyContained W Ω ∧ W ⊆ U}) :=
      le_csSup hbdd_m ⟨U \ closure V',
        ⟨hU.sdiff isClosed_closure, hUΩ.mono_left sdiff_subset, sdiff_subset⟩, rfl⟩
    linarith [(abs_le.mp hrem).2]
  have hσ_eq : ∀ U, IsOpen U → IsCompactlyContained U Ω → σ U = P U := fun U hU hUΩ ↦ by
    have h1 := hdiff_le P hadd hbdd hexc U hU hUΩ
    have h2 := hdiff_le (fun W ↦ -P W)
      (fun U₁ U₂ hU₁ hU₂ ha₁ ha₂ hd ↦ by rw [hadd U₁ U₂ hU₁ hU₂ ha₁ ha₂ hd]; ring)
      (fun W hW hWΩ ↦ by rw [abs_neg]; exact hbdd W hW hWΩ)
      (fun W V hW hV ha₁ ha₂ h0 ↦ by rw [hexc W V hW hV ha₁ ha₂ h0]; ring) U hU hUΩ
    simp only [neg_neg] at h2
    have hσ_apply : σ U = μp.real U - μm.real U := by
      simp only [σ, _root_.sub_apply, Measure.toSignedMeasure_apply_measurable
        hU.measurableSet, Measure.real]
    rw [hσ_apply, hμp_open U hU hUΩ.subset, hμm_open U hU hUΩ.subset]
    linarith
  refine ⟨σ, ⟨hσ_conc, hσ_eq, hvar_σ⟩, fun τ ⟨hτ_conc, hτ_eq, _⟩ ↦ ?_⟩
  let d := τ - σ
  have hd_conc : IsConcentratedOn d Ω := hτ_conc.sub hσ_conc
  have hd_cc : ∀ U, IsOpen U → IsCompactlyContained U Ω → d U = 0 := fun U hU hUΩ ↦ by
    simp only [d, _root_.sub_apply, hτ_eq U hU hUΩ, hσ_eq U hU hUΩ, sub_self]
  have hd_open_Ω : ∀ W, IsOpen W → W ⊆ Ω → d W = 0 := fun W hW hWΩ ↦ by
    refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
    rw [sub_zero]
    obtain ⟨δ, hδ_pos, -, hdiff_lt⟩ :=
      exists_exhaustionDomain_diff_lt_and_frontier_null (μ := d.variation) hW hε
    let V := exhaustionDomain W δ
    have hpart : W = V ∪ (W \ V) :=
      (union_sdiff_cancel (exhaustionDomain_subset_self W hδ_pos.le)).symm
    have hadd_d := d.of_union disjoint_sdiff_self_right (isOpen_exhaustionDomain hW δ).measurableSet
      (hW.measurableSet.diff (isOpen_exhaustionDomain hW δ).measurableSet)
    rw [← hpart, hd_cc V (isOpen_exhaustionDomain hW δ)
      ((isCompactlyContained_exhaustionDomain hW hδ_pos).mono_right hWΩ), zero_add] at hadd_d
    rw [hadd_d]
    exact (abs_signedMeasure_apply_le_variation_real d (W \ V)).trans hdiff_lt.le
  have hd_open : ∀ O, IsOpen O → d O = 0 := fun O hO ↦ by
    have hc0 : d (O \ Ω) = 0 := signedMeasure_apply_eq_zero_of_variation_zero
      (measure_mono_null (fun _ hx ↦ hx.2) (isConcentratedOn_iff.mp hd_conc))
    have hu := d.of_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (hO.inter hΩ).measurableSet (hO.measurableSet.diff hΩ.measurableSet)
    rw [inter_union_sdiff, hd_open_Ω (O ∩ Ω) (hO.inter hΩ) inter_subset_right, hc0, add_zero] at hu
    exact hu
  have hd_zero : d = 0 := by
    ext B hB
    rw [zero_apply]
    refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
    rw [sub_zero]
    obtain ⟨O, hBO, hO_open, hvarO⟩ := Set.exists_isOpen_lt_add B
      (measure_ne_top d.variation B) (ENNReal.ofReal_pos.mpr hε).ne'
    have hpart : O = B ∪ (O \ B) := (union_sdiff_cancel hBO).symm
    have hu := d.of_union disjoint_sdiff_self_right hB (hO_open.measurableSet.diff hB)
    rw [← hpart, hd_open O hO_open] at hu
    have hdiff_eq : d B = -d (O \ B) := by linarith
    have hvar_diff : d.variation (O \ B) < ENNReal.ofReal ε := by
      have hm := measure_union disjoint_sdiff_self_right (hO_open.measurableSet.diff hB)
        (μ := d.variation) (s₁ := B)
      rw [← hpart] at hm
      have hlt_add : d.variation B + d.variation (O \ B) < d.variation B + ENNReal.ofReal ε :=
        hm ▸ hvarO
      by_contra hge
      exact hlt_add.not_ge (add_le_add le_rfl (le_of_not_gt hge))
    rw [hdiff_eq, abs_neg]
    exact (abs_signedMeasure_apply_le_variation_real d (O \ B)).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar_diff.le).trans_eq
        (ENNReal.toReal_ofReal hε.le))
  exact sub_eq_zero.mp hd_zero

/-- **Fuglede Production Measure Representation Theorem** (`main.tex` lines 4916–4922, Eq. 12.3):
every `IsProductionFunctional Ω μ_tilde P` extends uniquely to an $\mathbb{R}^N$-valued signed
Radon measure $\sigma$ concentrated on $\Omega$ satisfying $\mathcal{P}(U) = \sigma(U)$ for all
open $U \Subset \Omega$, with $|\sigma_i| \le 2\widetilde{\mu}$ and $|\sigma_i| \ll
\widetilde{\mu}$ for every component $i$. -/
theorem existsUnique_productionMeasure {Ω : Set (Euc (Fin n))} {μ_tilde : Measure (Euc (Fin n))}
    {P : Set (Euc (Fin n)) → Euc (Fin N)} (hP : IsProductionFunctional Ω μ_tilde P) :
    ∃! σ : Fin N → SignM n, (∀ i, IsConcentratedOn (σ i) Ω) ∧
      (∀ U, IsOpen U → IsCompactlyContained U Ω →
        P U = WithLp.toLp 2 (fun i ↦ σ i U)) ∧
      ∀ i, (σ i).variation ≤ 2 • μ_tilde ∧
        Measure.AbsolutelyContinuous (σ i).variation μ_tilde := by
  obtain ⟨⟨hΩ, hμ_conc, hμ_fin, hadd, hbdd⟩, hexc⟩ := isProductionFunctional_iff.mp hP
  let _ := hμ_fin
  have hex_i (i : Fin N) : ∃! σi : SignM n, IsConcentratedOn σi Ω ∧
      (∀ U, IsOpen U → IsCompactlyContained U Ω → σi U = (P U).ofLp i) ∧
      σi.variation ≤ 2 • μ_tilde :=
    existsUnique_scalar_productionMeasure hΩ hμ_conc
      (fun U₁ U₂ hU₁ hU₂ h1 h2 hd ↦ by rw [hadd U₁ U₂ hU₁ hU₂ h1 h2 hd]; rfl)
      (fun U hU hUΩ ↦ (Real.norm_eq_abs _).symm.trans_le
        ((PiLp.norm_apply_le (P U) i).trans (hbdd U hU hUΩ)))
      (fun U V hU hV h1 h2 h0 ↦ by rw [hexc U V hU hV h1 h2 h0]; rfl)
  choose σ hσ_spec hσ_uniq using hex_i
  have hac (i : Fin N) : Measure.AbsolutelyContinuous (σ i).variation μ_tilde :=
    Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦
      nonpos_iff_eq_zero.mp (((hσ_spec i).2.2 s).trans_eq (by simp [hs0]))
  refine ⟨σ, ⟨fun i ↦ (hσ_spec i).1, fun U hU hUΩ ↦ ?_, fun i ↦ ⟨(hσ_spec i).2.2, hac i⟩⟩,
    fun τ ⟨hτ_conc, hτ_eq, hτ_var⟩ ↦ funext fun i ↦ hσ_uniq i (τ i)
      ⟨hτ_conc i, fun U hU hUΩ ↦ by
        have hv := congrArg (fun w : Euc (Fin N) ↦ w.ofLp i) (hτ_eq U hU hUΩ)
        exact hv.symm, (hτ_var i).1⟩⟩
  ext i
  exact ((hσ_spec i).2.1 U hU hUΩ).symm

/-- **Mathematical formulation of a physical balance law** (`main.tex` lines 4923–4928, Eq. 12.4):
a vector Cauchy flux $\mathcal{F} = (\mathcal{F}_1, \dots, \mathcal{F}_N)^{\intercal}$ balances a
production functional $\mathcal{P}$ with representing production measure $\sigma$ on every open set
$U \Subset \Omega$. -/
def IsPhysicalBalanceLaw (Ω : Set (Euc (Fin n))) (μ_tilde μ : Measure (Euc (Fin n)))
    (P : Set (Euc (Fin n)) → Euc (Fin N)) (σ : Fin N → SignM n)
    (ℱ : Fin N → Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) : Prop :=
  IsProductionFunctional Ω μ_tilde P ∧
  (∀ i, IsCauchyFlux Ω (σ i) μ (ℱ i)) ∧
  ∀ U, IsOpen U → IsCompactlyContained U Ω →
    WithLp.toLp 2 (fun i ↦ ℱ i U (frontier U)) = P U ∧
    P U = WithLp.toLp 2 (fun i ↦ σ i U)

end ProductionFunctionals

/-! ### 2. Section 12.2: Equivalence Between Physical Balance Laws and Divergence-Form PDEs -/

section BalanceLawsAndPDEs

variable {n m N : ℕ}

/-- **Matrix-valued extended divergence-measure field** (`main.tex` lines 4941–4943): an
$N \times n$ matrix Radon measure $\mathbf{F} = (\mathbf{F}_1, \dots, \mathbf{F}_N)^{\intercal}$
whose rows $\mathbf{F}_i$ each belong to $\mathcal{DM}^{\mathrm{ext}}(\Omega)$. -/
def IsMatrixExtendedDivMeasure (Ω : Set (Euc (Fin n))) (F : Fin N → VecM n) : Prop :=
  ∀ i : Fin N, IsExtendedDivMeasure Ω (F i)

theorem isMatrixExtendedDivMeasure_def (Ω : Set (Euc (Fin n))) (F : Fin N → VecM n) :
    IsMatrixExtendedDivMeasure Ω F = ∀ i : Fin N, IsExtendedDivMeasure Ω (F i) := (rfl)

@[grind =] theorem isMatrixExtendedDivMeasure_iff {Ω : Set (Euc (Fin n))} {F : Fin N → VecM n} :
    IsMatrixExtendedDivMeasure Ω F ↔ ∀ i : Fin N, IsExtendedDivMeasure Ω (F i) := Iff.rfl

/-- Row-wise distributional divergence $\mathrm{div}\,\mathbf{F} = (\mathrm{div}\,\mathbf{F}_1,
\dots, \mathrm{div}\,\mathbf{F}_N)^{\intercal}$ (`main.tex` line 4942). -/
noncomputable def matrixDivMeasure (Ω : Set (Euc (Fin n))) (F : Fin N → VecM n) (i : Fin N) :
    SignM n := divMeasure Ω (F i)

/-- **Vector-valued Cauchy flux** (`main.tex` lines 4941–4943): component-wise Cauchy flux
$\mathcal{F} = (\mathcal{F}_1, \dots, \mathcal{F}_N)^{\intercal}$ balancing signed production
measures $\sigma = (\sigma_1, \dots, \sigma_N)^{\intercal}$ with dominating measure $\mu$. -/
def IsVectorCauchyFlux (Ω : Set (Euc (Fin n))) (σ : Fin N → SignM n) (μ : Measure (Euc (Fin n)))
    (ℱ : Fin N → Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) : Prop :=
  ∀ i : Fin N, IsCauchyFlux Ω (σ i) μ (ℱ i)

theorem isVectorCauchyFlux_def (Ω : Set (Euc (Fin n))) (σ : Fin N → SignM n)
    (μ : Measure (Euc (Fin n))) (ℱ : Fin N → Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) :
    IsVectorCauchyFlux Ω σ μ ℱ = ∀ i : Fin N, IsCauchyFlux Ω (σ i) μ (ℱ i) := (rfl)

@[grind =] theorem isVectorCauchyFlux_iff {Ω : Set (Euc (Fin n))} {σ : Fin N → SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Fin N → Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} :
    IsVectorCauchyFlux Ω σ μ ℱ ↔ ∀ i : Fin N, IsCauchyFlux Ω (σ i) μ (ℱ i) := Iff.rfl

/-- **Constitutive flux Radon measure** $\mathbf{F}_i(\mathbf{u}(y), y)\,\mathcal{L}^n
\mathbin{\llcorner} \Omega$ (`main.tex` lines 4948–4955, Eq. 12.7). -/
noncomputable def constitutiveFluxField (Ω : Set (Euc (Fin n)))
    (F_tilde : Euc (Fin N) → Euc (Fin n) → Fin N → Euc (Fin n))
    (u : Euc (Fin n) → Euc (Fin N)) (i : Fin N) : VecM n :=
  (volume.restrict Ω).withDensityᵥ (fun y ↦ F_tilde (u y) y i)

/-- **Constitutive production Radon measure** $\sigma_i(\mathbf{u}(y), y)\,\mathcal{L}^n
\mathbin{\llcorner} \Omega$ (`main.tex` lines 4948–4955, Eq. 12.7). -/
noncomputable def constitutiveSourceMeasure (Ω : Set (Euc (Fin n)))
    (σ_tilde : Euc (Fin N) → Euc (Fin n) → Euc (Fin N))
    (u : Euc (Fin n) → Euc (Fin N)) (i : Fin N) : SignM n :=
  (volume.restrict Ω).withDensityᵥ (fun y ↦ (σ_tilde (u y) y).ofLp i)

/-- Well-definedness of the constitutive relations Eq. (12.7) for $u \in L^\infty(\Omega;
\mathbb{R}^N)$ on bounded open $\Omega$ (`main.tex` lines 4953–4955). -/
theorem integrable_and_isConcentratedOn_constitutive {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    (hbdd_Ω : Bornology.IsBounded Ω)
    {F_tilde : Euc (Fin N) → Euc (Fin n) → Fin N → Euc (Fin n)}
    (hF_cont : ∀ i, Continuous (fun p : Euc (Fin N) × Euc (Fin n) ↦ F_tilde p.1 p.2 i))
    {σ_tilde : Euc (Fin N) → Euc (Fin n) → Euc (Fin N)}
    (hσ_cont : Continuous (fun p : Euc (Fin N) × Euc (Fin n) ↦ σ_tilde p.1 p.2))
    {u : Euc (Fin n) → Euc (Fin N)} (hu_meas : AEStronglyMeasurable u (volume.restrict Ω))
    {M : ℝ} (hu_bdd : ∀ᵐ y ∂(volume.restrict Ω), ‖u y‖ ≤ M) (i : Fin N) :
    Integrable (fun y ↦ F_tilde (u y) y i) (volume.restrict Ω) ∧
    Integrable (fun y ↦ (σ_tilde (u y) y).ofLp i) (volume.restrict Ω) ∧
    IsConcentratedOn (constitutiveFluxField Ω F_tilde u i) Ω ∧
    IsConcentratedOn (constitutiveSourceMeasure Ω σ_tilde u i) Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hbdd_Ω.measure_lt_top⟩
  obtain ⟨R, hR⟩ := hbdd_Ω.subset_closedBall 0
  let K : Set (Euc (Fin N) × Euc (Fin n)) := closedBall 0 M ×ˢ closedBall 0 (max R 0)
  have hK_cpt : IsCompact K := (isCompact_closedBall 0 M).prod (isCompact_closedBall 0 (max R 0))
  have hconc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Euc (Fin n) → E) :
      IsConcentratedOn ((volume.restrict Ω).withDensityᵥ g) Ω := by
    rw [isConcentratedOn_iff]
    refine nonpos_iff_eq_zero.mp ((Measure.variation_withDensityᵥ_le _ _ _).trans_eq ?_)
    rw [withDensity_apply _ hΩ.measurableSet.compl,
      Measure.restrict_restrict hΩ.measurableSet.compl,
      compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  have hae_K : ∀ᵐ y ∂(volume.restrict Ω), (u y, y) ∈ K := by
    filter_upwards [hu_bdd, self_mem_ae_restrict hΩ.measurableSet] with y hyu hyΩ
    exact ⟨mem_closedBall_zero_iff.mpr hyu,
      closedBall_subset_closedBall (le_max_left R 0) (hR hyΩ)⟩
  obtain ⟨CF, hCF⟩ := hK_cpt.bddAbove_image (hF_cont i).norm.continuousOn
  obtain ⟨Cσ, hCσ⟩ :=
    hK_cpt.bddAbove_image ((EuclideanSpace.proj i).continuous.comp hσ_cont).norm.continuousOn
  have hint_F : Integrable (fun y ↦ F_tilde (u y) y i) (volume.restrict Ω) :=
    Integrable.of_bound ((hF_cont i).comp_aestronglyMeasurable
      (hu_meas.prodMk aestronglyMeasurable_id)) (max CF 0)
      (hae_K.mono fun y hyK ↦ (hCF (mem_image_of_mem _ hyK)).trans (le_max_left CF 0))
  have hint_σ : Integrable (fun y ↦ (σ_tilde (u y) y).ofLp i) (volume.restrict Ω) :=
    Integrable.of_bound (((EuclideanSpace.proj i).continuous.comp hσ_cont).comp_aestronglyMeasurable
      (hu_meas.prodMk aestronglyMeasurable_id)) (max Cσ 0)
      (hae_K.mono fun y hyK ↦ (hCσ (mem_image_of_mem _ hyK)).trans (le_max_left Cσ 0))
  refine ⟨hint_F, hint_σ, ?_, ?_⟩
  · rw [constitutiveFluxField]; exact hconc _
  · rw [constitutiveSourceMeasure]; exact hconc _

/-- Space-time vector $(a, \mathbf{b}) \in \mathbb{R}^{m+1}$ with time component at index `0` and
spatial components at `Fin.succ j` (`main.tex` lines 4983–4991). -/
@[expose] noncomputable def spaceTimeVec (a : ℝ) (b : Euc (Fin m)) : Euc (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cons a b.ofLp)

theorem spaceTimeVec_def (a : ℝ) (b : Euc (Fin m)) :
    spaceTimeVec a b = WithLp.toLp 2 (Fin.cons a b.ofLp) := (rfl)

@[simp] theorem spaceTimeVec_zero (a : ℝ) (b : Euc (Fin m)) :
    (spaceTimeVec a b).ofLp 0 = a := by rw [spaceTimeVec]; rfl

@[simp] theorem spaceTimeVec_succ (a : ℝ) (b : Euc (Fin m)) (j : Fin m) :
    (spaceTimeVec a b).ofLp (Fin.succ j) = b.ofLp j := by rw [spaceTimeVec]; rfl

theorem continuous_spaceTimeVec :
    Continuous (fun p : ℝ × Euc (Fin m) ↦ spaceTimeVec p.1 p.2) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun k ↦
    Fin.cases continuous_fst (fun j ↦ (EuclideanSpace.proj j).continuous.comp continuous_snd) k

/-- Row `i` of the homogeneous space-time flux matrix $(\mathbf{u}, \mathbf{f}_1(\mathbf{u}), \dots,
\mathbf{f}_m(\mathbf{u}))$ (`main.tex` lines 4989–4992). -/
@[expose] noncomputable def spaceTimeFluxRow (f : Fin m → Euc (Fin N) → Euc (Fin N)) (i : Fin N)
    (u : Euc (Fin N)) : Euc (Fin (m + 1)) :=
  spaceTimeVec (u.ofLp i) (WithLp.toLp 2 (fun j ↦ (f j u).ofLp i))

theorem spaceTimeFluxRow_def (f : Fin m → Euc (Fin N) → Euc (Fin N)) (i : Fin N)
    (u : Euc (Fin N)) :
    spaceTimeFluxRow f i u =
      spaceTimeVec (u.ofLp i) (WithLp.toLp 2 (fun j ↦ (f j u).ofLp i)) := (rfl)

/-- Radon vector-measure field $(\mathbf{u}, \mathbf{f}(\mathbf{u}))\,\mathcal{L}^{m+1}
\mathbin{\llcorner} \Omega$ for a measurable state field $\mathbf{u}$ (`main.tex` lines
4989–4998). -/
@[expose] noncomputable def spaceTimeConservationField (Ω : Set (Euc (Fin (m + 1))))
    (f : Fin m → Euc (Fin N) → Euc (Fin N)) (u : Euc (Fin (m + 1)) → Euc (Fin N))
    (i : Fin N) : VectorMeasure (Euc (Fin (m + 1))) (Euc (Fin (m + 1))) :=
  (volume.restrict Ω).withDensityᵥ (fun y ↦ spaceTimeFluxRow f i (u y))

theorem spaceTimeConservationField_def (Ω : Set (Euc (Fin (m + 1))))
    (f : Fin m → Euc (Fin N) → Euc (Fin N)) (u : Euc (Fin (m + 1)) → Euc (Fin N))
    (i : Fin N) :
    spaceTimeConservationField Ω f u i =
      (volume.restrict Ω).withDensityᵥ (fun y ↦ spaceTimeFluxRow f i (u y)) := (rfl)

/-- **Distributional weak solution of the system of conservation laws Eq. (12.12)**
($\partial_t \mathbf{u} + \mathrm{div}_x\,\mathbf{f}(\mathbf{u}) = 0$, `main.tex` lines
4995–4998): for every smooth test function $\varphi \in C_{\mathrm{c}}^\infty(\Omega)$ and row
$i \in \{1, \dots, N\}$, $\int_\Omega (u_i\,\partial_t\varphi + \sum_{j=1}^m f_{j,i}(\mathbf{u})\,
\partial_{x_j}\varphi) = 0$. -/
@[expose] def IsWeakSolutionConservationLaw (Ω : Set (Euc (Fin (m + 1))))
    (F_u : Fin N → VectorMeasure (Euc (Fin (m + 1))) (Euc (Fin (m + 1)))) :
    Prop :=
  IsOpen Ω ∧ (∀ i, IsConcentratedOn (F_u i) Ω) ∧
  ∀ (i : Fin N) (φ : Euc (Fin (m + 1)) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω → ∫ᵛ y, gradient φ y ∂[innerSL ℝ; F_u i] = 0

/-- **Theorem 12.1(i)–(ii) (Representation & Normal-Trace Recovery, `main.tex` lines 4931–4943 and
5007–5019, Eqs. 12.5–12.6)**: given a vector Cauchy flux $\mathcal{F}$ balancing signed production
measures $\sigma$ on open $\Omega \subseteq \mathbb{R}^n$, there exists a unique matrix-valued
field $\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(\Omega; \mathbb{R}^{N \times n})$ solving
$-\mathrm{div}\,\mathbf{F}_i = \sigma_i$ and recovering $\mathcal{F}_{i, U}(S) =
(\mathbf{F}_i \cdot \nu)_{\partial U}(S)$ for all $U \in \mathcal{O}_\mu$ and Borel $S \subseteq
\partial U$. -/
theorem representing_matrixExtendedDivMeasure_of_isVectorCauchyFlux {Ω : Set (Euc (Fin n))}
    {σ : Fin N → SignM n} {μ : Measure (Euc (Fin n))}
    {ℱ : Fin N → Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsVectorCauchyFlux Ω σ μ ℱ) :
    ∃! F : Fin N → VecM n, IsMatrixExtendedDivMeasure Ω F ∧
      (∀ i, -divMeasure Ω (F i) = σ i) ∧
      ∀ (i : Fin N), ∀ U ∈ adaptedOpenClass Ω μ, ∀ ν : SignM n,
        HasNormalTraceMeasure Ω (F i) U ν →
        ∀ S, MeasurableSet S → S ⊆ frontier U → ℱ i U S = ν S := by
  have hex (i : Fin N) :=
    (existsUnique_representing_divMeasureField_of_isCauchyFlux (hℱ i)).1
  choose F hF_spec hF_uniq using hex
  refine ⟨F, ⟨fun i ↦ (hF_spec i).1, fun i ↦ (hF_spec i).2.1, fun i ↦ (hF_spec i).2.2⟩,
    fun G ⟨hG1, hG2, hG3⟩ ↦ funext fun i ↦ hF_uniq i (G i) ⟨hG1 i, hG2 i, hG3 i⟩⟩

/-- **Theorem 12.1(i)–(ii) (Equivalence Form on Any Open Set $U$, `main.tex` lines 5007–5019)**:
on any open set $U \subseteq \mathbb{R}^n$ with production measures $\sigma_i$ concentrated on $U$,
existence of a vector Cauchy flux balancing $\sigma$ is equivalent to existence of a matrix
extended divergence-measure field $\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(U; \mathbb{R}^{N
\times n})$ solving the divergence-form PDE system $-\mathrm{div}\,\mathbf{F} = \sigma$ (Eqs.
12.5 / 12.8). -/
theorem balance_law_iff_div_pde_system {U : Set (Euc (Fin n))} (hU : IsOpen U)
    {σ : Fin N → SignM n} (hσ : ∀ i, IsConcentratedOn (σ i) U) :
    (∃ (μ : Measure (Euc (Fin n))) (ℱ : Fin N → Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ),
      IsVectorCauchyFlux U σ μ ℱ) ↔
    (∃ F : Fin N → VecM n, IsMatrixExtendedDivMeasure U F ∧
      ∀ i : Fin N, -divMeasure U (F i) = σ i) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact ⟨fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩,
      fun _ ↦ ⟨0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  · constructor
    · rintro ⟨μ, ℱ, hℱ⟩
      obtain ⟨F, ⟨hF_dm, hF_div, -⟩, -⟩ :=
        representing_matrixExtendedDivMeasure_of_isVectorCauchyFlux hℱ
      exact ⟨F, hF_dm, hF_div⟩
    · rintro ⟨F, hF_dm, hF_div⟩
      let μ : Measure (Euc (Fin n)) := ∑ i : Fin N, (F i).variation
      have : IsFiniteMeasure μ := by
        change IsFiniteMeasure (∑ i ∈ Finset.univ, (F i).variation)
        refine ⟨?_⟩
        rw [finset_sum_measure_apply]
        exact ENNReal.sum_lt_top.mpr fun i _ ↦ measure_lt_top (F i).variation univ
      have hμ_conc : IsMeasureConcentratedOn μ U := by
        rw [isMeasureConcentratedOn_iff]
        change (∑ i ∈ Finset.univ, (F i).variation) Uᶜ = 0
        rw [finset_sum_measure_apply]
        exact Finset.sum_eq_zero fun i _ ↦
          isConcentratedOn_iff.mp (isExtendedDivMeasure_iff.mp (hF_dm i)).1
      refine ⟨μ, fun i ↦ normalTraceCauchyFlux ⟨U, hU⟩ (F i), fun i ↦ ?_⟩
      have hFi_le : (F i).variation ≤ μ := fun s ↦ by
        change (F i).variation s ≤ (∑ j ∈ Finset.univ, (F j).variation) s
        rw [finset_sum_measure_apply]
        exact Finset.single_le_sum (f := fun j ↦ (F j).variation s) (fun _ _ ↦ zero_le)
          (Finset.mem_univ i)
      rw [← hF_div i]
      exact isCauchyFlux_normalTraceCauchyFlux ⟨U, hU⟩ (hF_dm i) hμ_conc hFi_le

/-- Specialization of Theorem 12.1(i) to zero-production conservation laws Eq. (12.12):
`IsWeakSolutionConservationLaw Ω F_u` is equivalent to `IsMatrixExtendedDivMeasure Ω F_u ∧
∀ i, divMeasure Ω (F_u i) = 0`. -/
theorem isWeakSolutionConservationLaw_iff_divMeasure_eq_zero {Ω : Set (Euc (Fin (m + 1)))}
    {F_u : Fin N → VectorMeasure (Euc (Fin (m + 1))) (Euc (Fin (m + 1)))} :
    IsWeakSolutionConservationLaw Ω F_u ↔
      IsOpen Ω ∧ IsMatrixExtendedDivMeasure Ω F_u ∧ ∀ i, divMeasure Ω (F_u i) = 0 := by
  refine ⟨fun ⟨hΩ, hconc, hzero⟩ ↦ ⟨hΩ, fun i ↦ ?_, fun i ↦ ?_⟩,
    fun ⟨hΩ, hdm, hdiv0⟩ ↦ ⟨hΩ, fun i ↦ (isExtendedDivMeasure_iff.mp (hdm i)).1,
      fun i φ hφ hc hs ↦ ?_⟩⟩
  · exact (isExtendedDivMeasure_and_divMeasure_eq_of_integral_smooth_eq hΩ (hconc i)
      (isConcentratedOn_zero Ω) fun φ hφ hc hs ↦ by
        rw [VectorMeasure.integral_zero_vectorMeasure, hzero i φ hφ hc hs, neg_zero]).1
  · exact (isExtendedDivMeasure_and_divMeasure_eq_of_integral_smooth_eq hΩ (hconc i)
      (isConcentratedOn_zero Ω) fun φ hφ hc hs ↦ by
        rw [VectorMeasure.integral_zero_vectorMeasure, hzero i φ hφ hc hs, neg_zero]).2
  · have h1 := integral_divMeasure_eq_neg_integral_gradient_smooth hΩ (hdm i) hφ hc hs
    rw [hdiv0 i, VectorMeasure.integral_zero_vectorMeasure] at h1
    linarith

/-- **Theorem 12.1(iii) (Weak Rankine–Hugoniot Normal-Trace Continuity, `main.tex` lines
5020–5024)**: if $\mathrm{div}\,\mathbf{F} = 0$ on $\Omega$ (Eq. 12.9) and $\mathbf{F}$ does not
concentrate on $\partial U$ (`∀ i, (F i).variation (frontier U) = 0`) for $U \in \mathcal{O}_\mu$
with $\overline{U}^{\mathrm{c}} \in \mathcal{O}_\mu$, then the interior and exterior normal-trace
measures of $\mathbf{F}_i$ across $\partial U$ agree ($\mathcal{F}_{i, U} =
-\mathcal{F}_{i, \overline{U}^{\mathrm{c}}}$). -/
theorem weak_rankine_hugoniot_matrixExtendedDivMeasure {Ω U : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {F : Fin N → VecM n} (hF : IsMatrixExtendedDivMeasure Ω F)
    (hdiv0 : ∀ i : Fin N, divMeasure Ω (F i) = 0) {μ : Measure (Euc (Fin n))}
    [IsFiniteMeasure μ] (hμ_conc : IsMeasureConcentratedOn μ Ω)
    (hFμ : ∀ i : Fin N, (F i).variation ≤ μ)
    (hU : U ∈ adaptedOpenClass Ω μ) (hUc : (closure U)ᶜ ∈ globalAdaptedOpenClass Ω μ)
    (hμ_fr : μ (frontier U) = 0) (i : Fin N) :
    let ℱi := normalTraceCauchyFlux ⟨Ω, hΩ⟩ (F i)
    cauchyFluxMeasure Ω ℱi U = -complementCauchyFluxMeasure Ω ℱi U ∧
    ∀ S, MeasurableSet S → S ⊆ frontier U →
      ℱi U S = -complementCauchyFluxMeasure Ω ℱi U S := by
  intro ℱi
  have hCF : IsCauchyFlux Ω 0 μ ℱi := by
    have h1 := isCauchyFlux_normalTraceCauchyFlux ⟨Ω, hΩ⟩ (hF i) hμ_conc (hFμ i)
    simp only [TopologicalSpace.Opens.coe_mk] at h1
    rwa [hdiv0 i, neg_zero] at h1
  have h0_fr : (0 : SignM n).variation (frontier U) = 0 := by simp
  exact cauchyFlux_eq_neg_complementCauchyFluxMeasure hCF hU hUc hμ_fr h0_fr

end BalanceLawsAndPDEs

end Papers.arxiv_2410_09214
