module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lénaïc Chizat, "Annealed Sinkhorn for
   Optimal Transport: convergence, regularization path and debiasing", arXiv:2408.11620 (v1),
   https://arxiv.org/abs/2408.11620v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11620.KLDivergence
public import TauCeti.Data.Matrix.EntropicTransport
public import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Entropic Optimal Transport, Projection Rounding, and Stability

Foundational bridges and variational theory for finite OT and entropic OT (EOT): simplex and
polytope compactness, oscillation bounds, OT primal/dual attainment, Altschuler-Weed-Rigollet
projection rounding, EOT strong duality, Schrödinger equations, uniqueness, and stability.

## Main declarations

* `inSimplex_iff_mem_stdSimplex`, `inTransportPolytope_iff_mem_transportPolytope`,
  `isCompact_inMatSimplex`, `isCompact_inRowFreePolytope`, `isCompact_inTransportPolytope`.
* `exists_isMinOn_otVal`, `exists_isKantorovichPotential`,
  `isKantorovichPotential_of_complementary_slackness`: OT attainment and duality.
* `projectTransportPlan_inTransportPolytope`, `l1NormMat_projectTransportPlan_sub_le`,
  `lem_altschuler`: Altschuler-Weed-Rigollet projection and rounding bound.
* `eotDualObj_le_eotObj`, `diagScale_gibbs_isMinOn_eotObj`, `eotDualObj_eq_of_diagScale_gibbs`,
  `gibbs_dual_formula_counterexample`, `eotVal_exists_unique_min`, `gibbs_stability`,
  `gibbs_stability_dual_unique`: EOT duality, counterexample, uniqueness, and stability.

## Source correspondence

* `main.tex`: Section 1 (`eq:OT`, `eq:EOT`), Section 2.3
  (`alg:projection`, `lem:altschuler`, lines 308-329), and Appendix B (`lem:gibbs-plan-optimal`,
  `eq:schrodinger-system`, lines 692-735).
* Source note (`lem:gibbs-plan-optimal`, `main.tex:715, 724`): the dual maximizer for
  `π_t = diag(a_t) exp(-β_t c) diag(b_t)` is `(β_t⁻¹ log(m a_t), β_t⁻¹ log(n b_t))` rather than
  `(log(a_t / m), log(b_t / n))` (`gibbs_dual_formula_counterexample`).
-/

public section

open Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2408_11620

/-! ### Canonical carrier bridges, compactness, and oscillation bounds -/

/-- A vector lies in `InSimplex` iff it is the weights of `Convexity.StdSimplex ℝ (Fin d)`. -/
theorem inSimplex_iff_mem_stdSimplex {d : ℕ} {p : Fin d → ℝ} : InSimplex p ↔
    p ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin d) ↦ (t.weights : Fin d → ℝ)) := by
  rw [inSimplex_def, Convexity.StdSimplex.range_toFun_comp_weights]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]

/-- `InTransportPolytope p q π` coincides with membership in `Matrix.transportPolytope p q`. -/
theorem inTransportPolytope_iff_mem_transportPolytope {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    {π : Matrix (Fin m) (Fin n) ℝ} :
    InTransportPolytope p q π ↔ π ∈ Matrix.transportPolytope p q := by
  rw [inTransportPolytope_def, Matrix.mem_transportPolytope]

/-- The transport polytope `Γ(p, q)` is nonempty whenever `p ∈ Δ_m` and `q ∈ Δ_n`. -/
theorem inTransportPolytope_nonempty {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InSimplex p) (hq : InSimplex q) : ∃ π, InTransportPolytope p q π := by
  obtain ⟨hp0, hpsum⟩ := (inSimplex_def p).mp hp; obtain ⟨hq0, hqsum⟩ := (inSimplex_def q).mp hq
  exact ⟨Matrix.of fun i j ↦ p i * q j, (inTransportPolytope_def _ _ _).mpr
    ⟨fun i j ↦ mul_nonneg (hp0 i) (hq0 j), (Matrix.hasMarginals_def _ _ _).mpr
      ⟨fun i ↦ by simp only [Matrix.of_apply, ← Finset.mul_sum, hqsum, mul_one],
       fun j ↦ by simp only [Matrix.of_apply, ← Finset.sum_mul, hpsum, one_mul]⟩⟩⟩

private lemma l1NormVec_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ l1NormVec u :=
  (l1NormVec_def u) ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma l1NormMat_nonneg {m n : ℕ} (π : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ l1NormMat π :=
  (l1NormMat_def π) ▸ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma isClosed_nonneg_matrix (m n : ℕ) :
    IsClosed { π : Matrix (Fin m) (Fin n) ℝ | ∀ i j, 0 ≤ π i j } := by
  rw [show { π : Matrix (Fin m) (Fin n) ℝ | ∀ i j, 0 ≤ π i j } =
      ⋂ i : Fin m, ⋂ j : Fin n, { π | 0 ≤ π i j } by ext π; simp]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop)

/-- The matrix simplex `Δ_{m × n}` is compact. -/
theorem isCompact_inMatSimplex (m n : ℕ) :
    IsCompact { π : Matrix (Fin m) (Fin n) ℝ | InMatSimplex π } := by
  refine IsCompact.of_isClosed_subset
    (IsCompact.matrix (isCompact_Icc (a := (0 : ℝ)) (b := 1))) ?_ fun π hπ i j ↦ ?_
  · rw [show { π : Matrix (Fin m) (Fin n) ℝ | InMatSimplex π } =
        { π | ∀ i j, 0 ≤ π i j } ∩ { π | ∑ i, ∑ j, π i j = 1 } from Set.ext inMatSimplex_def]
    exact (isClosed_nonneg_matrix m n).inter (isClosed_eq (by fun_prop) continuous_const)
  · obtain ⟨hπ0, hπsum⟩ := (inMatSimplex_def π).mp hπ
    have hrow := Finset.single_le_sum (fun j' _ ↦ hπ0 i j') (Finset.mem_univ j)
    have htot := Finset.single_le_sum (f := fun i' ↦ ∑ j', π i' j')
      (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hπ0 i' j') (Finset.mem_univ i)
    exact ⟨hπ0 i j, by linarith⟩

/-- The one-sided marginal polytope `Γ(*, q)` is compact. -/
theorem isCompact_inRowFreePolytope {m n : ℕ} (q : Fin n → ℝ) :
    IsCompact { π : Matrix (Fin m) (Fin n) ℝ | InRowFreePolytope q π } := by
  refine IsCompact.of_isClosed_subset
    (IsCompact.matrix (isCompact_Icc (a := (0 : ℝ)) (b := ∑ j, |q j|))) ?_ fun π hπ i j ↦ ?_
  · rw [show { π : Matrix (Fin m) (Fin n) ℝ | InRowFreePolytope q π } =
        { π | ∀ i j, 0 ≤ π i j } ∩ ⋂ j : Fin n, { π | ∑ i, π i j = q j } by
      ext π; simp [inRowFreePolytope_def, colMarginals_apply]]
    exact (isClosed_nonneg_matrix m n).inter
      (isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const)
  · obtain ⟨hπ0, hπcol⟩ := (inRowFreePolytope_def q π).mp hπ
    have hcolj := hπcol j; rw [colMarginals_apply] at hcolj
    exact ⟨hπ0 i j, by linarith [Finset.single_le_sum (fun i' _ ↦ hπ0 i' j) (Finset.mem_univ i),
      Finset.single_le_sum (fun j' _ ↦ abs_nonneg (q j')) (Finset.mem_univ j), le_abs_self (q j)]⟩

/-- The transport polytope `Γ(p, q)` is compact. -/
theorem isCompact_inTransportPolytope {m n : ℕ} (p : Fin m → ℝ) (q : Fin n → ℝ) :
    IsCompact { π : Matrix (Fin m) (Fin n) ℝ | InTransportPolytope p q π } := by
  rw [show { π : Matrix (Fin m) (Fin n) ℝ | InTransportPolytope p q π } =
      { π | (∀ i j, 0 ≤ π i j) ∧ Matrix.HasMarginals π p q } from
    Set.ext (inTransportPolytope_def p q)]
  exact Matrix.isCompact_setOf_nonneg_hasMarginals p q

private lemma inf'_le_c_le_sup' {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    Finset.inf' Finset.univ Finset.univ_nonempty (fun p : Fin m × Fin n ↦ c p.1 p.2) ≤ c i j ∧
      c i j ≤ Finset.sup' Finset.univ Finset.univ_nonempty (fun p : Fin m × Fin n ↦ c p.1 p.2) :=
  ⟨Finset.inf'_le (fun p : Fin m × Fin n ↦ c p.1 p.2) (Finset.mem_univ (i, j)),
    Finset.le_sup' (fun p : Fin m × Fin n ↦ c p.1 p.2) (Finset.mem_univ (i, j))⟩

/-- The oscillation seminorm `oscNorm c` is nonnegative. -/
theorem oscNorm_nonneg {m n : ℕ} [NeZero m] [NeZero n] (c : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ oscNorm c :=
  (oscNorm_def c) ▸ by linarith [inf'_le_c_le_sup' c ⟨0, NeZero.pos m⟩ ⟨0, NeZero.pos n⟩]

/-- Any two entries of `c` differ by at most `oscNorm c`. -/
theorem abs_sub_le_oscNorm {m n : ℕ} [NeZero m] [NeZero n] (c : Matrix (Fin m) (Fin n) ℝ)
    (i i' : Fin m) (j j' : Fin n) : |c i j - c i' j'| ≤ oscNorm c := by
  rw [oscNorm_def, abs_le]
  constructor <;> linarith [inf'_le_c_le_sup' c i j, inf'_le_c_le_sup' c i' j']

/-- Difference of Frobenius inner products against `c` for equal-mass matrices:
`|⟨c, π⟩ - ⟨c, γ⟩| ≤ (‖c‖_osc / 2) * ‖π - γ‖_1`. -/
theorem matInner_sub_le_half_oscNorm_mul_l1NormMat {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {π γ : Matrix (Fin m) (Fin n) ℝ}
    (hsum : ∑ i, ∑ j, π i j = ∑ i, ∑ j, γ i j) :
    |matInner c π - matInner c γ| ≤
      (oscNorm c / 2) * l1NormMat (fun i j ↦ π i j - γ i j) := by
  let mid : ℝ := (Finset.sup' Finset.univ Finset.univ_nonempty (fun p : Fin m × Fin n ↦ c p.1 p.2)
    + Finset.inf' Finset.univ Finset.univ_nonempty (fun p : Fin m × Fin n ↦ c p.1 p.2)) / 2
  have hmid : ∀ i j, |c i j - mid| ≤ oscNorm c / 2 := fun i j ↦ by
    rw [oscNorm_def, abs_le]; have h := inf'_le_c_le_sup' c i j
    dsimp only [mid]; constructor <;> linarith
  have heq : matInner c π - matInner c γ = ∑ i, ∑ j, (c i j - mid) * (π i j - γ i j) := by
    rw [matInner_def, matInner_def]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]; ring
  have hl1 : l1NormMat (fun i j ↦ π i j - γ i j) = ∑ i, ∑ j, |π i j - γ i j| := l1NormMat_def _
  rw [heq, hl1, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hmid i j) (abs_nonneg _)))

/-- Oscillation bound on inner products of equal-mass matrices. -/
theorem matInner_sub_le_oscNorm_mul_l1NormMat {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {π γ : Matrix (Fin m) (Fin n) ℝ}
    (hsum : ∑ i, ∑ j, π i j = ∑ i, ∑ j, γ i j) :
    |matInner c π - matInner c γ| ≤ oscNorm c * l1NormMat (fun i j ↦ π i j - γ i j) :=
  (matInner_sub_le_half_oscNorm_mul_l1NormMat c hsum).trans (mul_le_mul_of_nonneg_right
    (by linarith [oscNorm_nonneg c]) (l1NormMat_nonneg _))

/-- `supNormVec u` is nonnegative. -/
theorem supNormVec_nonneg {d : ℕ} [NeZero d] (u : Fin d → ℝ) : 0 ≤ supNormVec u :=
  (supNormVec_def u) ▸ (abs_nonneg _).trans
    (Finset.le_sup' (fun i ↦ |u i|) (Finset.mem_univ ⟨0, NeZero.pos d⟩))

/-- Every coordinate satisfies `|u i| ≤ supNormVec u`. -/
theorem abs_le_supNormVec {d : ℕ} [NeZero d] (u : Fin d → ℝ) (i : Fin d) : |u i| ≤ supNormVec u :=
  (supNormVec_def u) ▸ Finset.le_sup' (fun k ↦ |u k|) (Finset.mem_univ i)

/-- `supNormVec u ≤ r` when `|u i| ≤ r` for all `i`. -/
theorem supNormVec_le_of_forall {d : ℕ} [NeZero d] {u : Fin d → ℝ} {r : ℝ}
    (h : ∀ i, |u i| ≤ r) : supNormVec u ≤ r :=
  (supNormVec_def u) ▸ Finset.sup'_le _ _ fun i _ ↦ h i

/-- `shiftOscSemiNorm u v` is nonnegative. -/
theorem shiftOscSemiNorm_nonneg {m n : ℕ} [NeZero m] [NeZero n] (u : Fin m → ℝ) (v : Fin n → ℝ) :
    0 ≤ shiftOscSemiNorm u v :=
  (shiftOscSemiNorm_def u v) ▸ Real.sInf_nonneg fun _ ⟨_, h⟩ ↦
    h ▸ add_nonneg (supNormVec_nonneg _) (supNormVec_nonneg _)

/-- Any constant shift `lam` bounds `shiftOscSemiNorm u v` from above. -/
theorem shiftOscSemiNorm_le {m n : ℕ} [NeZero m] [NeZero n]
    (u : Fin m → ℝ) (v : Fin n → ℝ) (lam : ℝ) :
    shiftOscSemiNorm u v ≤ supNormVec (fun i ↦ u i - lam) + supNormVec (fun j ↦ v j + lam) :=
  (shiftOscSemiNorm_def u v) ▸ csInf_le ⟨0, fun _ ⟨_, h⟩ ↦
    h ▸ add_nonneg (supNormVec_nonneg _) (supNormVec_nonneg _)⟩ ⟨lam, rfl⟩

/-- Adding `(c, -c)` preserves `shiftOscSemiNorm`. -/
theorem shiftOscSemiNorm_add_const_sub_const {m n : ℕ} [NeZero m] [NeZero n]
    (u : Fin m → ℝ) (v : Fin n → ℝ) (c : ℝ) :
    shiftOscSemiNorm (fun i ↦ u i + c) (fun j ↦ v j - c) = shiftOscSemiNorm u v := by
  rw [shiftOscSemiNorm_def, shiftOscSemiNorm_def]; congr 1; ext r
  exact ⟨fun ⟨l, h⟩ ↦ ⟨l - c, h ▸ by
      congr 1 <;> exact congrArg supNormVec (funext fun _ ↦ by ring)⟩,
    fun ⟨l, h⟩ ↦ ⟨l + c, h ▸ by
      congr 1 <;> exact congrArg supNormVec (funext fun _ ↦ by ring)⟩⟩

/-! ### Optimal transport attainment and Kantorovich duality -/

private lemma continuous_matInner {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ) :
    Continuous fun π : Matrix (Fin m) (Fin n) ℝ ↦ matInner c π := by
  simp_rw [matInner_def]; fun_prop

private lemma vecInner_add_eq_sum_sum_of_hasMarginals {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    {π : Matrix (Fin m) (Fin n) ℝ} (hπ : Matrix.HasMarginals π p q)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    vecInner u p + vecInner v q = ∑ i, ∑ j, (u i + v j) * π i j := by
  simp only [vecInner_def, mul_comm (u _) (p _), mul_comm (v _) (q _), ← hπ.sum_sum_mul_add u v]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma vecInner_add_le_matInner_of_feasible {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} {γ : Matrix (Fin m) (Fin n) ℝ}
    (hγ : InTransportPolytope p q γ) {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hfeas : ∀ i j, u i + v j ≤ c i j) : vecInner u p + vecInner v q ≤ matInner c γ := by
  obtain ⟨hγ0, hγm⟩ := (inTransportPolytope_def p q γ).mp hγ
  rw [vecInner_add_eq_sum_sum_of_hasMarginals hγm, matInner_def]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (hfeas i j) (hγ0 i j)

private lemma bddBelow_otVal_set {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) :
    BddBelow { r : ℝ | ∃ π, InTransportPolytope p q π ∧ r = matInner c π } := by
  rw [show { r : ℝ | ∃ π, InTransportPolytope p q π ∧ r = matInner c π } =
      (fun π ↦ matInner c π) '' { π | InTransportPolytope p q π } by ext r; simp [eq_comm]]
  exact ((isCompact_inTransportPolytope p q).image (continuous_matInner c)).bddBelow

/-- Every feasible transport plan has cost at least `otVal c p q`. -/
theorem otVal_le_matInner {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    {γ : Matrix (Fin m) (Fin n) ℝ} (hγ : InTransportPolytope p q γ) :
    otVal c p q ≤ matInner c γ :=
  (otVal_def c p q) ▸ csInf_le (bddBelow_otVal_set c p q) ⟨γ, hγ, rfl⟩

/-- Weak duality for finite optimal transport. -/
theorem vecInner_add_le_otVal {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} (hp : InSimplex p) (hq : InSimplex q)
    {u : Fin m → ℝ} {v : Fin n → ℝ} (hfeas : ∀ i j, u i + v j ≤ c i j) :
    vecInner u p + vecInner v q ≤ otVal c p q := by
  obtain ⟨π₀, hπ₀⟩ := inTransportPolytope_nonempty hp hq
  rw [otVal_def]; exact le_csInf ⟨matInner c π₀, π₀, hπ₀, rfl⟩ fun _ ⟨π, hπ, h⟩ ↦
    h ▸ vecInner_add_le_matInner_of_feasible c hπ hfeas

private noncomputable def pmfOfSimplex {d : ℕ} {p : Fin d → ℝ} (hp : InSimplex p) : PMF (Fin d) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (p i)) <| by
    have hp' := (inSimplex_def p).mp hp
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp'.1 i), hp'.2, ENNReal.ofReal_one]

private lemma pmfOfSimplex_toReal {d : ℕ} {p : Fin d → ℝ} (hp : InSimplex p) (i : Fin d) :
    (pmfOfSimplex hp i).toReal = p i := by
  rw [pmfOfSimplex, PMF.ofFintype_apply, ENNReal.toReal_ofReal (((inSimplex_def p).mp hp).1 i)]

/-- Strong Kantorovich duality and joint primal/dual attainment for `otVal`. -/
theorem otVal_eq_finiteDualValue_and_exists {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} (hp : InSimplex p) (hq : InSimplex q) :
    ∃ (π : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ),
      InTransportPolytope p q π ∧ matInner c π = otVal c p q ∧
      (∀ γ, InTransportPolytope p q γ → matInner c π ≤ matInner c γ) ∧
      IsKantorovichPotential c p q u v := by
  let μ := pmfOfSimplex hp; let ν := pmfOfSimplex hq
  let cProd : Fin m × Fin n → ℝ := fun x ↦ c x.1 x.2
  obtain ⟨A, u, v, hAmin, hfeas, hduality⟩ := TauCeti.exists_cost_eq_finiteDualValue cProd μ ν
  let π : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ A.toRealFun (i, j)
  have hπ_in : InTransportPolytope p q π := (inTransportPolytope_def p q π).mpr
    ⟨fun i j ↦ A.toRealFun_nonneg (i, j), (Matrix.hasMarginals_def π p q).mpr
      ⟨fun i ↦ by simpa [π, μ, pmfOfSimplex_toReal hp i] using A.sum_toRealFun_row i,
       fun j ↦ by simpa [π, ν, pmfOfSimplex_toReal hq j] using A.sum_toRealFun_col j⟩⟩
  have hcost_π : A.cost cProd = matInner c π := by
    rw [TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type, matInner_def]; rfl
  have hdual_eq : TauCeti.finiteDualValue μ ν u v = vecInner u p + vecInner v q := by
    simp only [TauCeti.finiteDualValue_def, vecInner_def, μ, ν, pmfOfSimplex_toReal, mul_comm]
  have hπ_min : ∀ γ, InTransportPolytope p q γ → matInner c π ≤ matInner c γ := fun γ hγ ↦ by
    obtain ⟨hγ0, hγm⟩ := (inTransportPolytope_def p q γ).mp hγ
    obtain ⟨hrow, hcol⟩ := (Matrix.hasMarginals_def γ p q).mp hγm
    have hf : (fun x : Fin m × Fin n ↦ γ x.1 x.2) ∈ TauCeti.RealPlans μ ν :=
      ⟨fun x ↦ hγ0 x.1 x.2, fun i ↦ by simpa [μ, pmfOfSimplex_toReal hp i] using hrow i,
       fun j ↦ by simpa [ν, pmfOfSimplex_toReal hq j] using hcol j⟩
    rw [← hcost_π, ← show (TauCeti.TransportMatrix.ofRealFun hf).cost cProd = matInner c γ by
      rw [TauCeti.TransportMatrix.cost_ofRealFun cProd hf, Fintype.sum_prod_type, matInner_def]]
    exact hAmin _
  have hot : matInner c π = otVal c p q := le_antisymm ((otVal_def c p q) ▸
    le_csInf ⟨matInner c π, π, hπ_in, rfl⟩ fun _ ⟨γ, hγ, h⟩ ↦ h ▸ hπ_min γ hγ)
    (otVal_le_matInner c hπ_in)
  exact ⟨π, u, v, hπ_in, hot, hπ_min, (isKantorovichPotential_def c p q u v).mpr
    ⟨hfeas, by rw [← hdual_eq, ← hduality, hcost_π, hot]⟩⟩

/-- Existence of an optimal transport plan in `Γ(p, q)` when `p ∈ Δ_m` and `q ∈ Δ_n`. -/
theorem exists_isMinOn_otVal {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} (hp : InSimplex p) (hq : InSimplex q) :
    ∃ π, InTransportPolytope p q π ∧ matInner c π = otVal c p q ∧
      ∀ γ, InTransportPolytope p q γ → matInner c π ≤ matInner c γ :=
  let ⟨π, _, _, hπ, hot, hmin, _⟩ := otVal_eq_finiteDualValue_and_exists c hp hq
  ⟨π, hπ, hot, hmin⟩

/-- Existence of Kantorovich potentials for `OT(p, q)` when `p ∈ Δ_m` and `q ∈ Δ_n`. -/
theorem exists_isKantorovichPotential {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} (hp : InSimplex p) (hq : InSimplex q) :
    ∃ u v, IsKantorovichPotential c p q u v :=
  let ⟨_, u, v, _, _, _, hpot⟩ := otVal_eq_finiteDualValue_and_exists c hp hq; ⟨u, v, hpot⟩

/-- Complementary slackness certificate for OT primal/dual optimality. -/
theorem isKantorovichPotential_of_complementary_slackness {m n : ℕ}
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    {π : Matrix (Fin m) (Fin n) ℝ} (hπ : InTransportPolytope p q π)
    {u : Fin m → ℝ} {v : Fin n → ℝ} (hfeas : ∀ i j, u i + v j ≤ c i j)
    (hcs : ∀ i j, 0 < π i j → u i + v j = c i j) :
    IsKantorovichPotential c p q u v ∧ matInner c π = otVal c p q := by
  obtain ⟨hπ0, hπm⟩ := (inTransportPolytope_def p q π).mp hπ
  have heq : vecInner u p + vecInner v q = matInner c π := by
    rw [vecInner_add_eq_sum_sum_of_hasMarginals hπm, matInner_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases (hπ0 i j).eq_or_lt with h0 | hpos; · simp [← h0]
    · rw [hcs i j hpos]
  have hot : matInner c π = otVal c p q := le_antisymm ((otVal_def c p q) ▸
    le_csInf ⟨matInner c π, π, hπ, rfl⟩ fun _ ⟨γ, hγ, h⟩ ↦
      h ▸ (heq ▸ vecInner_add_le_matInner_of_feasible c hγ hfeas)) (otVal_le_matInner c hπ)
  exact ⟨(isKantorovichPotential_def c p q u v).mpr ⟨hfeas, heq.trans hot⟩, hot⟩

/-! ### Altschuler-Weed-Rigollet projection (`alg:projection`, `lem:altschuler`) -/

private lemma refPlan_pos {m n : ℕ} [NeZero m] [NeZero n] (i : Fin m) (j : Fin n) :
    0 < refPlan m n i j :=
  (refPlan_apply m n i j) ▸ inv_pos.mpr
    (mul_pos (Nat.cast_pos.mpr (NeZero.pos m)) (Nat.cast_pos.mpr (NeZero.pos n)))

private noncomputable def projStep1 {m n : ℕ} (p : Fin m → ℝ) (π : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ min 1 (p i / rowMarginals π i) * π i j

private noncomputable def projStep2 {m n : ℕ} (p : Fin m → ℝ) (q : Fin n → ℝ)
    (π : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ projStep1 p π i j * min 1 (q j / colMarginals (projStep1 p π) j)

private lemma min_one_div_mul {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    min 1 (t / s) * s = min s t := by
  rcases hs.eq_or_lt with rfl | hpos
  · simpa using (min_eq_left ht).symm
  · rw [min_mul_of_nonneg _ _ hpos.le, one_mul, div_mul_cancel₀ _ hpos.ne']

private lemma projStep1_nonneg {m n : ℕ} {p : Fin m → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    {π : Matrix (Fin m) (Fin n) ℝ} (hπ0 : ∀ i j, 0 ≤ π i j) (i : Fin m) (j : Fin n) :
    0 ≤ projStep1 p π i j :=
  mul_nonneg (le_min zero_le_one (div_nonneg (hp0 i)
    ((rowMarginals_apply π i).symm ▸ Finset.sum_nonneg fun _ _ ↦ hπ0 i _))) (hπ0 i j)

private lemma rowMarginals_projStep1 {m n : ℕ} {p : Fin m → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    {π : Matrix (Fin m) (Fin n) ℝ} (hπ0 : ∀ i j, 0 ≤ π i j) (i : Fin m) :
    rowMarginals (projStep1 p π) i = min (rowMarginals π i) (p i) := by
  rw [rowMarginals_apply]; simp only [projStep1, Matrix.of_apply, ← Finset.mul_sum,
    ← rowMarginals_apply]
  exact min_one_div_mul (hp0 i)
    ((rowMarginals_apply π i).symm ▸ Finset.sum_nonneg fun _ _ ↦ hπ0 i _)

private lemma projStep2_nonneg {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ j, 0 ≤ q j) {π : Matrix (Fin m) (Fin n) ℝ}
    (hπ0 : ∀ i j, 0 ≤ π i j) (i : Fin m) (j : Fin n) : 0 ≤ projStep2 p q π i j :=
  mul_nonneg (projStep1_nonneg hp0 hπ0 i j) (le_min zero_le_one (div_nonneg (hq0 j)
    ((colMarginals_apply _ j).symm ▸ Finset.sum_nonneg fun _ _ ↦ projStep1_nonneg hp0 hπ0 _ j)))

private lemma colMarginals_projStep2 {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ j, 0 ≤ q j) {π : Matrix (Fin m) (Fin n) ℝ}
    (hπ0 : ∀ i j, 0 ≤ π i j) (j : Fin n) :
    colMarginals (projStep2 p q π) j = min (colMarginals (projStep1 p π) j) (q j) := by
  rw [colMarginals_apply]; simp only [projStep2, Matrix.of_apply, ← Finset.sum_mul,
    ← colMarginals_apply, mul_comm (colMarginals _ j)]
  exact min_one_div_mul (hq0 j)
    ((colMarginals_apply _ j).symm ▸ Finset.sum_nonneg fun _ _ ↦ projStep1_nonneg hp0 hπ0 _ j)

private lemma rowMarginals_projStep2_le {m n : ℕ} {p : Fin m → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (q : Fin n → ℝ) {π : Matrix (Fin m) (Fin n) ℝ} (hπ0 : ∀ i j, 0 ≤ π i j) (i : Fin m) :
    rowMarginals (projStep2 p q π) i ≤ p i := by
  have h1 : rowMarginals (projStep2 p q π) i ≤ rowMarginals (projStep1 p π) i := by
    rw [rowMarginals_apply, rowMarginals_apply]; exact Finset.sum_le_sum fun j _ ↦
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (projStep1_nonneg hp0 hπ0 i j)).trans_eq
        (mul_one _)
  rw [rowMarginals_projStep1 hp0 hπ0 i] at h1; exact h1.trans (min_le_right _ _)

/-- The Altschuler-Weed-Rigollet projection maps any entrywise nonnegative matrix `π` to a
valid transport plan in `Γ(p, q)` whenever `p ∈ Δ_m` and `q ∈ Δ_n`. -/
theorem projectTransportPlan_inTransportPolytope {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InSimplex p) (hq : InSimplex q) {π : Matrix (Fin m) (Fin n) ℝ}
    (hπ : ∀ i j, 0 ≤ π i j) : InTransportPolytope p q (projectTransportPlan p q π) := by
  obtain ⟨hp0, hpsum⟩ := (inSimplex_def p).mp hp; obtain ⟨hq0, hqsum⟩ := (inSimplex_def q).mp hq
  let π₂ := projStep2 p q π; let Δp : Fin m → ℝ := fun i ↦ p i - rowMarginals π₂ i
  let Δq : Fin n → ℝ := fun j ↦ q j - colMarginals π₂ j; let mass : ℝ := l1NormVec Δp
  have hΔp0 : ∀ i, 0 ≤ Δp i := fun i ↦ sub_nonneg.mpr (rowMarginals_projStep2_le hp0 q hπ i)
  have hΔq0 : ∀ j, 0 ≤ Δq j := fun j ↦
    sub_nonneg.mpr ((colMarginals_projStep2 hp0 hq0 hπ j).symm ▸ min_le_right _ _)
  have hsum_Δp : ∑ i, Δp i = 1 - ∑ i, ∑ j, π₂ i j := by
    simp only [Δp, Finset.sum_sub_distrib, hpsum, rowMarginals_apply]
  have hsum_Δq : ∑ j, Δq j = 1 - ∑ i, ∑ j, π₂ i j := by
    simp only [Δq, Finset.sum_sub_distrib, hqsum, colMarginals_apply, Finset.sum_comm]
  have hmass_eq : mass = ∑ i, Δp i :=
    (l1NormVec_def Δp).trans (Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hΔp0 i))
  have hΔq_sum : ∑ j, Δq j = mass := hsum_Δq.trans (hsum_Δp.symm.trans hmass_eq.symm)
  have hproj_eq : ∀ i j, projectTransportPlan p q π i j = π₂ i j + Δp i * Δq j / mass :=
    fun i j ↦ projectTransportPlan_apply p q π i j
  refine (inTransportPolytope_def p q _).mpr ⟨fun i j ↦ (hproj_eq i j).symm ▸
    add_nonneg (projStep2_nonneg hp0 hq0 hπ i j)
      (div_nonneg (mul_nonneg (hΔp0 i) (hΔq0 j)) (l1NormVec_nonneg Δp)),
    (Matrix.hasMarginals_def _ p q).mpr ?_⟩
  rcases (l1NormVec_nonneg Δp).eq_or_lt with h0 | hpos
  · have hzp : ∀ i, Δp i = 0 := fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      hΔp0 i').mp (hmass_eq ▸ h0.symm) i (Finset.mem_univ i)
    have hzq : ∀ j, Δq j = 0 := fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      hΔq0 j').mp (hΔq_sum.trans h0.symm) j (Finset.mem_univ j)
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := hzp i; dsimp only [Δp] at hi
      simp only [hproj_eq, hzp, zero_mul, zero_div, add_zero, ← rowMarginals_apply]; linarith
    · have hj := hzq j; dsimp only [Δq] at hj
      simp only [hproj_eq, hzq, mul_zero, zero_div, add_zero, ← colMarginals_apply]; linarith
  · have hmass_pos : 0 < mass := hpos
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [hproj_eq, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
        hΔq_sum, mul_div_cancel_right₀ _ hmass_pos.ne', ← rowMarginals_apply]
      dsimp only [Δp]; ring
    · simp only [hproj_eq, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
        ← hmass_eq, mul_div_cancel_left₀ _ hmass_pos.ne', ← colMarginals_apply]
      dsimp only [Δq]; ring

/-- Entrywise `ℓ₁` error bound for `projectTransportPlan` on `Δ_{m × n}` (`alg:projection`). -/
theorem l1NormMat_projectTransportPlan_sub_le {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InSimplex p) (hq : InSimplex q) {π : Matrix (Fin m) (Fin n) ℝ} (hπ : InMatSimplex π) :
    l1NormMat (fun i j ↦ projectTransportPlan p q π i j - π i j) ≤
      2 * (l1NormVec (fun i ↦ rowMarginals π i - p i) +
        l1NormVec (fun j ↦ colMarginals π j - q j)) := by
  obtain ⟨hp0, _⟩ := (inSimplex_def p).mp hp; obtain ⟨hq0, _⟩ := (inSimplex_def q).mp hq
  obtain ⟨hπ0, hπsum⟩ := (inMatSimplex_def π).mp hπ
  let π₁ := projStep1 p π; let π₂ := projStep2 p q π
  have hproj_sum : ∑ i, ∑ j, projectTransportPlan p q π i j = 1 :=
    ((inMatSimplex_def _).mp ((projectTransportPlan_inTransportPolytope hp hq
      hπ0).inRowFreePolytope.inMatSimplex hq)).2
  have hπ₂_le_proj : ∀ i j, π₂ i j ≤ projectTransportPlan p q π i j := fun i j ↦
    (projectTransportPlan_apply p q π i j).symm ▸ le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (sub_nonneg.mpr (rowMarginals_projStep2_le hp0 q hπ0 i)) (sub_nonneg.mpr
        ((colMarginals_projStep2 hp0 hq0 hπ0 j).symm ▸ min_le_right _ _))) (l1NormVec_nonneg _))
  have hπ₁_le : ∀ i j, π₁ i j ≤ π i j := fun i j ↦
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (hπ0 i j)).trans_eq (one_mul _)
  have hπ₂_le_π : ∀ i j, π₂ i j ≤ π i j := fun i j ↦
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) (projStep1_nonneg hp0 hπ0 i j)).trans_eq
      (mul_one _)).trans (hπ₁_le i j)
  have htri : ∑ i, ∑ j, |projectTransportPlan p q π i j - π i j| ≤
      2 * ∑ i, ∑ j, (π i j - π₂ i j) := by
    have hle : ∑ i, ∑ j, |projectTransportPlan p q π i j - π i j| ≤
        ∑ i, ∑ j, ((projectTransportPlan p q π i j - π₂ i j) + (π i j - π₂ i j)) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        rw [show projectTransportPlan p q π i j - π i j =
          (projectTransportPlan p q π i j - π₂ i j) - (π i j - π₂ i j) by ring]
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr (hπ₂_le_proj i j)),
          abs_of_nonneg (sub_nonneg.mpr (hπ₂_le_π i j))])
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hproj_sum, hπsum] at hle ⊢
    linarith
  have hsub_min : ∀ x y : ℝ, x - min x y = max 0 (x - y) := fun x y ↦ by
    rcases le_total x y with h | h <;> simp [h]
  have hsplit : ∑ i, ∑ j, (π i j - π₂ i j) = ∑ i, (rowMarginals π i - rowMarginals π₁ i) +
      ∑ j, (colMarginals π₁ j - colMarginals π₂ j) := by
    simp only [Finset.sum_sub_distrib, rowMarginals_apply, colMarginals_apply]
    rw [Finset.sum_comm (f := fun j i ↦ π₁ i j), Finset.sum_comm (f := fun j i ↦ π₂ i j)]; ring
  have hstep1 : ∑ i, (rowMarginals π i - rowMarginals π₁ i) ≤
      l1NormVec (fun i ↦ rowMarginals π i - p i) :=
    (l1NormVec_def _).symm ▸ Finset.sum_le_sum fun i _ ↦ by
      rw [rowMarginals_projStep1 hp0 hπ0 i, hsub_min]; exact max_le (abs_nonneg _) (le_abs_self _)
  have hstep2 : ∑ j, (colMarginals π₁ j - colMarginals π₂ j) ≤
      l1NormVec (fun j ↦ colMarginals π j - q j) :=
    (l1NormVec_def _).symm ▸ Finset.sum_le_sum fun j _ ↦ by
      have hcol : colMarginals π₁ j ≤ colMarginals π j :=
        (colMarginals_apply _ j).symm ▸ (colMarginals_apply _ j).symm ▸
          Finset.sum_le_sum fun i _ ↦ hπ₁_le i j
      rw [colMarginals_projStep2 hp0 hq0 hπ0 j, hsub_min]
      exact max_le (abs_nonneg _) ((sub_le_sub_right hcol _).trans (le_abs_self _))
  have hl1 : l1NormMat (fun i j ↦ projectTransportPlan p q π i j - π i j) =
      ∑ i, ∑ j, |projectTransportPlan p q π i j - π i j| := l1NormMat_def _
  linarith

private lemma matInner_projectTransportPlan_sub_le {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InSimplex p) (hq : InSimplex q) {π : Matrix (Fin m) (Fin n) ℝ} (hπ : InMatSimplex π) :
    |matInner c (projectTransportPlan p q π) - matInner c π| ≤
      (l1NormVec (fun i ↦ rowMarginals π i - p i) +
        l1NormVec (fun j ↦ colMarginals π j - q j)) * oscNorm c := by
  have hsum : ∑ i, ∑ j, projectTransportPlan p q π i j = ∑ i, ∑ j, π i j := by
    rw [((inMatSimplex_def _).mp ((projectTransportPlan_inTransportPolytope hp hq
      ((inMatSimplex_def π).mp hπ).1).inRowFreePolytope.inMatSimplex hq)).2,
      ((inMatSimplex_def π).mp hπ).2]
  linarith [matInner_sub_le_half_oscNorm_mul_l1NormMat c hsum,
    mul_le_mul_of_nonneg_left (l1NormMat_projectTransportPlan_sub_le hp hq hπ)
      (by linarith [oscNorm_nonneg c] : 0 ≤ oscNorm c / 2)]

private lemma eotObj_add_inv_mul_klMat_eq_of_diagScale_nonneg {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {β : ℝ} (hβ : 0 < β) {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {γ : Matrix (Fin m) (Fin n) ℝ}
    (hγ : InTransportPolytope (rowMarginals (diagScale a (gibbsKernel β c) b))
      (colMarginals (diagScale a (gibbsKernel β c) b)) γ) :
    (∀ i j, diagScale a (gibbsKernel β c) b i j = 0 → γ i j = 0) ∧
      eotObj c β (diagScale a (gibbsKernel β c) b) +
        β⁻¹ * klMat γ (diagScale a (gibbsKernel β c) b) = eotObj c β γ := by
  let π := diagScale a (gibbsKernel β c) b
  obtain ⟨hγ0, hγm⟩ := (inTransportPolytope_def _ _ _).mp hγ
  obtain ⟨hrow, hcol⟩ := (Matrix.hasMarginals_def _ _ _).mp hγm
  have hπ0 : ∀ i j, 0 ≤ π i j := fun i j ↦ by
    dsimp only [π]; rw [diagScale_apply, gibbsKernel_apply]
    exact mul_nonneg (mul_nonneg (ha i) (Real.exp_pos _).le) (hb j)
  have hsupp : ∀ i j, π i j = 0 → γ i j = 0 := fun i j hπij ↦ by
    dsimp only [π] at hπij; rw [diagScale_apply, gibbsKernel_apply] at hπij
    rcases mul_eq_zero.mp hπij with haiK | hbj
    · rcases mul_eq_zero.mp haiK with hai | hK
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hγ0 i j').mp (by
          simpa [rowMarginals_apply, diagScale_apply, hai] using hrow i) j (Finset.mem_univ j)
      · exact absurd hK (Real.exp_pos _).ne'
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hγ0 i' j).mp (by
        simpa [colMarginals_apply, diagScale_apply, hbj] using hcol j) i (Finset.mem_univ i)
  refine ⟨hsupp, ?_⟩
  let u : Fin m → ℝ := fun i ↦ if a i = 0 then 0 else Real.log ((m : ℝ) * a i)
  let v : Fin n → ℝ := fun j ↦ if b j = 0 then 0 else Real.log ((n : ℝ) * b j)
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hcell : ∀ i j, β * (c i j * γ i j - c i j * π i j) +
        ((γ i j * Real.log (γ i j / refPlan m n i j) - γ i j + refPlan m n i j) -
          (π i j * Real.log (π i j / refPlan m n i j) - π i j + refPlan m n i j)) -
        (γ i j * Real.log (γ i j / π i j) - γ i j + π i j) =
      (γ i j - π i j) * (u i + v j) := fun i j ↦ by
    rcases (hπ0 i j).eq_or_lt with h0 | hπ_pos; · simp [← h0, hsupp i j h0.symm]
    · have ha_pos : a i ≠ 0 := fun h ↦ hπ_pos.ne' (by dsimp [π]; simp [diagScale_apply, h])
      have hb_pos : b j ≠ 0 := fun h ↦ hπ_pos.ne' (by dsimp [π]; simp [diagScale_apply, h])
      have hlog_ref : Real.log (π i j / refPlan m n i j) = u i + v j - β * c i j := by
        have hdiv : π i j / refPlan m n i j =
            ((m : ℝ) * a i) * ((n : ℝ) * b j) * Real.exp (-β * c i j) := by
          dsimp [π]; rw [diagScale_apply, gibbsKernel_apply, refPlan_apply]; field_simp
        dsimp only [u, v]
        rw [hdiv, Real.log_mul (mul_ne_zero (mul_ne_zero hm.ne' ha_pos)
            (mul_ne_zero hn.ne' hb_pos)) (Real.exp_pos _).ne',
          Real.log_mul (mul_ne_zero hm.ne' ha_pos) (mul_ne_zero hn.ne' hb_pos),
          Real.log_exp, ite_eq_right_iff.mpr fun h ↦ absurd h ha_pos,
          ite_eq_right_iff.mpr fun h ↦ absurd h hb_pos]; ring
      have hπ_term := congrArg (π i j * ·) hlog_ref
      rcases (hγ0 i j).eq_or_lt with hγ0_eq | hγ_pos
      · rw [← hγ0_eq]; simp only [mul_zero, zero_sub, zero_div, Real.log_zero]; linarith
      · have hlog_γ : Real.log (γ i j / refPlan m n i j) - Real.log (γ i j / π i j) =
            u i + v j - β * c i j := by
          rw [Real.log_div hγ_pos.ne' (refPlan_pos i j).ne', Real.log_div hγ_pos.ne' hπ_pos.ne',
            ← hlog_ref, Real.log_div hπ_pos.ne' (refPlan_pos i j).ne']; ring
        linarith [congrArg (γ i j * ·) hlog_γ]
  have hπm : Matrix.HasMarginals π (rowMarginals π) (colMarginals π) :=
    (Matrix.hasMarginals_def _ _ _).mpr ⟨fun i ↦ (rowMarginals_apply π i).symm,
      fun j ↦ (colMarginals_apply π j).symm⟩
  have hsum_uv : ∑ i, ∑ j, (γ i j - π i j) * (u i + v j) = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_comm _ (u _ + v _)]
    rw [← vecInner_add_eq_sum_sum_of_hasMarginals hγm,
      ← vecInner_add_eq_sum_sum_of_hasMarginals hπm, sub_self]
  have htot : β * (matInner c γ - matInner c π) +
      (klMat γ (refPlan m n) - klMat π (refPlan m n)) - klMat γ π = 0 := by
    rw [matInner_def, matInner_def, klMat_def, klMat_def, klMat_def]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hcell i j).trans hsum_uv
  have hmul := congrArg (β⁻¹ * ·) htot
  simp only [mul_sub, mul_add, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul, mul_zero] at hmul
  rw [eotObj_def c β π, eotObj_def c β γ]; linarith

/-- Altschuler-Weed-Rigollet suboptimality bound (`lem:altschuler`, `main.tex:308-314`). -/
theorem lem_altschuler {m n : ℕ} [NeZero m] [NeZero n] (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} (hp : InSimplex p) (hq : InSimplex q)
    {π : Matrix (Fin m) (Fin n) ℝ} (hπ : InMatSimplex π) {β : ℝ} (hβ : 0 < β)
    {a : Fin m → ℝ} {b : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hπ_eq : π = diagScale a (gibbsKernel β c) b) :
    matInner c (projectTransportPlan p q π) - otVal c p q ≤
      β⁻¹ * Real.log ((m : ℝ) * (n : ℝ)) +
        4 * (l1NormVec (fun i ↦ rowMarginals π i - p i) +
          l1NormVec (fun j ↦ colMarginals π j - q j)) * oscNorm c := by
  obtain ⟨hπ0, hπsum⟩ := (inMatSimplex_def π).mp hπ
  let p' := rowMarginals π; let q' := colMarginals π
  have hp' : InSimplex p' := (inSimplex_def p').mpr ⟨fun i ↦ by
    simp only [p', rowMarginals_apply]; exact Finset.sum_nonneg fun j _ ↦ hπ0 i j,
    by simpa [p', rowMarginals_apply] using hπsum⟩
  have hq' : InSimplex q' := (inSimplex_def q').mpr ⟨fun j ↦ by
    simp only [q', colMarginals_apply]; exact Finset.sum_nonneg fun i _ ↦ hπ0 i j,
    by simpa [q', colMarginals_apply] using Finset.sum_comm.trans hπsum⟩
  obtain ⟨π_opt, hπ_opt_in, hπ_opt_val, -⟩ := exists_isMinOn_otVal c hp hq
  obtain ⟨hπ_opt0, hπ_opt_m⟩ := (inTransportPolytope_def p q π_opt).mp hπ_opt_in
  obtain ⟨hopt_row, hopt_col⟩ := (Matrix.hasMarginals_def π_opt p q).mp hπ_opt_m
  let π' := projectTransportPlan p' q' π_opt
  have hπ'_in := projectTransportPlan_inTransportPolytope hp' hq' hπ_opt0
  have hπ'_simp := hπ'_in.inRowFreePolytope.inMatSimplex hq'
  have hbreg := hπ_eq ▸ eotObj_add_inv_mul_klMat_eq_of_diagScale_nonneg c hβ ha hb
    (by dsimp only [p', q'] at hπ'_in; rwa [← hπ_eq])
  have hmid : matInner c π - matInner c π' ≤ β⁻¹ * Real.log ((m : ℝ) * (n : ℝ)) := by
    have heot_le : eotObj c β π ≤ eotObj c β π' := by
      linarith [mul_nonneg (inv_pos.mpr hβ).le
        (klMat_nonneg_of_support ((inMatSimplex_def π').mp hπ'_simp).1 hπ0 hbreg.1), hbreg.2]
    rw [eotObj_def, eotObj_def] at heot_le
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub (klMat_refPlan_le_log hπ'_simp)
      (klMat_nonneg hπ0 refPlan_pos)) (inv_pos.mpr hβ).le]
  have hterm1 := (le_abs_self _).trans (matInner_projectTransportPlan_sub_le c hp hq hπ)
  have hterm2 := (le_abs_self _).trans (matInner_projectTransportPlan_sub_le c hp' hq'
    (hπ_opt_in.inRowFreePolytope.inMatSimplex hq))
  rw [show l1NormVec (fun i ↦ rowMarginals π_opt i - p' i) = l1NormVec (fun i ↦ p' i - p i) by
      simp only [l1NormVec_def, rowMarginals_apply, hopt_row, abs_sub_comm],
    show l1NormVec (fun j ↦ colMarginals π_opt j - q' j) = l1NormVec (fun j ↦ q' j - q j) by
      simp only [l1NormVec_def, colMarginals_apply, hopt_col, abs_sub_comm]] at hterm2
  have herr_nn : 0 ≤ (l1NormVec (fun i ↦ p' i - p i) + l1NormVec (fun j ↦ q' j - q j)) *
      oscNorm c := mul_nonneg (add_nonneg (l1NormVec_nonneg _) (l1NormVec_nonneg _))
    (oscNorm_nonneg c)
  rw [← hπ_opt_val]; linarith

/-! ### Entropic OT duality, Schrödinger system, uniqueness, and stability -/

private lemma vecInner_comm {d : ℕ} (u v : Fin d → ℝ) : vecInner u v = vecInner v u := by
  simp only [vecInner_def, mul_comm]

/-- Weak duality for entropic optimal transport: `eotDualObj c p' q' β u v ≤ eotObj c β π`. -/
theorem eotDualObj_le_eotObj {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p' : Fin m → ℝ} {q' : Fin n → ℝ} {β : ℝ} (hβ : 0 < β)
    {π : Matrix (Fin m) (Fin n) ℝ} (hπ : InTransportPolytope p' q' π)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : eotDualObj c p' q' β u v ≤ eotObj c β π := by
  obtain ⟨hπ0, hπm⟩ := (inTransportPolytope_def p' q' π).mp hπ
  have hfy : ∑ i, ∑ j, (π i j * (β * (u i + v j - c i j)) -
      refPlan m n i j * (Real.exp (β * (u i + v j - c i j)) - 1)) ≤ klMat π (refPlan m n) :=
    (klMat_def _ _).symm ▸ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      scalar_kl_fenchel_young (hπ0 i j) (refPlan_pos i j)
  have hlin : ∑ i, ∑ j, π i j * (β * (u i + v j - c i j)) =
      β * (vecInner p' u + vecInner q' v - matInner c π) := by
    rw [vecInner_comm p' u, vecInner_comm q' v, vecInner_add_eq_sum_sum_of_hasMarginals hπm,
      matInner_def, mul_sub, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hexp : ∑ i, ∑ j, refPlan m n i j * (Real.exp (β * (u i + v j - c i j)) - 1) =
      matInner (refPlan m n) (Matrix.of fun i j ↦ Real.exp (β * (u i + v j - c i j))) - 1 := by
    have href : ∑ i : Fin m, ∑ j : Fin n, refPlan m n i j = 1 :=
      ((inMatSimplex_def _).mp (refPlan_inMatSimplex m n)).2
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, href, matInner_def, Matrix.of_apply]
  simp_rw [Finset.sum_sub_distrib] at hfy; rw [hlin, hexp] at hfy
  have hmul := mul_le_mul_of_nonneg_left hfy (inv_pos.mpr hβ).le
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at hmul
  rw [eotDualObj_def, eotObj_def]; linarith

/-- Adding `(lam, -lam)` preserves `eotDualObj` when `∑ p' = ∑ q'`. -/
theorem eotDualObj_add_const_sub_const {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p' : Fin m → ℝ} {q' : Fin n → ℝ} (hsum : ∑ i, p' i = ∑ j, q' j)
    (β : ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) (lam : ℝ) :
    eotDualObj c p' q' β (fun i ↦ u i + lam) (fun j ↦ v j - lam) =
      eotDualObj c p' q' β u v := by
  rw [eotDualObj_def, eotDualObj_def]
  have hp : vecInner p' (fun i ↦ u i + lam) = vecInner p' u + lam * ∑ i, p' i := by
    simp only [vecInner_def, mul_add, Finset.sum_add_distrib, mul_comm _ lam, ← Finset.mul_sum]
  have hq : vecInner q' (fun j ↦ v j - lam) = vecInner q' v - lam * ∑ j, q' j := by
    simp only [vecInner_def, mul_sub, Finset.sum_sub_distrib, mul_comm _ lam, ← Finset.mul_sum]
  have hexp : (Matrix.of fun i j ↦ Real.exp (β * ((u i + lam) + (v j - lam) - c i j))) =
      Matrix.of fun i j ↦ Real.exp (β * (u i + v j - c i j)) := by
    ext i j; simp only [Matrix.of_apply]; ring_nf
  rw [hp, hq, hsum, hexp]; ring

/-- Three-point Bregman identity for a Gibbs-cone plan against any `γ ∈ Γ(π 1, πᵀ 1)`. -/
theorem eotObj_add_inv_mul_klMat_eq_of_diagScale_gibbs {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {β : ℝ} (hβ : 0 < β) {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {γ : Matrix (Fin m) (Fin n) ℝ}
    (hγ : InTransportPolytope (rowMarginals (diagScale a (gibbsKernel β c) b))
      (colMarginals (diagScale a (gibbsKernel β c) b)) γ) :
    eotObj c β (diagScale a (gibbsKernel β c) b) +
        β⁻¹ * klMat γ (diagScale a (gibbsKernel β c) b) = eotObj c β γ :=
  (eotObj_add_inv_mul_klMat_eq_of_diagScale_nonneg c hβ ha hb hγ).2

/-- A positive Gibbs-cone matrix `π = diag(a) exp(-β c) diag(b)` (`a > 0`, `b > 0`) is the
unique minimizer of `eotObj c β` over `Γ(π 1, πᵀ 1)`. -/
theorem diagScale_gibbs_isMinOn_eotObj {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {β : ℝ} (hβ : 0 < β)
    {a : Fin m → ℝ} {b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    InTransportPolytope (rowMarginals (diagScale a (gibbsKernel β c) b))
      (colMarginals (diagScale a (gibbsKernel β c) b)) (diagScale a (gibbsKernel β c) b) ∧
    (∀ γ, InTransportPolytope (rowMarginals (diagScale a (gibbsKernel β c) b))
      (colMarginals (diagScale a (gibbsKernel β c) b)) γ →
      eotObj c β (diagScale a (gibbsKernel β c) b) ≤ eotObj c β γ) ∧
    (∀ γ, InTransportPolytope (rowMarginals (diagScale a (gibbsKernel β c) b))
      (colMarginals (diagScale a (gibbsKernel β c) b)) γ →
      (eotObj c β γ = eotVal c (rowMarginals (diagScale a (gibbsKernel β c) b))
        (colMarginals (diagScale a (gibbsKernel β c) b)) β ↔
        γ = diagScale a (gibbsKernel β c) b)) ∧
    eotVal c (rowMarginals (diagScale a (gibbsKernel β c) b))
      (colMarginals (diagScale a (gibbsKernel β c) b)) β =
      eotObj c β (diagScale a (gibbsKernel β c) b) := by
  let π := diagScale a (gibbsKernel β c) b
  have hπ_pos : ∀ i j, 0 < π i j := fun i j ↦ by
    dsimp only [π]; rw [diagScale_apply, gibbsKernel_apply]
    exact mul_pos (mul_pos (ha i) (Real.exp_pos _)) (hb j)
  have hπ_in : InTransportPolytope (rowMarginals π) (colMarginals π) π :=
    (inTransportPolytope_def _ _ _).mpr ⟨fun i j ↦ (hπ_pos i j).le,
      (Matrix.hasMarginals_def _ _ _).mpr ⟨fun i ↦ (rowMarginals_apply π i).symm,
        fun j ↦ (colMarginals_apply π j).symm⟩⟩
  have hmin : ∀ γ, InTransportPolytope (rowMarginals π) (colMarginals π) γ →
      eotObj c β π ≤ eotObj c β γ := fun γ hγ ↦ by
    have hid := eotObj_add_inv_mul_klMat_eq_of_diagScale_gibbs c hβ
      (fun i ↦ (ha i).le) (fun j ↦ (hb j).le) hγ
    linarith [mul_nonneg (inv_pos.mpr hβ).le
      (klMat_nonneg ((inTransportPolytope_def _ _ _).mp hγ).1 hπ_pos)]
  have heot : eotVal c (rowMarginals π) (colMarginals π) β = eotObj c β π :=
    (eotVal_def _ _ _ _).symm ▸ le_antisymm
      (csInf_le ⟨eotObj c β π, fun _ ⟨γ, hγ, h⟩ ↦ h ▸ hmin γ hγ⟩ ⟨π, hπ_in, rfl⟩)
      (le_csInf ⟨eotObj c β π, π, hπ_in, rfl⟩ fun _ ⟨γ, hγ, h⟩ ↦ h ▸ hmin γ hγ)
  refine ⟨hπ_in, hmin, fun γ hγ ↦ ?_, heot⟩
  rw [heot]; refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hid := eotObj_add_inv_mul_klMat_eq_of_diagScale_gibbs c hβ
    (fun i ↦ (ha i).le) (fun j ↦ (hb j).le) hγ
  have hkl : klMat γ π = 0 :=
    (mul_eq_zero.mp (by linarith : β⁻¹ * klMat γ π = 0)).resolve_left (inv_pos.mpr hβ).ne'
  exact (klMat_eq_zero_iff ((inTransportPolytope_def _ _ _).mp hγ).1 hπ_pos).mp hkl

/-- Value of `eotVal` at the marginals of a positive Gibbs-cone matrix. -/
theorem eotVal_eq_of_diagScale_gibbs {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {β : ℝ} (hβ : 0 < β)
    {a : Fin m → ℝ} {b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    eotVal c (rowMarginals (diagScale a (gibbsKernel β c) b))
      (colMarginals (diagScale a (gibbsKernel β c) b)) β =
      eotObj c β (diagScale a (gibbsKernel β c) b) :=
  (diagScale_gibbs_isMinOn_eotObj c hβ ha hb).2.2.2

/-- Exact log-potential formula for a positive Gibbs plan `π = diag(a) exp(-β c) diag(b)`. -/
theorem diagScale_gibbs_eq_refPlan_mul_exp {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {β : ℝ} (hβ : 0 < β)
    {a : Fin m → ℝ} {b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (i : Fin m) (j : Fin n) :
    diagScale a (gibbsKernel β c) b i j =
      refPlan m n i j * Real.exp (β * (β⁻¹ * Real.log ((m : ℝ) * a i) +
        β⁻¹ * Real.log ((n : ℝ) * b j) - c i j)) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have harg : β * (β⁻¹ * Real.log ((m : ℝ) * a i) + β⁻¹ * Real.log ((n : ℝ) * b j) - c i j) =
      Real.log (((m : ℝ) * a i) * ((n : ℝ) * b j)) + (-β * c i j) := by
    rw [Real.log_mul (mul_pos hm (ha i)).ne' (mul_pos hn (hb j)).ne']; field_simp [hβ.ne']; ring
  rw [harg, Real.exp_add, Real.exp_log (mul_pos (mul_pos hm (ha i)) (mul_pos hn (hb j))),
    refPlan_apply, diagScale_apply, gibbsKernel_apply]; field_simp [hm.ne', hn.ne']

/-- Strong EOT duality and dual optimality of `(u_i, v_j) = (β⁻¹ log(m a_i), β⁻¹ log(n b_j))`
(repaired `lem:gibbs-plan-optimal`, part 1). -/
theorem eotDualObj_eq_of_diagScale_gibbs {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {β : ℝ} (hβ : 0 < β)
    {a : Fin m → ℝ} {b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    eotDualObj c (rowMarginals (diagScale a (gibbsKernel β c) b))
        (colMarginals (diagScale a (gibbsKernel β c) b)) β
        (fun i ↦ β⁻¹ * Real.log ((m : ℝ) * a i))
        (fun j ↦ β⁻¹ * Real.log ((n : ℝ) * b j)) =
      eotVal c (rowMarginals (diagScale a (gibbsKernel β c) b))
        (colMarginals (diagScale a (gibbsKernel β c) b)) β ∧
    ∀ u' v',
      eotDualObj c (rowMarginals (diagScale a (gibbsKernel β c) b))
          (colMarginals (diagScale a (gibbsKernel β c) b)) β u' v' ≤
        eotDualObj c (rowMarginals (diagScale a (gibbsKernel β c) b))
          (colMarginals (diagScale a (gibbsKernel β c) b)) β
          (fun i ↦ β⁻¹ * Real.log ((m : ℝ) * a i))
          (fun j ↦ β⁻¹ * Real.log ((n : ℝ) * b j)) := by
  let π := diagScale a (gibbsKernel β c) b
  let u : Fin m → ℝ := fun i ↦ β⁻¹ * Real.log ((m : ℝ) * a i)
  let v : Fin n → ℝ := fun j ↦ β⁻¹ * Real.log ((n : ℝ) * b j)
  have hm := diagScale_gibbs_isMinOn_eotObj c hβ ha hb
  have hexp_eq : ∀ i j, refPlan m n i j * Real.exp (β * (u i + v j - c i j)) = π i j :=
    fun i j ↦ (diagScale_gibbs_eq_refPlan_mul_exp c hβ ha hb i j).symm
  have hlog_eq : ∀ i j, Real.log (π i j / refPlan m n i j) = β * (u i + v j - c i j) := fun i j ↦
    by rw [show π i j / refPlan m n i j = Real.exp (β * (u i + v j - c i j)) from by
      rw [← hexp_eq i j, mul_div_cancel_left₀ _ (refPlan_pos i j).ne'], Real.log_exp]
  have hkl : klMat π (refPlan m n) =
      β * (vecInner (rowMarginals π) u + vecInner (colMarginals π) v - matInner c π) -
        ∑ i, ∑ j, π i j + 1 := by
    have href : ∑ i : Fin m, ∑ j : Fin n, refPlan m n i j = 1 :=
      ((inMatSimplex_def _).mp (refPlan_inMatSimplex m n)).2
    rw [klMat_def, Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ show
      π i j * Real.log (π i j / refPlan m n i j) - π i j + refPlan m n i j =
        β * ((u i + v j) * π i j - c i j * π i j) - π i j + refPlan m n i j from by
      rw [hlog_eq i j]; ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, href,
      ← matInner_def]
    rw [vecInner_comm (rowMarginals π) u, vecInner_comm (colMarginals π) v,
      vecInner_add_eq_sum_sum_of_hasMarginals ((inTransportPolytope_def _ _ _).mp hm.1).2]
  have heq : eotDualObj c (rowMarginals π) (colMarginals π) β u v =
      eotVal c (rowMarginals π) (colMarginals π) β := by
    rw [hm.2.2.2, eotDualObj_def, eotObj_def, hkl, show matInner (refPlan m n)
        (Matrix.of fun i j ↦ Real.exp (β * (u i + v j - c i j))) = ∑ i, ∑ j, π i j from
      (matInner_def _ _).trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        hexp_eq i j)]
    have hinv : β⁻¹ * (β * (vecInner (rowMarginals π) u + vecInner (colMarginals π) v -
        matInner c π)) = vecInner (rowMarginals π) u + vecInner (colMarginals π) v -
        matInner c π := by rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
    linarith [show β⁻¹ * (β * (vecInner (rowMarginals π) u + vecInner (colMarginals π) v -
        matInner c π) - ∑ i, ∑ j, π i j + 1) = β⁻¹ * (β * (vecInner (rowMarginals π) u +
        vecInner (colMarginals π) v - matInner c π)) + β⁻¹ * (1 - ∑ i, ∑ j, π i j) by ring]
  exact ⟨heq, fun u' v' ↦ (eotDualObj_le_eotObj c hβ hm.1 u' v').trans (hm.2.2.2 ▸ heq).ge⟩

private lemma vecInner_shift_eq_eotVal_of_diagScale_gibbs {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {β : ℝ} (hβ : 0 < β) {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hsimp : InMatSimplex (diagScale a (gibbsKernel β c) b)) (lam : ℝ) :
    let π := diagScale a (gibbsKernel β c) b
    vecInner (rowMarginals π) (fun i ↦ β⁻¹ * Real.log ((m : ℝ) * a i) - lam) +
        vecInner (colMarginals π) (fun j ↦ β⁻¹ * Real.log ((n : ℝ) * b j) + lam) =
      eotVal c (rowMarginals π) (colMarginals π) β := by
  intro π
  have hp_sum : ∑ i, rowMarginals π i = 1 := by
    simpa only [rowMarginals_apply] using ((inMatSimplex_def _).mp hsimp).2
  have hq_sum : ∑ j, colMarginals π j = 1 := by
    simpa only [colMarginals_apply] using Finset.sum_comm.trans ((inMatSimplex_def _).mp hsimp).2
  have hexp_sum : matInner (refPlan m n) (Matrix.of fun i j ↦ Real.exp (β *
      (β⁻¹ * Real.log ((m : ℝ) * a i) + β⁻¹ * Real.log ((n : ℝ) * b j) - c i j))) = 1 := by
    rw [matInner_def]; simpa only [Matrix.of_apply] using (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ (diagScale_gibbs_eq_refPlan_mul_exp c hβ ha hb i j).symm
      ).trans ((inMatSimplex_def _).mp hsimp).2
  have hshift : vecInner (rowMarginals π) (fun i ↦ β⁻¹ * Real.log ((m : ℝ) * a i) - lam) +
      vecInner (colMarginals π) (fun j ↦ β⁻¹ * Real.log ((n : ℝ) * b j) + lam) =
      vecInner (rowMarginals π) (fun i ↦ β⁻¹ * Real.log ((m : ℝ) * a i)) +
        vecInner (colMarginals π) (fun j ↦ β⁻¹ * Real.log ((n : ℝ) * b j)) := by
    simp only [vecInner_def, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, hq_sum]; ring
  rw [hshift, ← (eotDualObj_eq_of_diagScale_gibbs c hβ ha hb).1, eotDualObj_def, hexp_sum]; ring

/-- Schrödinger first-order optimality system (`eq:schrodinger-system`, `main.tex:703-711`). -/
theorem schrodinger_system_of_diagScale_gibbs {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {β : ℝ} (hβ : 0 < β)
    {a : Fin m → ℝ} {b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    let π := diagScale a (gibbsKernel β c) b
    let u : Fin m → ℝ := fun i ↦ β⁻¹ * Real.log ((m : ℝ) * a i)
    let v : Fin n → ℝ := fun j ↦ β⁻¹ * Real.log ((n : ℝ) * b j)
    (∀ i, u i = β⁻¹ * Real.log ((m : ℝ) * (n : ℝ) * rowMarginals π i) -
      β⁻¹ * Real.log (∑ j, Real.exp (β * (v j - c i j)))) ∧
    (∀ j, v j = β⁻¹ * Real.log ((m : ℝ) * (n : ℝ) * colMarginals π j) -
      β⁻¹ * Real.log (∑ i, Real.exp (β * (u i - c i j)))) := by
  intro π u v
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hfac : ∀ i j, (m : ℝ) * (n : ℝ) * π i j =
      Real.exp (β * u i) * Real.exp (β * (v j - c i j)) := fun i j ↦ by
    dsimp only [π, u, v]; rw [diagScale_apply, gibbsKernel_apply, ← Real.exp_add]
    have hbu : β * (β⁻¹ * Real.log ((m : ℝ) * a i)) = Real.log ((m : ℝ) * a i) := by
      rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
    have hbv : β * (β⁻¹ * Real.log ((n : ℝ) * b j) - c i j) =
        Real.log ((n : ℝ) * b j) + (-β * c i j) := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]; ring
    rw [hbu, hbv, Real.exp_add, Real.exp_add, Real.exp_log (mul_pos hm (ha i)),
      Real.exp_log (mul_pos hn (hb j))]; ring
  have hsolve : ∀ {X A Z : ℝ}, 0 < Z → X = Real.exp (β * A) * Z →
      A = β⁻¹ * Real.log X - β⁻¹ * Real.log Z := fun {X A Z} hZ hX ↦ by
    have hlog := congrArg (β⁻¹ * Real.log ·) hX
    rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hβ.ne', one_mul] at hlog; linarith
  refine ⟨fun i ↦ hsolve (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty) ?_,
    fun j ↦ hsolve (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty) ?_⟩
  · rw [rowMarginals_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hfac i j
  · rw [colMarginals_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hfac i j).trans (by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)

private lemma abs_sub_schrodinger_le {k : ℕ} [NeZero k] {β M p₁ p₂ R : ℝ}
    (hβ : 0 < β) (hM : 0 < M) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {V c₁ c₂ : Fin k → ℝ} (hc : ∀ l, |c₁ l - c₂ l| ≤ R) :
    |(β⁻¹ * Real.log (M * p₁) - β⁻¹ * Real.log (∑ l, Real.exp (β * (V l - c₁ l)))) -
      (β⁻¹ * Real.log (M * p₂) - β⁻¹ * Real.log (∑ l, Real.exp (β * (V l - c₂ l))))| ≤
      R + β⁻¹ * |Real.log (p₁ / p₂)| := by
  have h1 : ∀ {f' g' : Fin k → ℝ}, (∀ l, |f' l - g' l| ≤ R) →
      Real.log (∑ l, Real.exp (β * f' l)) - Real.log (∑ l, Real.exp (β * g' l)) ≤ β * R := by
    intro f' g' h
    have hs : ∀ f : Fin k → ℝ, 0 < ∑ l, Real.exp (β * f l) := fun _ ↦
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hsum : ∑ l, Real.exp (β * f' l) ≤ Real.exp (β * R) * ∑ l, Real.exp (β * g' l) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun l _ ↦ (Real.exp_add _ _).symm ▸
        Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (abs_le.mp (h l)).2 hβ.le])
    linarith [Real.log_le_log (hs f') hsum,
      Real.log_mul (Real.exp_pos (β * R)).ne' (hs g').ne', Real.log_exp (β * R)]
  have hc' : ∀ l, |(V l - c₁ l) - (V l - c₂ l)| ≤ R := fun l ↦ by
    rw [show (V l - c₁ l) - (V l - c₂ l) = c₂ l - c₁ l by ring, abs_sub_comm]; exact hc l
  have habs : |Real.log (∑ l, Real.exp (β * (V l - c₁ l))) -
      Real.log (∑ l, Real.exp (β * (V l - c₂ l)))| ≤ β * R :=
    abs_le.mpr ⟨by linarith [h1 fun l ↦ by rw [abs_sub_comm]; exact hc' l], h1 hc'⟩
  have hmul : β⁻¹ * |Real.log (∑ l, Real.exp (β * (V l - c₁ l))) -
      Real.log (∑ l, Real.exp (β * (V l - c₂ l)))| ≤ R := by
    have := mul_le_mul_of_nonneg_left habs (inv_pos.mpr hβ).le
    rwa [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at this
  have hlogp : Real.log (M * p₁) - Real.log (M * p₂) = Real.log (p₁ / p₂) := by
    rw [← Real.log_div (mul_pos hM hp₁).ne' (mul_pos hM hp₂).ne', mul_div_mul_left _ _ hM.ne']
  rw [show (β⁻¹ * Real.log (M * p₁) - β⁻¹ * Real.log (∑ l, Real.exp (β * (V l - c₁ l)))) -
      (β⁻¹ * Real.log (M * p₂) - β⁻¹ * Real.log (∑ l, Real.exp (β * (V l - c₂ l)))) =
      β⁻¹ * (Real.log (M * p₁) - Real.log (M * p₂)) -
        β⁻¹ * (Real.log (∑ l, Real.exp (β * (V l - c₁ l))) -
          Real.log (∑ l, Real.exp (β * (V l - c₂ l)))) by ring, hlogp]
  have htri := abs_sub (β⁻¹ * Real.log (p₁ / p₂)) (β⁻¹ * (Real.log (∑ l, Real.exp
    (β * (V l - c₁ l))) - Real.log (∑ l, Real.exp (β * (V l - c₂ l)))))
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hβ)] at htri; linarith

/-- Schrödinger oscillation bounds (`main.tex:712`). -/
theorem schrodinger_osc_bounds_of_diagScale_gibbs {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {β : ℝ} (hβ : 0 < β)
    {a : Fin m → ℝ} {b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    let π := diagScale a (gibbsKernel β c) b
    let u : Fin m → ℝ := fun i ↦ β⁻¹ * Real.log ((m : ℝ) * a i)
    let v : Fin n → ℝ := fun j ↦ β⁻¹ * Real.log ((n : ℝ) * b j)
    (∀ i i', |u i - u i'| ≤ oscNorm c + β⁻¹ * |Real.log (rowMarginals π i / rowMarginals π i')|) ∧
    (∀ j j', |v j - v j'| ≤ oscNorm c +
      β⁻¹ * |Real.log (colMarginals π j / colMarginals π j')|) := by
  intro π u v
  have hmn : (0 : ℝ) < (m : ℝ) * (n : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos m)) (Nat.cast_pos.mpr (NeZero.pos n))
  have hπ_pos : ∀ i j, 0 < π i j := fun i j ↦ by
    dsimp only [π]; rw [diagScale_apply, gibbsKernel_apply]
    exact mul_pos (mul_pos (ha i) (Real.exp_pos _)) (hb j)
  have hsys := schrodinger_system_of_diagScale_gibbs c hβ ha hb; dsimp only at hsys
  refine ⟨fun i i' ↦ ?_, fun j j' ↦ ?_⟩
  · have hp_pos : ∀ i₁, 0 < rowMarginals π i₁ := fun i₁ ↦
      (rowMarginals_apply π i₁).symm ▸ Finset.sum_pos (fun j _ ↦ hπ_pos i₁ j) Finset.univ_nonempty
    dsimp only [u, π]; rw [hsys.1 i, hsys.1 i']
    exact abs_sub_schrodinger_le hβ hmn (hp_pos i) (hp_pos i') fun j ↦
      abs_sub_le_oscNorm c i i' j j
  · have hq_pos : ∀ j₁, 0 < colMarginals π j₁ := fun j₁ ↦
      (colMarginals_apply π j₁).symm ▸ Finset.sum_pos (fun i _ ↦ hπ_pos i j₁) Finset.univ_nonempty
    dsimp only [v, π]; rw [hsys.2 j, hsys.2 j']
    exact abs_sub_schrodinger_le hβ hmn (hq_pos j) (hq_pos j') fun i ↦
      abs_sub_le_oscNorm c i i j j'

/-- Source note counterexample (`lem:gibbs-plan-optimal`, `main.tex:715, 724`): the literal
formula `(log(a / m), log(b / n))` fails to maximize `eotDualObj`. -/
theorem gibbs_dual_formula_counterexample :
    ∃ (c : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) (a b : Fin 2 → ℝ),
      0 < β ∧ (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧
      let π := diagScale a (gibbsKernel β c) b
      InMatSimplex π ∧ InOpenSimplex (rowMarginals π) ∧ InOpenSimplex (colMarginals π) ∧
      let u_lit : Fin 2 → ℝ := fun i ↦ Real.log (a i / 2)
      let v_lit : Fin 2 → ℝ := fun j ↦ Real.log (b j / 2)
      eotDualObj c (rowMarginals π) (colMarginals π) β u_lit v_lit <
        eotDualObj c (rowMarginals π) (colMarginals π) β 0 0 := by
  let a : Fin 2 → ℝ := fun _ ↦ 1 / 2
  refine ⟨0, 1, a, a, one_pos, fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_⟩
  have hπ : ∀ i j : Fin 2, diagScale a (gibbsKernel 1 0) a i j = 1 / 4 := fun _ _ ↦ by
    simp [a, diagScale_apply, gibbsKernel_apply]; norm_num
  have hrow : ∀ i : Fin 2, rowMarginals (diagScale a (gibbsKernel 1 0) a) i = 1 / 2 := fun i ↦ by
    rw [rowMarginals_apply, Fin.sum_univ_two, hπ, hπ]; norm_num
  have hcol : ∀ j : Fin 2, colMarginals (diagScale a (gibbsKernel 1 0) a) j = 1 / 2 := fun j ↦ by
    rw [colMarginals_apply, Fin.sum_univ_two, hπ, hπ]; norm_num
  refine ⟨(inMatSimplex_def _).mpr ⟨fun _ _ ↦ by rw [hπ]; norm_num,
      by simp only [Fin.sum_univ_two, hπ]; norm_num⟩,
    (inOpenSimplex_def _).mpr ⟨fun _ ↦ by rw [hrow]; norm_num,
      by simp only [Fin.sum_univ_two, hrow]; norm_num⟩,
    (inOpenSimplex_def _).mpr ⟨fun _ ↦ by rw [hcol]; norm_num,
      by simp only [Fin.sum_univ_two, hcol]; norm_num⟩, ?_⟩
  dsimp only
  have hlog4 : 1 < Real.log 4 :=
    (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)).mpr (by linarith [Real.exp_one_lt_d9])
  have hexp : Real.exp (-Real.log 4 + -Real.log 4) = 1 / 16 := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num
  rw [eotDualObj_def, eotDualObj_def]
  simp only [a, vecInner_def, matInner_def, refPlan_apply, Matrix.of_apply, Matrix.zero_apply,
    sub_zero, one_mul, mul_one, inv_one, hrow, hcol, show ((1 : ℝ) / 2) / 2 = 4⁻¹ by norm_num,
    Real.log_inv, Pi.zero_apply, mul_zero, Fin.sum_univ_two, add_zero, Real.exp_zero, hexp]
  linarith

private lemma scalarKL_midpoint_id {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 < r) :
    (1 / 2 : ℝ) * (x * Real.log (x / r) - x + r) +
      (1 / 2 : ℝ) * (y * Real.log (y / r) - y + r) -
      (((x + y) / 2) * Real.log (((x + y) / 2) / r) - (x + y) / 2 + r) =
      (1 / 2 : ℝ) * (x * Real.log (x / ((x + y) / 2)) - x + (x + y) / 2) +
      (1 / 2 : ℝ) * (y * Real.log (y / ((x + y) / 2)) - y + (x + y) / 2) := by
  let z := (x + y) / 2
  rcases (show 0 ≤ z by dsimp [z]; linarith).eq_or_lt with hz_eq | hz_pos
  · have hx0 : x = 0 := by dsimp [z] at hz_eq; linarith
    have hy0 : y = 0 := by dsimp [z] at hz_eq; linarith
    simp [hx0, hy0]; ring
  · have hstep : ∀ w : ℝ, 0 ≤ w →
        w * Real.log (w / r) - w * Real.log (w / z) = w * Real.log (z / r) := fun w hw ↦ by
      rcases hw.eq_or_lt with rfl | hw_pos; · simp
      · rw [Real.log_div hw_pos.ne' hr.ne', Real.log_div hw_pos.ne' hz_pos.ne',
          Real.log_div hz_pos.ne' hr.ne']; ring
    have hx_id := hstep x hx; have hy_id := hstep y hy
    have hz_def : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = z := by dsimp [z]; ring
    change (1 / 2 : ℝ) * (x * Real.log (x / r) - x + r) + (1 / 2 : ℝ) *
      (y * Real.log (y / r) - y + r) - (z * Real.log (z / r) - z + r) = (1 / 2 : ℝ) *
      (x * Real.log (x / z) - x + z) + (1 / 2 : ℝ) * (y * Real.log (y / z) - y + z)
    linarith [show (1 / 2 : ℝ) * (x * Real.log (z / r)) + (1 / 2 : ℝ) * (y * Real.log (z / r)) =
      z * Real.log (z / r) by rw [← mul_assoc, ← mul_assoc, ← add_mul, hz_def]]

/-- Existence and uniqueness of the minimizer of `eotObj c β` on `Γ(p', q')`. -/
theorem eotVal_exists_unique_min {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p' : Fin m → ℝ} {q' : Fin n → ℝ}
    (hp' : InSimplex p') (hq' : InSimplex q') {β : ℝ} (hβ : 0 < β) :
    ∃! π, InTransportPolytope p' q' π ∧ eotObj c β π = eotVal c p' q' β ∧
      ∀ γ, InTransportPolytope p' q' γ → eotObj c β π ≤ eotObj c β γ := by
  have hcont : Continuous fun π : Matrix (Fin m) (Fin n) ℝ ↦ eotObj c β π := by
    simp_rw [eotObj_def]
    exact (continuous_matInner c).add (continuous_const.mul (continuous_klMat_left refPlan_pos))
  obtain ⟨π, hπ_in, hπ_min⟩ := (isCompact_inTransportPolytope p' q').exists_isMinOn
    (inTransportPolytope_nonempty hp' hq') hcont.continuousOn
  have heot : eotObj c β π = eotVal c p' q' β := (eotVal_def _ _ _ _).symm ▸ le_antisymm
    (le_csInf ⟨eotObj c β π, π, hπ_in, rfl⟩ fun _ ⟨γ, hγ, h⟩ ↦ h ▸ hπ_min hγ)
    (csInf_le ⟨eotObj c β π, fun _ ⟨γ, hγ, h⟩ ↦ h ▸ hπ_min hγ⟩ ⟨π, hπ_in, rfl⟩)
  refine ⟨π, ⟨hπ_in, heot, fun γ hγ ↦ hπ_min hγ⟩, fun γ ⟨hγ_in, hγ_eq, _⟩ ↦ ?_⟩
  let mid : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ (γ i j + π i j) / 2
  obtain ⟨hγ0, hγm⟩ := (inTransportPolytope_def p' q' γ).mp hγ_in
  obtain ⟨hπ0, hπm⟩ := (inTransportPolytope_def p' q' π).mp hπ_in
  have hmid_in : InTransportPolytope p' q' mid := (inTransportPolytope_def p' q' mid).mpr
    ⟨fun i j ↦ by simp only [mid, Matrix.of_apply]; linarith [hγ0 i j, hπ0 i j],
     (Matrix.hasMarginals_def mid p' q').mpr
       ⟨fun i ↦ by simp only [mid, Matrix.of_apply, add_div, Finset.sum_add_distrib,
          ← Finset.sum_div, ((Matrix.hasMarginals_def _ _ _).mp hγm).1 i,
          ((Matrix.hasMarginals_def _ _ _).mp hπm).1 i]; ring,
        fun j ↦ by simp only [mid, Matrix.of_apply, add_div, Finset.sum_add_distrib,
          ← Finset.sum_div, ((Matrix.hasMarginals_def _ _ _).mp hγm).2 j,
          ((Matrix.hasMarginals_def _ _ _).mp hπm).2 j]; ring⟩⟩
  have hsupp_γ : ∀ i j, mid i j = 0 → γ i j = 0 := fun i j hm0 ↦ by
    simp only [mid, Matrix.of_apply] at hm0; linarith [hγ0 i j, hπ0 i j]
  have hsupp_π : ∀ i j, mid i j = 0 → π i j = 0 := fun i j hm0 ↦ by
    simp only [mid, Matrix.of_apply] at hm0; linarith [hγ0 i j, hπ0 i j]
  have hmid_kl : (1 / 2 : ℝ) * klMat γ (refPlan m n) + (1 / 2 : ℝ) * klMat π (refPlan m n) -
      klMat mid (refPlan m n) = (1 / 2 : ℝ) * klMat γ mid + (1 / 2 : ℝ) * klMat π mid := by
    simp only [klMat_def, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      scalarKL_midpoint_id (hγ0 i j) (hπ0 i j) (refPlan_pos i j)
  have hmid_lin : matInner c mid = (1 / 2 : ℝ) * matInner c γ + (1 / 2 : ℝ) * matInner c π := by
    simp only [matInner_def, mid, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hgap : (1 / 2 : ℝ) * eotObj c β γ + (1 / 2 : ℝ) * eotObj c β π - eotObj c β mid =
      (1 / 2 : ℝ) * β⁻¹ * klMat γ mid + (1 / 2 : ℝ) * β⁻¹ * klMat π mid := by
    rw [eotObj_def, eotObj_def, eotObj_def, hmid_lin]; linarith [congrArg (β⁻¹ * ·) hmid_kl]
  have hmin_mid : eotObj c β π ≤ eotObj c β mid := hπ_min hmid_in
  have hγπ : eotObj c β γ = eotObj c β π := hγ_eq.trans heot.symm
  have hmid0 := ((inTransportPolytope_def _ _ _).mp hmid_in).1
  have hk1 := klMat_nonneg_of_support hγ0 hmid0 hsupp_γ
  have hk2 := klMat_nonneg_of_support hπ0 hmid0 hsupp_π
  have hcoeff : 0 < (1 / 2 : ℝ) * β⁻¹ := mul_pos (by norm_num) (inv_pos.mpr hβ)
  exact ((klMat_eq_zero_iff_of_support hγ0 hmid0 hsupp_γ).mp (by nlinarith)).trans
    ((klMat_eq_zero_iff_of_support hπ0 hmid0 hsupp_π).mp (by nlinarith)).symm

private lemma tendsto_l1NormVec_sub_zero {d : ℕ} {f : ℕ → Fin d → ℝ} {g : Fin d → ℝ}
    (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun t ↦ l1NormVec (fun i ↦ f t i - g i)) atTop (𝓝 0) := by
  simp_rw [l1NormVec_def]; have h0 : ∑ _ : Fin d, (0 : ℝ) = 0 := Finset.sum_const_zero
  exact h0 ▸ tendsto_finsetSum Finset.univ fun i _ ↦ by
    simpa only [sub_self, abs_zero] using ((tendsto_pi_nhds.mp hf i).sub_const (g i)).abs

private lemma gibbs_stability_eotVal {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InSimplex p) (hq : InSimplex q) {β : ℕ → ℝ} (hβ : ∀ t, 0 < β t)
    (hβ_top : Tendsto β atTop atTop) {a : ℕ → Fin m → ℝ} {b : ℕ → Fin n → ℝ}
    (ha : ∀ t i, 0 < a t i) (hb : ∀ t j, 0 < b t j)
    (hπ_simp : ∀ t, InMatSimplex (diagScale (a t) (gibbsKernel (β t) c) (b t)))
    (hp_tend : Tendsto (fun t ↦ rowMarginals (diagScale (a t) (gibbsKernel (β t) c) (b t)))
      atTop (𝓝 p))
    (hq_tend : Tendsto (fun t ↦ colMarginals (diagScale (a t) (gibbsKernel (β t) c) (b t)))
      atTop (𝓝 q)) :
    Tendsto (fun t ↦ matInner c (diagScale (a t) (gibbsKernel (β t) c) (b t)))
      atTop (𝓝 (otVal c p q)) ∧
    Tendsto (fun t ↦ eotVal c (rowMarginals (diagScale (a t) (gibbsKernel (β t) c) (b t)))
      (colMarginals (diagScale (a t) (gibbsKernel (β t) c) (b t))) (β t))
      atTop (𝓝 (otVal c p q)) := by
  let π : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ diagScale (a t) (gibbsKernel (β t) c) (b t)
  let err : ℕ → ℝ := fun t ↦
    l1NormVec (fun i ↦ rowMarginals (π t) i - p i) +
      l1NormVec (fun j ↦ colMarginals (π t) j - q j)
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    simpa only [err, add_zero] using
      (tendsto_l1NormVec_sub_zero hp_tend).add (tendsto_l1NormVec_sub_zero hq_tend)
  have hinv_tend : Tendsto (fun t ↦ (β t)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hβ_top
  have hlo : ∀ t, otVal c p q - err t * oscNorm c ≤ matInner c (π t) := fun t ↦ by
    have hot := otVal_le_matInner c (projectTransportPlan_inTransportPolytope hp hq
      ((inMatSimplex_def (π t)).mp (hπ_simp t)).1)
    linarith [(abs_le.mp (matInner_projectTransportPlan_sub_le c hp hq (hπ_simp t))).2]
  have hhi : ∀ t, matInner c (π t) ≤ otVal c p q +
      (β t)⁻¹ * Real.log ((m : ℝ) * (n : ℝ)) + 5 * err t * oscNorm c := fun t ↦ by
    have halt := lem_altschuler c hp hq (hπ_simp t) (hβ t)
      (fun i ↦ (ha t i).le) (fun j ↦ (hb t j).le) rfl
    have herr := (abs_le.mp (matInner_projectTransportPlan_sub_le c hp hq (hπ_simp t))).1
    dsimp only [π, err] at halt herr ⊢; linarith
  have hlo_t : Tendsto (fun t ↦ otVal c p q - err t * oscNorm c) atTop (𝓝 (otVal c p q)) := by
    simpa only [zero_mul, sub_zero] using
      (tendsto_const_nhds (x := otVal c p q)).sub (herr_tend.mul_const (oscNorm c))
  have hhi_t : Tendsto (fun t ↦ otVal c p q + (β t)⁻¹ * Real.log ((m : ℝ) * (n : ℝ)) +
      5 * err t * oscNorm c) atTop (𝓝 (otVal c p q)) := by
    simpa only [zero_mul, mul_zero, add_zero] using ((tendsto_const_nhds (x := otVal c p q)).add
      (hinv_tend.mul_const (Real.log ((m : ℝ) * (n : ℝ))))).add
      ((herr_tend.const_mul (5 : ℝ)).mul_const (oscNorm c))
  have hmat := tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_t hhi_t hlo hhi
  have hkl_tend : Tendsto (fun t ↦ (β t)⁻¹ * klMat (π t) (refPlan m n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_mul] using hinv_tend.mul_const (Real.log ((m : ℝ) * (n : ℝ))))
      (fun t ↦ mul_nonneg (inv_pos.mpr (hβ t)).le
        (klMat_nonneg ((inMatSimplex_def (π t)).mp (hπ_simp t)).1 refPlan_pos))
      (fun t ↦ mul_le_mul_of_nonneg_left (klMat_refPlan_le_log (hπ_simp t))
        (inv_pos.mpr (hβ t)).le)
  refine ⟨hmat, ?_⟩
  have heq : (fun t ↦ eotVal c (rowMarginals (π t)) (colMarginals (π t)) (β t)) =
      fun t ↦ matInner c (π t) + (β t)⁻¹ * klMat (π t) (refPlan m n) := funext fun t ↦ by
    rw [eotVal_eq_of_diagScale_gibbs c (hβ t) (ha t) (hb t), eotObj_def]
  rw [heq]; simpa only [add_zero] using hmat.add hkl_tend

private lemma eventually_inv_mul_abs_log_div_le_one {k : ℕ}
    {r : ℕ → Fin k → ℝ} {p : Fin k → ℝ} (hp : ∀ i, 0 < p i)
    (hr : Tendsto r atTop (𝓝 p)) {β : ℕ → ℝ} (hinv : Tendsto (fun t ↦ (β t)⁻¹) atTop (𝓝 0))
    (i₀ : Fin k) :
    ∀ᶠ t in atTop, ∀ i, (β t)⁻¹ * |Real.log (r t i / r t i₀)| ≤ 1 := by
  refine eventually_all.mpr fun i ↦ ?_
  have hdiv : Tendsto (fun t ↦ r t i / r t i₀) atTop (𝓝 (p i / p i₀)) :=
    (tendsto_pi_nhds.mp hr i).div (tendsto_pi_nhds.mp hr i₀) (hp i₀).ne'
  have hlg : Tendsto (fun t ↦ |Real.log (r t i / r t i₀)|) atTop (𝓝 |Real.log (p i / p i₀)|) :=
    ((Real.continuousAt_log (div_pos (hp i) (hp i₀)).ne').tendsto.comp hdiv).abs
  exact (by simpa only [zero_mul] using hinv.mul hlg :
    Tendsto (fun t ↦ (β t)⁻¹ * |Real.log (r t i / r t i₀)|) atTop (𝓝 0)).eventually
    (Iic_mem_nhds zero_lt_one)

private lemma abs_vecInner_sub_const_le_sup {k : ℕ} {w z : Fin k → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {z₀ R : ℝ} (hz : ∀ i, |z i - z₀| ≤ R) :
    |vecInner w z - z₀| ≤ R := by
  have hdiff : vecInner w z - z₀ = ∑ i, w i * (z i - z₀) := by
    rw [vecInner_def]; calc (∑ i, w i * z i) - z₀
        = (∑ i, w i * z i) - (∑ i, w i) * z₀ := by rw [hw1, one_mul]
      _ = ∑ i, w i * (z i - z₀) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiff]
  calc |∑ i, w i * (z i - z₀)| ≤ ∑ i, |w i * (z i - z₀)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, w i * |z i - z₀| := Finset.sum_congr rfl fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (hw0 i)]
    _ ≤ ∑ i, w i * R := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hz i) (hw0 i)
    _ = R := by rw [← Finset.sum_mul, hw1, one_mul]

private lemma tendsto_supNormVec_zero {k : ℕ} [NeZero k] {f : ℕ → Fin k → ℝ} {g : Fin k → ℝ}
    (hf : ∀ i, Tendsto (fun s ↦ f s i) atTop (𝓝 (g i))) :
    Tendsto (fun s ↦ supNormVec (fun i ↦ f s i - g i)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_all.mpr fun i ↦
    eventually_atTop.mpr ((Metric.tendsto_atTop.mp (hf i)) ε hε))
  exact ⟨N, fun s hs ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (supNormVec_nonneg _), supNormVec_def]
    exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦
      Real.dist_eq (f s i) (g i) ▸ hN s hs i⟩

private lemma gibbs_stability_potential_box {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    {β : ℕ → ℝ} (hβ : ∀ t, 0 < β t) (hβ_top : Tendsto β atTop atTop)
    {a : ℕ → Fin m → ℝ} {b : ℕ → Fin n → ℝ} (ha : ∀ t i, 0 < a t i) (hb : ∀ t j, 0 < b t j)
    (hπ_simp : ∀ t, InMatSimplex (diagScale (a t) (gibbsKernel (β t) c) (b t)))
    (hp_tend : Tendsto (fun t ↦ rowMarginals (diagScale (a t) (gibbsKernel (β t) c) (b t)))
      atTop (𝓝 p))
    (hq_tend : Tendsto (fun t ↦ colMarginals (diagScale (a t) (gibbsKernel (β t) c) (b t)))
      atTop (𝓝 q))
    (heot_tend : Tendsto (fun t ↦ eotVal c
      (rowMarginals (diagScale (a t) (gibbsKernel (β t) c) (b t)))
      (colMarginals (diagScale (a t) (gibbsKernel (β t) c) (b t))) (β t))
      atTop (𝓝 (otVal c p q))) :
    let i₀ : Fin m := ⟨0, NeZero.pos m⟩
    let u' : ℕ → Fin m → ℝ := fun t i ↦
      (β t)⁻¹ * Real.log ((m : ℝ) * a t i) - (β t)⁻¹ * Real.log ((m : ℝ) * a t i₀)
    let v' : ℕ → Fin n → ℝ := fun t j ↦
      (β t)⁻¹ * Real.log ((n : ℝ) * b t j) + (β t)⁻¹ * Real.log ((m : ℝ) * a t i₀)
    (∀ t i j, u' t i + v' t j - c i j ≤ (β t)⁻¹ * Real.log ((m : ℝ) * (n : ℝ))) ∧
    ∃ R : ℝ, ∀ᶠ t in atTop,
      (∀ i, u' t i ∈ Set.Icc (-R) R) ∧ (∀ j, v' t j ∈ Set.Icc (-R) R) := by
  intro i₀ u' v'
  let π : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ diagScale (a t) (gibbsKernel (β t) c) (b t)
  have hpi_ub : ∀ t i j, u' t i + v' t j - c i j ≤ (β t)⁻¹ * Real.log ((m : ℝ) * (n : ℝ)) := by
    intro t i j; obtain ⟨h0, hs⟩ := (inMatSimplex_def (π t)).mp (hπ_simp t)
    have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have h1 : π t i j ≤ 1 := (Finset.single_le_sum (fun j' _ ↦ h0 i j')
      (Finset.mem_univ j)).trans ((Finset.single_le_sum (f := fun i' ↦ ∑ j', π t i' j')
      (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ h0 i' j') (Finset.mem_univ i)).trans hs.le)
    rw [show π t i j = diagScale (a t) (gibbsKernel (β t) c) (b t) i j from rfl,
      diagScale_gibbs_eq_refPlan_mul_exp c (hβ t) (ha t) (hb t) i j, refPlan_apply,
      inv_mul_le_iff₀ (mul_pos hm hn), mul_one] at h1
    have hlog := mul_le_mul_of_nonneg_left
      (by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1)
      (inv_pos.mpr (hβ t)).le
    rw [← mul_assoc, inv_mul_cancel₀ (hβ t).ne', one_mul] at hlog
    simpa only [u', v', sub_add_add_cancel] using hlog
  refine ⟨hpi_ub, ?_⟩
  let j₀ : Fin n := ⟨0, NeZero.pos n⟩
  let R : ℝ := |c i₀ j₀| + |otVal c p q| + 3 * oscNorm c + 5
  have hinv_tend : Tendsto (fun t ↦ (β t)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hβ_top
  have hev_u : ∀ᶠ t in atTop, ∀ i, |u' t i| ≤ oscNorm c + 1 := by
    filter_upwards [eventually_inv_mul_abs_log_div_le_one ((inOpenSimplex_def p).mp hp).1
      hp_tend hinv_tend i₀] with t ht i
    have hosc := (schrodinger_osc_bounds_of_diagScale_gibbs c (hβ t) (ha t) (hb t)).1 i i₀
    dsimp only [u', π] at hosc ht ⊢; linarith [ht i]
  have hev_vdiff : ∀ᶠ t in atTop, ∀ j, |v' t j - v' t j₀| ≤ oscNorm c + 1 := by
    filter_upwards [eventually_inv_mul_abs_log_div_le_one ((inOpenSimplex_def q).mp hq).1
      hq_tend hinv_tend j₀] with t ht j
    have hosc := (schrodinger_osc_bounds_of_diagScale_gibbs c (hβ t) (ha t) (hb t)).2 j j₀
    rw [show v' t j - v' t j₀ = (β t)⁻¹ * Real.log ((n : ℝ) * b t j) -
      (β t)⁻¹ * Real.log ((n : ℝ) * b t j₀) by dsimp [v']; ring]
    dsimp only [π] at hosc ht ⊢; linarith [ht j]
  have hev_mn : ∀ᶠ t in atTop, (β t)⁻¹ * Real.log ((m : ℝ) * (n : ℝ)) ≤ 1 :=
    (by simpa only [zero_mul] using hinv_tend.mul_const (Real.log ((m : ℝ) * (n : ℝ))) :
      Tendsto (fun t ↦ (β t)⁻¹ * Real.log ((m : ℝ) * (n : ℝ))) atTop (𝓝 0)).eventually
      (Iic_mem_nhds zero_lt_one)
  have hev_eot :=
    heot_tend.eventually (Ici_mem_nhds (by linarith : otVal c p q - 1 < otVal c p q))
  refine ⟨R, ?_⟩
  filter_upwards [hev_u, hev_vdiff, hev_mn, hev_eot] with t hu hv hmn heot
  have hv0_ub : v' t j₀ ≤ c i₀ j₀ + 1 := by
    have := hpi_ub t i₀ j₀; have hu0 : u' t i₀ = 0 := sub_self _; linarith
  have hdual := vecInner_shift_eq_eotVal_of_diagScale_gibbs c (hβ t) (ha t) (hb t)
    (hπ_simp t) ((β t)⁻¹ * Real.log ((m : ℝ) * a t i₀))
  have hp_sum : ∑ i, rowMarginals (π t) i = 1 := by
    simpa only [rowMarginals_apply] using ((inMatSimplex_def _).mp (hπ_simp t)).2
  have hq_sum : ∑ j, colMarginals (π t) j = 1 := by
    simpa only [colMarginals_apply] using
      Finset.sum_comm.trans ((inMatSimplex_def _).mp (hπ_simp t)).2
  have hu_bd := abs_vecInner_sub_const_le_sup (z₀ := 0) (fun i ↦ (rowMarginals_apply _ i).symm ▸
    Finset.sum_nonneg fun _ _ ↦ ((inMatSimplex_def _).mp (hπ_simp t)).1 i _) hp_sum
    (fun i ↦ by simpa only [sub_zero] using hu i)
  have hv_bd := abs_vecInner_sub_const_le_sup (z₀ := v' t j₀) (fun j ↦
    (colMarginals_apply _ j).symm ▸ Finset.sum_nonneg fun _ _ ↦
    ((inMatSimplex_def _).mp (hπ_simp t)).1 _ j) hq_sum hv
  dsimp only [u', v', π] at hu_bd hv_bd hdual ⊢
  have hv0_abs : |v' t j₀| ≤ |c i₀ j₀| + |otVal c p q| + 2 * oscNorm c + 3 := by
    rw [abs_le]; have ha1 := (abs_le.mp hu_bd).2; have ha2 := (abs_le.mp hv_bd).2
    constructor <;> linarith [neg_abs_le (c i₀ j₀), le_abs_self (c i₀ j₀),
      neg_abs_le (otVal c p q), le_abs_self (otVal c p q), oscNorm_nonneg c]
  exact ⟨fun i ↦ abs_le.mp ((hu i).trans (by
      linarith [abs_nonneg (c i₀ j₀), abs_nonneg (otVal c p q), oscNorm_nonneg c])),
    fun j ↦ abs_le.mp (by
      calc |v' t j| = |(v' t j - v' t j₀) + v' t j₀| := by ring_nf
        _ ≤ |v' t j - v' t j₀| + |v' t j₀| := abs_add_le _ _
        _ ≤ R := by linarith [hv j])⟩

/-- Convergence and stability for Gibbs sequences `π_t = diag(a_t) exp(-β_t c) diag(b_t)`
(`lem:gibbs-plan-optimal` part 2, `main.tex:716-735`). -/
theorem gibbs_stability {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    {β : ℕ → ℝ} (hβ : ∀ t, 0 < β t) (hβ_top : Tendsto β atTop atTop)
    {a : ℕ → Fin m → ℝ} {b : ℕ → Fin n → ℝ} (ha : ∀ t i, 0 < a t i) (hb : ∀ t j, 0 < b t j)
    (hπ_simp : ∀ t, InMatSimplex (diagScale (a t) (gibbsKernel (β t) c) (b t)))
    (hp_tend : Tendsto (fun t ↦ rowMarginals (diagScale (a t) (gibbsKernel (β t) c) (b t)))
      atTop (𝓝 p))
    (hq_tend : Tendsto (fun t ↦ colMarginals (diagScale (a t) (gibbsKernel (β t) c) (b t)))
      atTop (𝓝 q)) :
    let π := fun t ↦ diagScale (a t) (gibbsKernel (β t) c) (b t)
    let u : ℕ → Fin m → ℝ := fun t i ↦ (β t)⁻¹ * Real.log ((m : ℝ) * a t i)
    let v : ℕ → Fin n → ℝ := fun t j ↦ (β t)⁻¹ * Real.log ((n : ℝ) * b t j)
    Tendsto (fun t ↦ eotVal c (rowMarginals (π t)) (colMarginals (π t)) (β t))
      atTop (𝓝 (otVal c p q)) ∧
    (∃ (φ : ℕ → ℕ) (πInf : Matrix (Fin m) (Fin n) ℝ),
      StrictMono φ ∧ InTransportPolytope p q πInf ∧ matInner c πInf = otVal c p q ∧
      Tendsto (fun k ↦ π (φ k)) atTop (𝓝 πInf)) ∧
    (∀ (φ : ℕ → ℕ) (πInf : Matrix (Fin m) (Fin n) ℝ),
      Tendsto φ atTop atTop → Tendsto (fun k ↦ π (φ k)) atTop (𝓝 πInf) →
      InTransportPolytope p q πInf ∧ matInner c πInf = otVal c p q) ∧
    (∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ (χ : ℕ → ℕ) (uInf : Fin m → ℝ) (vInf : Fin n → ℝ),
        StrictMono χ ∧ IsKantorovichPotential c p q uInf vInf ∧
        Tendsto (fun k ↦ shiftOscSemiNorm (fun i ↦ u (ψ (χ k)) i - uInf i)
          (fun j ↦ v (ψ (χ k)) j - vInf j)) atTop (𝓝 0)) := by
  intro π u v
  obtain ⟨hmat, heot_tend⟩ :=
    gibbs_stability_eotVal c hp.inSimplex hq.inSimplex hβ hβ_top ha hb hπ_simp hp_tend hq_tend
  have hlim_ot : ∀ (φ : ℕ → ℕ) (πInf : Matrix (Fin m) (Fin n) ℝ),
      Tendsto φ atTop atTop → Tendsto (fun k ↦ π (φ k)) atTop (𝓝 πInf) →
      InTransportPolytope p q πInf ∧ matInner c πInf = otVal c p q := fun φ πInf hφ hlim ↦ by
    have h_ij : ∀ i j, Tendsto (fun k ↦ π (φ k) i j) atTop (𝓝 (πInf i j)) := fun i j ↦
      (continuous_id.matrix_elem i j).continuousAt.tendsto.comp hlim
    have hπ0 : ∀ i j, 0 ≤ πInf i j := fun i j ↦ ge_of_tendsto (h_ij i j)
      (Eventually.of_forall fun k ↦ ((inMatSimplex_def _).mp (hπ_simp (φ k))).1 i j)
    have hrow : ∀ i, ∑ j, πInf i j = p i := fun i ↦ tendsto_nhds_unique
      (tendsto_finsetSum Finset.univ fun j _ ↦ h_ij i j) (by
        dsimp only [π]; simpa only [Function.comp_def, rowMarginals_apply] using
          (tendsto_pi_nhds.mp hp_tend i).comp hφ)
    have hcol : ∀ j, ∑ i, πInf i j = q j := fun j ↦ tendsto_nhds_unique
      (tendsto_finsetSum Finset.univ fun i _ ↦ h_ij i j) (by
        dsimp only [π]; simpa only [Function.comp_def, colMarginals_apply] using
          (tendsto_pi_nhds.mp hq_tend j).comp hφ)
    exact ⟨(inTransportPolytope_def p q πInf).mpr ⟨hπ0, (Matrix.hasMarginals_def _ _ _).mpr
      ⟨hrow, hcol⟩⟩, tendsto_nhds_unique
      ((continuous_matInner c).continuousAt.tendsto.comp hlim) (hmat.comp hφ)⟩
  have : FirstCountableTopology (Matrix (Fin m) (Fin n) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin m → Fin n → ℝ))
  obtain ⟨πInf, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_inMatSimplex m n).tendsto_subseq fun t ↦ hπ_simp t
  have hacc := hlim_ot φ πInf hφ_mono.tendsto_atTop hφ_lim
  refine ⟨heot_tend, ⟨φ, πInf, hφ_mono, hacc.1, hacc.2, hφ_lim⟩, hlim_ot, fun ψ hψ ↦ ?_⟩
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  let u' : ℕ → Fin m → ℝ := fun t i ↦ u t i - u t i₀
  let v' : ℕ → Fin n → ℝ := fun t j ↦ v t j + u t i₀
  obtain ⟨hpi_ub, R, hev_box⟩ :=
    gibbs_stability_potential_box c hp hq hβ hβ_top ha hb hπ_simp hp_tend hq_tend heot_tend
  have hev_sub : ∀ᶠ k in atTop, (u' (ψ k), v' (ψ k)) ∈
      (Set.pi Set.univ fun _ ↦ Set.Icc (-R) R) ×ˢ
        (Set.pi Set.univ fun _ ↦ Set.Icc (-R) R) := by
    filter_upwards [hψ.tendsto_atTop.eventually hev_box] with k hk
    exact ⟨fun i _ ↦ hk.1 i, fun j _ ↦ hk.2 j⟩
  obtain ⟨⟨uInf, vInf⟩, -, χ, hχ_mono, hχ_lim⟩ :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).tendsto_subseq' hev_sub.frequently
  have hu_lim : ∀ i, Tendsto (fun k ↦ u' (ψ (χ k)) i) atTop (𝓝 (uInf i)) := fun i ↦
    (tendsto_pi_nhds.mp (continuous_fst.continuousAt.tendsto.comp hχ_lim)) i
  have hv_lim : ∀ j, Tendsto (fun k ↦ v' (ψ (χ k)) j) atTop (𝓝 (vInf j)) := fun j ↦
    (tendsto_pi_nhds.mp (continuous_snd.continuousAt.tendsto.comp hχ_lim)) j
  have hinv_tend : Tendsto (fun t ↦ (β t)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hβ_top
  have hfeas : ∀ i j, uInf i + vInf j ≤ c i j := fun i j ↦ by
    have h_rhs : Tendsto (fun k ↦ (β (ψ (χ k)))⁻¹ * Real.log ((m : ℝ) * (n : ℝ)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_mul] using
        (hinv_tend.comp (hψ.tendsto_atTop.comp hχ_mono.tendsto_atTop)).mul_const
          (Real.log ((m : ℝ) * (n : ℝ)))
    linarith [le_of_tendsto_of_tendsto' (((hu_lim i).add (hv_lim j)).sub_const (c i j)) h_rhs
      fun k ↦ hpi_ub (ψ (χ k)) i j]
  have hval_eq : vecInner uInf p + vecInner vInf q = otVal c p q := by
    have h_lhs : Tendsto (fun k ↦ vecInner (rowMarginals (π (ψ (χ k)))) (u' (ψ (χ k))) +
        vecInner (colMarginals (π (ψ (χ k)))) (v' (ψ (χ k)))) atTop
        (𝓝 (vecInner p uInf + vecInner q vInf)) := by
      simp_rw [vecInner_def]; dsimp only [π]
      exact (tendsto_finsetSum Finset.univ fun i _ ↦
        ((tendsto_pi_nhds.mp hp_tend i).comp (hψ.tendsto_atTop.comp hχ_mono.tendsto_atTop)).mul
          (hu_lim i)).add (tendsto_finsetSum Finset.univ fun j _ ↦
        ((tendsto_pi_nhds.mp hq_tend j).comp (hψ.tendsto_atTop.comp hχ_mono.tendsto_atTop)).mul
          (hv_lim j))
    have heq_seq : (fun k ↦ vecInner (rowMarginals (π (ψ (χ k)))) (u' (ψ (χ k))) +
        vecInner (colMarginals (π (ψ (χ k)))) (v' (ψ (χ k)))) =
        fun k ↦ eotVal c (rowMarginals (π (ψ (χ k)))) (colMarginals (π (ψ (χ k))))
          (β (ψ (χ k))) := funext fun k ↦ by
      dsimp only [u', v', u, v, π]
      exact vecInner_shift_eq_eotVal_of_diagScale_gibbs c (hβ (ψ (χ k))) (ha (ψ (χ k)))
        (hb (ψ (χ k))) (hπ_simp (ψ (χ k)))
        ((β (ψ (χ k)))⁻¹ * Real.log ((m : ℝ) * a (ψ (χ k)) i₀))
    have h_lhs' : Tendsto (fun k ↦ eotVal c (rowMarginals (π (ψ (χ k))))
        (colMarginals (π (ψ (χ k)))) (β (ψ (χ k)))) atTop
        (𝓝 (vecInner p uInf + vecInner q vInf)) := by simpa only [heq_seq] using h_lhs
    dsimp only [π] at h_lhs'
    have heq := tendsto_nhds_unique h_lhs'
      (heot_tend.comp (hψ.tendsto_atTop.comp hχ_mono.tendsto_atTop))
    rwa [vecInner_comm p uInf, vecInner_comm q vInf] at heq
  refine ⟨χ, uInf, vInf, hχ_mono, (isKantorovichPotential_def c p q uInf vInf).mpr
    ⟨hfeas, hval_eq⟩, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using
      (tendsto_supNormVec_zero hu_lim).add (tendsto_supNormVec_zero hv_lim))
    (fun k ↦ shiftOscSemiNorm_nonneg _ _) (fun k ↦ ?_)⟩
  simpa only [show (fun i ↦ (u (ψ (χ k)) i - uInf i) - u (ψ (χ k)) i₀) =
      fun i ↦ u' (ψ (χ k)) i - uInf i by ext i; dsimp [u']; ring,
    show (fun j ↦ (v (ψ (χ k)) j - vInf j) + u (ψ (χ k)) i₀) =
      fun j ↦ v' (ψ (χ k)) j - vInf j by ext j; dsimp [v']; ring]
    using shiftOscSemiNorm_le (fun i ↦ u (ψ (χ k)) i - uInf i)
      (fun j ↦ v (ψ (χ k)) j - vInf j) (u (ψ (χ k)) i₀)

/-- Full-sequence dual convergence when Kantorovich potentials are unique up to shifts. -/
theorem gibbs_stability_dual_unique {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    {uInf : Fin m → ℝ} {vInf : Fin n → ℝ}
    (huniq : HasUniqueKantorovichPotentials c p q uInf vInf)
    {β : ℕ → ℝ} (hβ : ∀ t, 0 < β t) (hβ_top : Tendsto β atTop atTop)
    {a : ℕ → Fin m → ℝ} {b : ℕ → Fin n → ℝ} (ha : ∀ t i, 0 < a t i) (hb : ∀ t j, 0 < b t j)
    (hπ_simp : ∀ t, InMatSimplex (diagScale (a t) (gibbsKernel (β t) c) (b t)))
    (hp_tend : Tendsto (fun t ↦ rowMarginals (diagScale (a t) (gibbsKernel (β t) c) (b t)))
      atTop (𝓝 p))
    (hq_tend : Tendsto (fun t ↦ colMarginals (diagScale (a t) (gibbsKernel (β t) c) (b t)))
      atTop (𝓝 q)) :
    let u : ℕ → Fin m → ℝ := fun t i ↦ (β t)⁻¹ * Real.log ((m : ℝ) * a t i)
    let v : ℕ → Fin n → ℝ := fun t j ↦ (β t)⁻¹ * Real.log ((n : ℝ) * b t j)
    Tendsto (fun t ↦ shiftOscSemiNorm (fun i ↦ u t i - uInf i) (fun j ↦ v t j - vInf j))
      atTop (𝓝 0) := by
  intro u v
  let f : ℕ → ℝ := fun t ↦ shiftOscSemiNorm (fun i ↦ u t i - uInf i) (fun j ↦ v t j - vInf j)
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot
  simp only [not_forall, not_exists, not_lt] at hnot
  obtain ⟨ε, hε, hstep⟩ := hnot
  have hstep' : ∀ N, ∃ t, N ≤ t ∧ ε ≤ f t := fun N ↦ by
    obtain ⟨t, ht, hdist⟩ := hstep N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (shiftOscSemiNorm_nonneg _ _)] at hdist
    exact ⟨t, ht, hdist⟩
  choose g hg_ge hg_val using hstep'
  let ψ : ℕ → ℕ := Nat.rec (g 0) fun _ prev ↦ g (prev + 1)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hg_ge (ψ k + 1))
  have hψ_ge : ∀ k, ε ≤ f (ψ k) := fun k ↦ by
    cases k with | zero => exact hg_val 0 | succ k => exact hg_val (ψ k + 1)
  obtain ⟨χ, u₁, v₁, _, hpot₁, hlim₁⟩ :=
    (gibbs_stability c hp hq hβ hβ_top ha hb hπ_simp hp_tend hq_tend).2.2.2 ψ hψ_mono
  obtain ⟨lam, hu₁, hv₁⟩ := ((hasUniqueKantorovichPotentials_def c p q uInf vInf).mp huniq).2
    u₁ v₁ hpot₁
  have heq : (fun k ↦ shiftOscSemiNorm (fun i ↦ u (ψ (χ k)) i - u₁ i)
      (fun j ↦ v (ψ (χ k)) j - v₁ j)) = fun k ↦ f (ψ (χ k)) := funext fun k ↦ by
    rw [show (fun i ↦ u (ψ (χ k)) i - u₁ i) = fun i ↦ (u (ψ (χ k)) i - uInf i) + (-lam) by
        ext i; rw [hu₁ i]; ring,
      show (fun j ↦ v (ψ (χ k)) j - v₁ j) = fun j ↦ (v (ψ (χ k)) j - vInf j) - (-lam) by
        ext j; rw [hv₁ j]; ring,
      shiftOscSemiNorm_add_const_sub_const]
  rw [heq] at hlim₁; linarith [ge_of_tendsto hlim₁ (Eventually.of_forall fun k ↦ hψ_ge (χ k))]

end Papers.arxiv_2408_11620
