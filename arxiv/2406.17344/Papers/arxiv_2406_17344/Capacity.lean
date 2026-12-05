module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Keller, Anna Muranova, "Recurrence
   and transience for non-Archimedean and directed graphs", arXiv:2406.17344,
   https://arxiv.org/abs/2406.17344, DOI: https://doi.org/10.1002/mana.70040. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
public import Papers.arxiv_2406_17344.DirichletProblem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Separation.Hausdorff

/-!
# Finite-Set Capacities, Effective Capacity, and Capacity Types over Ordered Fields

This module formalizes finite-subset capacities, effective capacities along exhaustions,
base-vertex invariance, and the capacity-type classification of weighted graphs over ordered fields:

1. **Finite-subset capacity `capFin`**:
   energy identity `cap_K(a) = Q(v)`, positivity on `Kset ≠ Set.univ`, normalized bound
   `cap_K(a) / b(a) ≤ 1`, inverse-Laplacian formula `b(a) / (Δ_K⁻¹ 1_a)(a)`, reciprocity
   `v^x(y) / cap_K(x) = v^y(x) / cap_K(y)`, and domain antitonicity `capFin_anti`.
2. **Effective capacity and base-vertex invariance**:
   `HasEffectiveCapacity`, `effectiveCap`, exhaustion-independence, unconditional null-capacity
   transfer and Cauchy transfer over arbitrary ordered fields, and base-vertex invariance of
   `HasEffectiveCapacity` over uniformly complete ordered fields.
3. **Capacity type classification**:
   `HasNullCapacity`, `HasPositiveCapacity`, `HasDivergentCapacity`, exhaustion-independence,
   quantifier equivalences (`∃ ↔ ∀`), and `capacity_trichotomy`.

## Main declarations

- `capFin`, `capFin_eq_energyForm`, `capFin_pos`, `capFin_div_vertexWeight_le_one`,
  `capFin_eq_vertexWeight_div_restrictLaplacianInv`, `dirichletSol_mul_capFin_comm`,
  `dirichletSol_div_capFin_comm`, `capFin_anti`, `energyForm_dirichletSol_sub`
- `HasEffectiveCapacity`, `effectiveCap`, `hasEffectiveCapacity_iff_of_isExhaustion`,
  `effectiveCap_eq_of_isExhaustion`, `hasEffectiveCapacity_and_eq_zero_of_eq_zero`,
  `isCauchy_capFin_of_hasEffectiveCapacity`, `hasEffectiveCapacity_of_hasEffectiveCapacity`
- `HasNullCapacity`, `HasPositiveCapacity`, `HasDivergentCapacity`, `hasNullCapacity_iff_forall`,
  `hasPositiveCapacity_iff_forall`, `hasDivergentCapacity_iff_forall`, `capacity_trichotomy`

## Source correspondence

- `main.tex` (`arXiv:2406.17344`, Section 2.1, lines 271–336):
  - `\label{def::capK}` (Definition 2.5) and line 282: `capFin`, `capFin_eq_energyForm`,
    `capFin_eq_vertexWeight_div_restrictLaplacianInv`.
  - `\label{lem::FiniteSolxy}` (Lemma 2.6): `dirichletSol_mul_capFin_comm`,
    `dirichletSol_div_capFin_comm`.
  - `\label{lem::monOfcap}` (Lemma 2.7): `capFin_anti`.
  - `\label{defRT}` (Definition 2.8): `HasEffectiveCapacity`, `effectiveCap`.
  - `\label{Thm::ind}` (Theorem 2.9): `hasEffectiveCapacity_and_eq_zero_of_eq_zero`,
    `isCauchy_capFin_of_hasEffectiveCapacity`, `hasEffectiveCapacity_of_hasEffectiveCapacity`.
  - `\label{Def::type}` (Definition 2.10): `HasNullCapacity`, `HasPositiveCapacity`,
    `HasDivergentCapacity`, `capacity_trichotomy`.

## Formalization Notes

- **Statement note on Theorem 2.9 Part 1 (`\label{Thm::ind}`, lines 319–321)**: Over an incomplete
  ordered field such as `ℚ`, `capFin b (Kseq n) 0` can converge in `OrderTopology ℚ` while
  `capFin b (Kseq n) 1` is Cauchy with irrational real limit and hence has no limit in `ℚ` (proved
  in `Papers/arxiv_2406_17344/RatCounterexample.lean`). Null-capacity invariance
  (`c(a) = 0 → c(x) = 0`) and the Cauchy property of `n ↦ capFin b (Kseq n) x` hold unconditionally
  over every ordered field, and `[UniformSpace K] [OrderTopology K] [IsUniformAddGroup K]
  [CompleteSpace K]` yields full base-vertex invariance of `HasEffectiveCapacity`.
-/

public section

namespace Papers.arxiv_2406_17344

/-! ### Finite-subset capacity, reciprocity, and monotonicity -/

section FiniteCapacity

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Finite-subset capacity `cap_K(a) = Δ v(a) * b(a)` where `v = dirichletSol b Kset a`. -/
noncomputable def capFin (b : V → V → K) (Kset : Set V) (a : V) : K :=
  graphLaplacian b (dirichletSol b Kset a) a * vertexWeight b a

theorem capFin_def (b : V → V → K) (Kset : Set V) (a : V) :
    capFin b Kset a = graphLaplacian b (dirichletSol b Kset a) a * vertexWeight b a := by rfl

/-- Energy formula `cap_K(a) = Q(dirichletSol b Kset a)`. -/
theorem capFin_eq_energyForm {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset) :
    capFin b Kset a = energyForm b (dirichletSol b Kset a) :=
  (energyForm_dirichletSol hb hlf hK hconn ha).symm

/-- Nonnegativity `0 ≤ cap_K(a)` of finite-subset capacity. -/
theorem capFin_nonneg {b : V → V → K} (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b)
    (Kset : Set V) (a : V) :
    0 ≤ capFin b Kset a := by
  classical
  by_cases h : Kset.Finite ∧ IsConnectedSubset b Kset ∧ a ∈ Kset
  · rw [capFin_eq_energyForm hb hlf h.1 h.2.1 h.2.2]; exact energyForm_nonneg hb _
  · have hv0 : dirichletSol b Kset a = 0 :=
      dirichletSol_eq_zero_of_not fun ⟨_, _, h1, h2, h3⟩ ↦ h ⟨h1, h2, h3⟩
    simp [capFin_def, hv0]

/-- Strict positivity `0 < cap_K(a)` on any proper finite connected subset `Kset ≠ Set.univ`. -/
theorem capFin_pos {b : V → V → K} (hg : IsOrderedFieldGraph b) {Kset : Set V}
    (hK : Kset.Finite) (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset)
    (hne : Kset ≠ Set.univ) :
    0 < capFin b Kset a := by
  obtain ⟨z, hzK⟩ : ∃ z, z ∉ Kset := Set.ne_univ_iff_exists_notMem Kset |>.mp hne
  have _ : Nontrivial V := ⟨⟨a, z, fun h ↦ hzK (h ▸ ha)⟩⟩
  exact mul_pos (dirichletSol_laplacian_pos hg hK hconn ha hne) (vertexWeight_pos hg a)

/-- Normalized capacity bound `cap_K(a) / b(a) ≤ 1`. -/
theorem capFin_div_vertexWeight_le_one {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (Kset : Set V) (a : V) :
    capFin b Kset a / vertexWeight b a ≤ 1 := by
  rcases eq_or_ne (vertexWeight b a) 0 with h0 | hne
  · simp [h0]
  · rw [capFin_def, mul_div_cancel_right₀ _ hne, graphLaplacian_eq_sub_transOp hb hlf _ hne]
    have htrans_nn : 0 ≤ transOp b (dirichletSol b Kset a) a := by
      rw [transOp_def]
      exact finsum_nonneg fun y ↦ mul_nonneg (dirichletSol_nonneg b Kset a y)
        (normWeight_nonneg hb a y)
    linarith [dirichletSol_le_one b Kset a a]

/-- Inverse-Laplacian capacity identity `cap_K(a) = b(a) / (Δ_K⁻¹ 1_a)(a)` for `Kset ≠ Set.univ`. -/
theorem capFin_eq_vertexWeight_div_restrictLaplacianInv {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset) (hne : Kset ≠ Set.univ) :
    capFin b Kset a =
      vertexWeight b a /
        (restrictLaplacianLinearEquiv hg hK hne).symm
          (by classical exact Pi.single ⟨a, ha⟩ 1) ⟨a, ha⟩ := by
  rw [← renormDirichletSol_eq_symm hg hK hconn ha hne, renormDirichletSol_def]
  change capFin b Kset a =
    vertexWeight b a / (dirichletSol b Kset a a / graphLaplacian b (dirichletSol b Kset a) a)
  rw [dirichletSol_self hg.isWeighted hg.isLocallyFinite hK hconn ha, capFin_def]
  have hpos := dirichletSol_laplacian_pos hg hK hconn ha hne
  field_simp [hpos.ne']

private lemma finsum_dirichletSol_laplacian {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {x y : V} (hx : x ∈ Kset) (hy : y ∈ Kset) :
    (∑ᶠ z, vertexWeight b z * dirichletSol b Kset x z *
        graphLaplacian b (dirichletSol b Kset y) z) =
      dirichletSol b Kset x y * capFin b Kset y := by
  classical
  have hvx := dirichletSol_isDirichletSolution hb hlf hK hconn hx
  have hvy := dirichletSol_isDirichletSolution hb hlf hK hconn hy
  have hsingle : ∀ z : V,
      vertexWeight b z * dirichletSol b Kset x z * graphLaplacian b (dirichletSol b Kset y) z =
        if z = y then dirichletSol b Kset x y * capFin b Kset y else 0 := fun z ↦ by
    rcases eq_or_ne z y with rfl | hne
    · simp only [↓reduceIte, capFin_def]; ring
    · by_cases hzK : z ∈ Kset
      · simp [hne, hvy.laplacian_eq_zero hzK hne]
      · simp [hne, hvx.apply_of_notMem hzK]
  simp_rw [hsingle, ← finsum_eq_if, finsum_cond_eq_left]

/-- Division-free reciprocity `v^x(y) * cap_K(y) = v^y(x) * cap_K(x)` for `x, y ∈ Kset`. -/
theorem dirichletSol_mul_capFin_comm {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {x y : V} (hx : x ∈ Kset) (hy : y ∈ Kset) :
    dirichletSol b Kset x y * capFin b Kset y = dirichletSol b Kset y x * capFin b Kset x := by
  have hvx := dirichletSol_isDirichletSolution hb hlf hK hconn hx
  have hvy := dirichletSol_isDirichletSolution hb hlf hK hconn hy
  calc dirichletSol b Kset x y * capFin b Kset y
      = ∑ᶠ z, vertexWeight b z * dirichletSol b Kset x z *
          graphLaplacian b (dirichletSol b Kset y) z :=
        (finsum_dirichletSol_laplacian hb hlf hK hconn hx hy).symm
    _ = ∑ᶠ z, vertexWeight b z * dirichletSol b Kset y z *
          graphLaplacian b (dirichletSol b Kset x) z :=
        finsum_vertexWeight_mul_graphLaplacian_comm hb hlf
          (hvy.hasFiniteSupport hK) (hvx.hasFiniteSupport hK)
    _ = dirichletSol b Kset y x * capFin b Kset x :=
        finsum_dirichletSol_laplacian hb hlf hK hconn hy hx

/-- Quotient reciprocity `v^x(y) / cap_K(x) = v^y(x) / cap_K(y)` for `x, y ∈ Kset`. -/
theorem dirichletSol_div_capFin_comm {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {x y : V} (hx : x ∈ Kset) (hy : y ∈ Kset) :
    dirichletSol b Kset x y / capFin b Kset x = dirichletSol b Kset y x / capFin b Kset y := by
  have hcomm := dirichletSol_mul_capFin_comm hb hlf hK hconn hx hy
  have hvy_pos := dirichletSol_pos hb hlf hK hconn hy hx
  have hvx_pos := dirichletSol_pos hb hlf hK hconn hx hy
  rcases eq_or_ne (capFin b Kset x) 0 with hcx0 | hcx
  · have hcy0 : capFin b Kset y = 0 := by
      rw [hcx0, mul_zero] at hcomm; exact (mul_eq_zero.mp hcomm).resolve_left hvx_pos.ne'
    simp [hcx0, hcy0]
  · have hcy : capFin b Kset y ≠ 0 := fun hcy0 ↦ by
      rw [hcy0, mul_zero] at hcomm; exact (mul_ne_zero hvy_pos.ne' hcx) hcomm.symm
    exact (div_eq_div_iff hcx hcy).mpr hcomm

/-- Antitonicity of finite-subset capacity: if `a ∈ Kset ⊆ Lset`, then `cap_L(a) ≤ cap_K(a)`. -/
theorem capFin_anti {b : V → V → K} (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b)
    {Kset Lset : Set V} {a : V} (ha : a ∈ Kset) (hKL : Kset ⊆ Lset) (hK : Kset.Finite)
    (hL : Lset.Finite) (hconnK : IsConnectedSubset b Kset) (hconnL : IsConnectedSubset b Lset) :
    capFin b Lset a ≤ capFin b Kset a := by
  have hvK := dirichletSol_isDirichletSolution hb hlf hK hconnK ha
  rw [capFin_eq_energyForm hb hlf hL hconnL (hKL ha), capFin_eq_energyForm hb hlf hK hconnK ha]
  exact energyForm_dirichletSol_le hb hlf hL hconnL (hKL ha) (hvK.hasFiniteSupport hK)
    hvK.apply_self fun z hzL ↦ hvK.apply_of_notMem fun hzK ↦ hzL (hKL hzK)

/-- Exact energy of difference `Q(v_L^a - v_K^a) = cap_K(a) - cap_L(a)` for `a ∈ Kset ⊆ Lset`. -/
theorem energyForm_dirichletSol_sub {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset Lset : Set V} {a : V} (ha : a ∈ Kset)
    (hKL : Kset ⊆ Lset) (hK : Kset.Finite) (hL : Lset.Finite)
    (hconnK : IsConnectedSubset b Kset) (hconnL : IsConnectedSubset b Lset) :
    energyForm b (dirichletSol b Lset a - dirichletSol b Kset a) =
      capFin b Kset a - capFin b Lset a := by
  have hvK := dirichletSol_isDirichletSolution hb hlf hK hconnK ha
  have hpyth := energyForm_eq_add_sub_dirichletSol hb hlf hL hconnL (hKL ha)
    (hvK.hasFiniteSupport hK) hvK.apply_self
    (fun z hzL ↦ hvK.apply_of_notMem fun hzK ↦ hzL (hKL hzK))
  have hsymm : energyForm b (dirichletSol b Lset a - dirichletSol b Kset a) =
      energyForm b (dirichletSol b Kset a - dirichletSol b Lset a) := by
    have heq : dirichletSol b Lset a - dirichletSol b Kset a =
        (-1 : K) • (dirichletSol b Kset a - dirichletSol b Lset a) := by ext z; simp
    rw [heq, energyForm_smul]; ring
  rw [← hsymm, ← capFin_eq_energyForm hb hlf hK hconnK ha,
    ← capFin_eq_energyForm hb hlf hL hconnL (hKL ha)] at hpyth
  linarith

private lemma dirichletSol_le_inv_mul {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) {a x : V} {n₀ m : ℕ}
    (ha0 : a ∈ Kseq n₀) (hx0 : x ∈ Kseq n₀) (hm : n₀ ≤ m) (z : V) :
    dirichletSol b (Kseq m) x z ≤
      (dirichletSol b (Kseq n₀) a x)⁻¹ * dirichletSol b (Kseq m) a z := by
  have hv0_pos := dirichletSol_pos hg.isWeighted hg.isLocallyFinite (hEx.finite n₀)
    (hEx.isConnectedSubset n₀) ha0 hx0
  let C₀ : K := (dirichletSol b (Kseq n₀) a x)⁻¹
  have hC₀_pos : 0 < C₀ := inv_pos.mpr hv0_pos
  have ham : a ∈ Kseq m := hEx.monotone hm ha0
  have hxm : x ∈ Kseq m := hEx.monotone hm hx0
  have hvmx := dirichletSol_isDirichletSolution hg.isWeighted hg.isLocallyFinite
    (hEx.finite m) (hEx.isConnectedSubset m) hxm
  have hvma := dirichletSol_isDirichletSolution hg.isWeighted hg.isLocallyFinite
    (hEx.finite m) (hEx.isConnectedSubset m) ham
  have hlap_a_nn : 0 ≤ graphLaplacian b (dirichletSol b (Kseq m) a) a := by
    by_cases huniv : Kseq m = Set.univ
    · have h1 : IsDirichletSolution b (Kseq m) a (fun _ ↦ 1) :=
        isDirichletSolution_iff.mpr
          ⟨fun _ _ _ ↦ graphLaplacian_const b 1 _, rfl,
            fun w hw ↦ False.elim (hw (huniv ▸ trivial))⟩
      rw [← eq_dirichletSol_of_isDirichletSolution hg.isWeighted hg.isLocallyFinite
        (hEx.finite m) (hEx.isConnectedSubset m) ham h1, graphLaplacian_const]
    · exact (dirichletSol_laplacian_pos hg (hEx.finite m) (hEx.isConnectedSubset m) ham huniv).le
  have hnn := nonneg_of_laplacian_nonneg_punctured hg.isWeighted hg.isLocallyFinite
    (hEx.finite m) (hEx.isConnectedSubset m) hxm
    (u := C₀ • dirichletSol b (Kseq m) a - dirichletSol b (Kseq m) x)
    (fun w hw hwx ↦ by
      rw [graphLaplacian_sub hg.isWeighted hg.isLocallyFinite, graphLaplacian_smul,
        hvmx.laplacian_eq_zero hw hwx, sub_zero]
      rcases eq_or_ne w a with rfl | hwa
      · exact mul_nonneg hC₀_pos.le hlap_a_nn
      · simp [hvma.laplacian_eq_zero hw hwa])
    (by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvmx.apply_self]
      have hmono := dirichletSol_mono hg.isWeighted hg.isLocallyFinite
        (hEx.finite n₀) (hEx.finite m) (hEx.isConnectedSubset n₀)
        (hEx.isConnectedSubset m) ha0 (hEx.monotone hm) x
      have hmul := mul_le_mul_of_nonneg_left hmono hC₀_pos.le
      dsimp [C₀] at hmul; rw [inv_mul_cancel₀ hv0_pos.ne'] at hmul; linarith)
    (fun w hw ↦ by simp [hvma.apply_of_notMem hw, hvmx.apply_of_notMem hw]) z
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hnn; linarith

private lemma inv_one_sub_sq_bounds {δ : K} (h0 : 0 ≤ δ) (h2 : δ ≤ 2⁻¹) :
    ((1 - δ)⁻¹) ^ 2 ≤ 4 ∧ ((1 - δ)⁻¹) ^ 2 ≤ 1 + 6 * δ := by
  have hpos : 0 < 1 - δ := by linarith
  have hinv_le : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith
  refine ⟨(pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) (by linarith : (1 - δ)⁻¹ ≤ 2) 2).trans_eq
      (by norm_num), ?_⟩
  calc ((1 - δ)⁻¹) ^ 2 ≤ (1 + 2 * δ) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hinv_le 2
    _ = 1 + 4 * δ + 4 * δ ^ 2 := by ring
    _ ≤ 1 + 6 * δ := by nlinarith

end FiniteCapacity

/-! ### Effective capacity, exhaustion-independence, and base-vertex invariance -/

section EffectiveCapacityDefs

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]

/-- Effective capacity exists at `a` along `Kseq` if `n ↦ capFin b (Kseq n) a` converges in the
topology of `K`. -/
def HasEffectiveCapacity (b : V → V → K) (Kseq : ℕ → Set V) (a : V) : Prop :=
  ∃ c : K, Filter.Tendsto (fun n ↦ capFin b (Kseq n) a) Filter.atTop (nhds c)

theorem hasEffectiveCapacity_def (b : V → V → K) (Kseq : ℕ → Set V) (a : V) :
    HasEffectiveCapacity b Kseq a =
      ∃ c : K, Filter.Tendsto (fun n ↦ capFin b (Kseq n) a) Filter.atTop (nhds c) := by rfl

theorem hasEffectiveCapacity_iff {b : V → V → K} {Kseq : ℕ → Set V} {a : V} :
    HasEffectiveCapacity b Kseq a ↔
      ∃ c : K, Filter.Tendsto (fun n ↦ capFin b (Kseq n) a) Filter.atTop (nhds c) := .rfl

/-- The effective capacity `c(a) = lim_{n → ∞} cap_{K_n}(a)`. -/
noncomputable def effectiveCap (b : V → V → K) (Kseq : ℕ → Set V) (a : V) : K :=
  Filter.limUnder Filter.atTop (fun n ↦ capFin b (Kseq n) a)

theorem effectiveCap_def (b : V → V → K) (Kseq : ℕ → Set V) (a : V) :
    effectiveCap b Kseq a = Filter.limUnder Filter.atTop (fun n ↦ capFin b (Kseq n) a) := by rfl

/-- When `HasEffectiveCapacity b Kseq a` holds, `capFin b (Kseq n) a → effectiveCap b Kseq a`. -/
theorem tendsto_capFin_effectiveCap {b : V → V → K} {Kseq : ℕ → Set V} {a : V}
    (h : HasEffectiveCapacity b Kseq a) :
    Filter.Tendsto (fun n ↦ capFin b (Kseq n) a) Filter.atTop (nhds (effectiveCap b Kseq a)) :=
  tendsto_nhds_limUnder h

end EffectiveCapacityDefs

section EffectiveCapacityOrder

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K]

/-- Uniqueness of the limit value `effectiveCap b Kseq a = c`. -/
theorem effectiveCap_eq_of_tendsto {b : V → V → K} {Kseq : ℕ → Set V} {a : V} {c : K}
    (hc : Filter.Tendsto (fun n ↦ capFin b (Kseq n) a) Filter.atTop (nhds c)) :
    effectiveCap b Kseq a = c :=
  hc.limUnder_eq

/-- Nonnegativity `0 ≤ effectiveCap b Kseq a` when `HasEffectiveCapacity b Kseq a` holds. -/
theorem effectiveCap_nonneg {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kseq : ℕ → Set V} {a : V}
    (h : HasEffectiveCapacity b Kseq a) :
    0 ≤ effectiveCap b Kseq a :=
  ge_of_tendsto' (tendsto_capFin_effectiveCap h) fun n ↦ capFin_nonneg hb hlf (Kseq n) a

/-- Along an exhaustion, `effectiveCap b Kseq a ≤ capFin b (Kseq n) a` whenever `a ∈ Kseq n`. -/
theorem effectiveCap_le_capFin {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) {a : V}
    (h : HasEffectiveCapacity b Kseq a) {n : ℕ} (ha : a ∈ Kseq n) :
    effectiveCap b Kseq a ≤ capFin b (Kseq n) a := by
  refine le_of_tendsto (tendsto_capFin_effectiveCap h)
    (Filter.eventually_atTop.mpr ⟨n, fun m hnm ↦ ?_⟩)
  exact capFin_anti hb hlf ha (hEx.monotone hnm) (hEx.finite n) (hEx.finite m)
    (hEx.isConnectedSubset n) (hEx.isConnectedSubset m)

private lemma tendsto_capFin_of_exhaustion_transfer {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kseq₁ Kseq₂ : ℕ → Set V}
    (hEx₁ : IsExhaustion b Kseq₁) (hEx₂ : IsExhaustion b Kseq₂) {a : V} {c : K}
    (hc : Filter.Tendsto (fun n ↦ capFin b (Kseq₁ n) a) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun m ↦ capFin b (Kseq₂ m) a) Filter.atTop (nhds c) := by
  obtain ⟨n₀, han₀⟩ := hEx₁.exists_mem a
  obtain ⟨m₀, ham₀⟩ := hEx₂.exists_mem a
  have hle_c : ∀ n ≥ n₀, c ≤ capFin b (Kseq₁ n) a := fun n hn ↦ by
    rw [← effectiveCap_eq_of_tendsto hc]
    exact effectiveCap_le_capFin hb hlf hEx₁ ⟨c, hc⟩ (hEx₁.monotone hn han₀)
  rw [tendsto_order] at hc ⊢
  refine ⟨fun l hl ↦ Filter.eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩, fun u hu ↦ ?_⟩
  · obtain ⟨N, hsub⟩ := hEx₁.exists_subset (hEx₂.finite m)
    let N' := max n₀ N
    have hsub' : Kseq₂ m ⊆ Kseq₁ N' := hsub.trans (hEx₁.monotone (le_max_right n₀ N))
    have hanti := capFin_anti hb hlf (hEx₂.monotone hm ham₀) hsub' (hEx₂.finite m)
      (hEx₁.finite N') (hEx₂.isConnectedSubset m) (hEx₁.isConnectedSubset N')
    exact hl.trans_le ((hle_c N' (le_max_left n₀ N)).trans hanti)
  · obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hc.2 u hu)
    let n := max n₀ N₁
    obtain ⟨M, hsub⟩ := hEx₂.exists_subset (hEx₁.finite n)
    refine Filter.eventually_atTop.mpr ⟨max m₀ M, fun m hm ↦ ?_⟩
    have hsub' : Kseq₁ n ⊆ Kseq₂ m :=
      hsub.trans (hEx₂.monotone ((le_max_right m₀ M).trans hm))
    have hanti := capFin_anti hb hlf (hEx₁.monotone (le_max_left n₀ N₁) han₀) hsub'
      (hEx₁.finite n) (hEx₂.finite m) (hEx₁.isConnectedSubset n) (hEx₂.isConnectedSubset m)
    exact hanti.trans_lt (hN₁ n (le_max_right n₀ N₁))

/-- Exhaustion-independence of `HasEffectiveCapacity`. -/
theorem hasEffectiveCapacity_iff_of_isExhaustion {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kseq₁ Kseq₂ : ℕ → Set V}
    (hEx₁ : IsExhaustion b Kseq₁) (hEx₂ : IsExhaustion b Kseq₂) (a : V) :
    HasEffectiveCapacity b Kseq₁ a ↔ HasEffectiveCapacity b Kseq₂ a :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c, tendsto_capFin_of_exhaustion_transfer hb hlf hEx₁ hEx₂ hc⟩,
   fun ⟨c, hc⟩ ↦ ⟨c, tendsto_capFin_of_exhaustion_transfer hb hlf hEx₂ hEx₁ hc⟩⟩

/-- Exhaustion-independence of `effectiveCap` when `HasEffectiveCapacity` holds. -/
theorem effectiveCap_eq_of_isExhaustion {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kseq₁ Kseq₂ : ℕ → Set V}
    (hEx₁ : IsExhaustion b Kseq₁) (hEx₂ : IsExhaustion b Kseq₂) {a : V}
    (h : HasEffectiveCapacity b Kseq₁ a) :
    effectiveCap b Kseq₁ a = effectiveCap b Kseq₂ a :=
  (effectiveCap_eq_of_tendsto (tendsto_capFin_of_exhaustion_transfer hb hlf hEx₁ hEx₂
    (tendsto_capFin_effectiveCap h))).symm

/-- Null-capacity invariance (unconditional over every ordered field): if
`effectiveCap b Kseq a = 0` for some `a : V`, then `HasEffectiveCapacity b Kseq x` and
`effectiveCap b Kseq x = 0` for all `x : V`. -/
theorem hasEffectiveCapacity_and_eq_zero_of_eq_zero {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) {a : V}
    (hCap : HasEffectiveCapacity b Kseq a) (hZero : effectiveCap b Kseq a = 0) (x : V) :
    HasEffectiveCapacity b Kseq x ∧ effectiveCap b Kseq x = 0 := by
  have htend0 : Filter.Tendsto (fun n ↦ capFin b (Kseq n) a) Filter.atTop (nhds 0) :=
    hZero ▸ tendsto_capFin_effectiveCap hCap
  obtain ⟨R, hR_nn, hR⟩ := exists_path_resistance_bound hg a x
  obtain ⟨n_a, hna⟩ := hEx.exists_mem a
  obtain ⟨n_x, hnx⟩ := hEx.exists_mem x
  let n₀ := max n_a n_x
  have hR1_pos : 0 < R + 1 := by linarith
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp htend0).2 (4 * (R + 1))⁻¹ (inv_pos.mpr (by positivity)))
  have hle2 : ∀ n ≥ max n₀ N₁, capFin b (Kseq n) x ≤ 2 * capFin b (Kseq n) a := fun n hn ↦ by
    have hn0 : n₀ ≤ n := (le_max_left n₀ N₁).trans hn
    have haK : a ∈ Kseq n := hEx.monotone ((le_max_left n_a n_x).trans hn0) hna
    have hxK : x ∈ Kseq n := hEx.monotone ((le_max_right n_a n_x).trans hn0) hnx
    let va := dirichletSol b (Kseq n) a
    have hva : IsDirichletSolution b (Kseq n) a va :=
      dirichletSol_isDirichletSolution hg.isWeighted hg.isLocallyFinite
        (hEx.finite n) (hEx.isConnectedSubset n) haK
    have hsq : (1 - va x) ^ 2 < (2⁻¹ : K) ^ 2 := by
      have hbound := hR va (hva.hasFiniteSupport (hEx.finite n))
      have hQva : energyForm b va = capFin b (Kseq n) a :=
        (capFin_eq_energyForm hg.isWeighted hg.isLocallyFinite
          (hEx.finite n) (hEx.isConnectedSubset n) haK).symm
      rw [hva.apply_self, hQva] at hbound
      have hcap_lt := hN₁ n ((le_max_right n₀ N₁).trans hn)
      have hcap_nn := capFin_nonneg hg.isWeighted hg.isLocallyFinite (Kseq n) a
      have hmul : (R + 1) * capFin b (Kseq n) a < 4⁻¹ := by
        have hm := mul_lt_mul_of_pos_left hcap_lt hR1_pos
        field_simp [hR1_pos.ne'] at hm ⊢; linarith
      calc (1 - va x) ^ 2 ≤ R * capFin b (Kseq n) a := hbound
        _ ≤ (R + 1) * capFin b (Kseq n) a := by nlinarith
        _ < 4⁻¹ := hmul
        _ = (2⁻¹ : K) ^ 2 := by norm_num
    have h1sub_lt : 1 - va x < 2⁻¹ := by
      by_contra hge; push Not at hge
      exact hsq.not_ge (pow_le_pow_left₀ (by positivity) hge 2)
    have hrec := dirichletSol_mul_capFin_comm hg.isWeighted hg.isLocallyFinite
      (hEx.finite n) (hEx.isConnectedSubset n) haK hxK
    have hvx_le : dirichletSol b (Kseq n) x a * capFin b (Kseq n) a ≤ capFin b (Kseq n) a :=
      mul_le_of_le_one_left (capFin_nonneg hg.isWeighted hg.isLocallyFinite (Kseq n) a)
        (dirichletSol_le_one b (Kseq n) x a)
    have hhalf_le : (2⁻¹ : K) * capFin b (Kseq n) x ≤ capFin b (Kseq n) a :=
      (mul_le_mul_of_nonneg_right (by linarith : (2⁻¹ : K) ≤ va x)
        (capFin_nonneg hg.isWeighted hg.isLocallyFinite (Kseq n) x)).trans (hrec.trans_le hvx_le)
    linarith
  have htendx : Filter.Tendsto (fun n ↦ capFin b (Kseq n) x) Filter.atTop (nhds 0) := by
    rw [tendsto_order]
    refine ⟨fun l hl ↦ Filter.eventually_atTop.mpr ⟨0, fun n _ ↦
      hl.trans_le (capFin_nonneg hg.isWeighted hg.isLocallyFinite (Kseq n) x)⟩, fun u hu ↦ ?_⟩
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp htend0).2 (u / 2) (half_pos hu))
    refine Filter.eventually_atTop.mpr ⟨max (max n₀ N₁) N₂, fun n hn ↦ ?_⟩
    linarith [hle2 n ((le_max_left _ _).trans hn), hN₂ n ((le_max_right _ _).trans hn)]
  exact ⟨⟨0, htendx⟩, effectiveCap_eq_of_tendsto htendx⟩

private lemma capFin_sub_lt_of_hasEffectiveCapacity {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) {a : V}
    (hCap : HasEffectiveCapacity b Kseq a) (x : V) {ε : K} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m n, N ≤ n → n ≤ m →
      0 ≤ capFin b (Kseq n) x - capFin b (Kseq m) x ∧
        capFin b (Kseq n) x - capFin b (Kseq m) x < ε / 2 := by
  let c := effectiveCap b Kseq a
  obtain ⟨n_a, hna⟩ := hEx.exists_mem a
  obtain ⟨n_x, hnx⟩ := hEx.exists_mem x
  let n₀ := max n_a n_x
  have ha0 : a ∈ Kseq n₀ := hEx.monotone (le_max_left n_a n_x) hna
  have hx0 : x ∈ Kseq n₀ := hEx.monotone (le_max_right n_a n_x) hnx
  have hv0_pos := dirichletSol_pos hg.isWeighted hg.isLocallyFinite (hEx.finite n₀)
    (hEx.isConnectedSubset n₀) ha0 hx0
  let C₀ : K := (dirichletSol b (Kseq n₀) a x)⁻¹
  have hC₀_pos : 0 < C₀ := inv_pos.mpr hv0_pos
  obtain ⟨R, hR_nn, hR⟩ := exists_path_resistance_bound hg a x
  let M₁ : K := capFin b (Kseq n₀) x + 1
  have hM₁_pos : 0 < M₁ := by linarith [capFin_nonneg hg.isWeighted hg.isLocallyFinite (Kseq n₀) x]
  let η : K := min 1 (ε / (8 * M₁))
  have hη_pos : 0 < η := lt_min one_pos (div_pos hε (by positivity))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  let δmax : K := min (2⁻¹ : K) (ε / (96 * M₁))
  have hδmax_pos : 0 < δmax := lt_min (by positivity) (div_pos hε (by positivity))
  let K₁ : K := C₀ ^ 2 * (R + 1)
  have hK₁_pos : 0 < K₁ := mul_pos (pow_pos hC₀_pos 2) (by linarith)
  let K₂ : K := 4 * (1 + η⁻¹) * C₀ ^ 2
  have hK₂_pos : 0 < K₂ := by positivity
  let θ : K := min (δmax ^ 2 / K₁) (ε / (8 * K₂))
  have hθ_pos : 0 < θ := lt_min (div_pos (pow_pos hδmax_pos 2) hK₁_pos) (div_pos hε (by positivity))
  have htend_a := tendsto_capFin_effectiveCap hCap
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp htend_a).1 (c - θ / 2) (by linarith))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp htend_a).2 (c + θ / 2) (by linarith))
  refine ⟨max n₀ (max N₁ N₂), fun m n hn hnm ↦ ?_⟩
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
  have hm0 : n₀ ≤ m := hn0.trans hnm
  have han : a ∈ Kseq n := hEx.monotone hn0 ha0
  have hxn : x ∈ Kseq n := hEx.monotone hn0 hx0
  have ham : a ∈ Kseq m := hEx.monotone hm0 ha0
  have hxm : x ∈ Kseq m := hEx.monotone hm0 hx0
  have hanti_x := capFin_anti hg.isWeighted hg.isLocallyFinite hxn (hEx.monotone hnm)
    (hEx.finite n) (hEx.finite m) (hEx.isConnectedSubset n) (hEx.isConnectedSubset m)
  have hcapm_lt_M₁ : capFin b (Kseq m) x < M₁ := by
    have hle0 := capFin_anti hg.isWeighted hg.isLocallyFinite hx0 (hEx.monotone hm0)
      (hEx.finite n₀) (hEx.finite m) (hEx.isConnectedSubset n₀) (hEx.isConnectedSubset m)
    dsimp [M₁]; linarith
  let Δa : K := capFin b (Kseq n) a - capFin b (Kseq m) a
  have hΔa_nn : 0 ≤ Δa := sub_nonneg.mpr
    (capFin_anti hg.isWeighted hg.isLocallyFinite han (hEx.monotone hnm)
      (hEx.finite n) (hEx.finite m) (hEx.isConnectedSubset n) (hEx.isConnectedSubset m))
  have hΔa_lt : Δa < θ := by
    have hn_up := hN₂ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
    have hm_lo := hN₁ m ((((le_max_left _ _).trans (le_max_right _ _)).trans hn).trans hnm)
    dsimp [Δa]; linarith
  let vmx := dirichletSol b (Kseq m) x
  let vma := dirichletSol b (Kseq m) a
  let vna := dirichletSol b (Kseq n) a
  let w : V → K := vma - vna
  have hw_fin : (Function.support w).Finite :=
    ((hasFiniteSupport_dirichletSol b (Kseq m) a).union
      (hasFiniteSupport_dirichletSol b (Kseq n) a)).subset (Function.support_sub vma vna)
  have hC₀w_fin : (Function.support (C₀ • w)).Finite :=
    hw_fin.subset fun z hz ↦ mt (fun h0 : w z = 0 ↦ by simp [h0]) hz
  have hQw : energyForm b w = Δa :=
    energyForm_dirichletSol_sub hg.isWeighted hg.isLocallyFinite han (hEx.monotone hnm)
      (hEx.finite n) (hEx.finite m) (hEx.isConnectedSubset n) (hEx.isConnectedSubset m)
  let δ : K := C₀ * (vma x - vna x)
  have hδ_nn : 0 ≤ δ := mul_nonneg hC₀_pos.le (sub_nonneg.mpr
    (dirichletSol_mono hg.isWeighted hg.isLocallyFinite (hEx.finite n) (hEx.finite m)
      (hEx.isConnectedSubset n) (hEx.isConnectedSubset m) han (hEx.monotone hnm) x))
  have hδ_sq : δ ^ 2 < δmax ^ 2 := by
    have hwa : w a = 0 := by
      simp [w, vma, vna, dirichletSol_self hg.isWeighted hg.isLocallyFinite (hEx.finite m)
        (hEx.isConnectedSubset m) ham, dirichletSol_self hg.isWeighted hg.isLocallyFinite
        (hEx.finite n) (hEx.isConnectedSubset n) han]
    have hpath_w := hR w hw_fin; rw [hwa, zero_sub, neg_sq, hQw] at hpath_w
    have hm := mul_lt_mul_of_pos_left (hΔa_lt.trans_le (min_le_left _ _)) hK₁_pos
    have hmul1 : K₁ * Δa < δmax ^ 2 := by field_simp [hK₁_pos.ne'] at hm ⊢; linarith
    calc δ ^ 2 = C₀ ^ 2 * (w x) ^ 2 := by dsimp [δ, w]; ring
      _ ≤ C₀ ^ 2 * (R * Δa) := mul_le_mul_of_nonneg_left hpath_w (sq_nonneg C₀)
      _ ≤ C₀ ^ 2 * ((R + 1) * Δa) := by nlinarith
      _ = K₁ * Δa := by dsimp [K₁]; ring
      _ < δmax ^ 2 := hmul1
  have hδ_lt : δ < δmax := by
    by_contra hge; push Not at hge; exact hδ_sq.not_ge (pow_le_pow_left₀ hδmax_pos.le hge 2)
  have hδ_le_half : δ ≤ 2⁻¹ := hδ_lt.le.trans (min_le_left _ _)
  have h1mδ_pos : 0 < 1 - δ := by linarith
  let u : V → K := vmx - C₀ • w
  let g : V → K := fun z ↦ max 0 (u z)
  have hu_fin : (Function.support u).Finite :=
    ((hasFiniteSupport_dirichletSol b (Kseq m) x).union hC₀w_fin).subset
      (Function.support_sub _ _)
  have hg_out : ∀ z, z ∉ Kseq n → g z = 0 := fun z hz ↦ by
    have hvna0 : vna z = 0 := dirichletSol_of_notMem (Kseq n) a hz
    have hle_z := dirichletSol_le_inv_mul hg hEx ha0 hx0 hm0 z
    have hu_nonpos : u z ≤ 0 := by
      simp only [u, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvna0, sub_zero]; linarith
    exact max_eq_left hu_nonpos
  have hgx : g x = 1 - δ := by
    have hvmx1 := dirichletSol_self hg.isWeighted hg.isLocallyFinite
      (hEx.finite m) (hEx.isConnectedSubset m) hxm
    have hux : u x = 1 - δ := by simp [u, vmx, w, δ, hvmx1]
    rw [show g x = max 0 (u x) from rfl, hux, max_eq_right h1mδ_pos.le]
  let f : V → K := (1 - δ)⁻¹ • g
  have hf_fin : (Function.support f).Finite :=
    (hEx.finite n).subset fun z hz ↦ by by_contra hzn; exact hz (by simp [f, hg_out z hzn])
  have hmin_n : capFin b (Kseq n) x ≤ energyForm b f := by
    rw [capFin_eq_energyForm hg.isWeighted hg.isLocallyFinite (hEx.finite n)
      (hEx.isConnectedSubset n) hxn]
    exact energyForm_dirichletSol_le hg.isWeighted hg.isLocallyFinite (hEx.finite n)
      (hEx.isConnectedSubset n) hxn hf_fin (by simp [f, hgx, inv_mul_cancel₀ h1mδ_pos.ne'])
      (fun z hz ↦ by simp [f, hg_out z hz])
  have hQg_le : energyForm b g ≤ (1 + η) * capFin b (Kseq m) x + (1 + η⁻¹) * C₀ ^ 2 * Δa := by
    have hmarkov := energyForm_max_zero_le hg.isWeighted hg.isLocallyFinite hu_fin
    have hyoung := energyForm_sub_le_young hg.isWeighted hg.isLocallyFinite
      (hasFiniteSupport_dirichletSol b (Kseq m) x) hC₀w_fin hη_pos
    have hQvmx : energyForm b vmx = capFin b (Kseq m) x :=
      (capFin_eq_energyForm hg.isWeighted hg.isLocallyFinite (hEx.finite m)
        (hEx.isConnectedSubset m) hxm).symm
    rw [hQvmx, energyForm_smul, hQw] at hyoung
    linarith
  obtain ⟨hinv2_le4, hinv2_le⟩ := inv_one_sub_sq_bounds hδ_nn hδ_le_half
  have hcapm_nn := capFin_nonneg hg.isWeighted hg.isLocallyFinite (Kseq m) x
  have hQf_le : energyForm b f ≤ (1 + 6 * δ) * (1 + η) * capFin b (Kseq m) x + K₂ * Δa := by
    rw [energyForm_smul]
    have hmul := mul_le_mul_of_nonneg_left hQg_le (sq_nonneg ((1 - δ)⁻¹))
    have ht1 := (mul_le_mul_of_nonneg_right hinv2_le
      (mul_nonneg (by linarith : 0 ≤ 1 + η) hcapm_nn)).trans_eq (by ring :
        (1 + 6 * δ) * ((1 + η) * capFin b (Kseq m) x) =
          (1 + 6 * δ) * (1 + η) * capFin b (Kseq m) x)
    have ht2 := (mul_le_mul_of_nonneg_right hinv2_le4
      (by positivity : 0 ≤ (1 + η⁻¹) * C₀ ^ 2 * Δa)).trans_eq (by dsimp [K₂]; ring :
        4 * ((1 + η⁻¹) * C₀ ^ 2 * Δa) = K₂ * Δa)
    linarith
  have hb1 : η * capFin b (Kseq m) x ≤ ε / 8 :=
    (mul_le_mul (min_le_right _ _) hcapm_lt_M₁.le hcapm_nn
      (div_nonneg hε.le (by positivity))).trans_eq (by field_simp [hM₁_pos.ne'])
  have hb2 : 6 * δ * (1 + η) * capFin b (Kseq m) x ≤ ε / 8 := by
    have hδ_b : δ ≤ ε / (96 * M₁) := hδ_lt.le.trans (min_le_right _ _)
    have h1 := (mul_le_mul_of_nonneg_right (by linarith : 1 + η ≤ 2)
      (mul_nonneg (by norm_num : (0 : K) ≤ 6) (mul_nonneg hδ_nn hcapm_nn)))
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul hδ_b hcapm_lt_M₁.le hcapm_nn (div_nonneg hε.le (by positivity)))
      (by norm_num : (0 : K) ≤ 12)
    have h3 : 12 * ((ε / (96 * M₁)) * M₁) = ε / 8 := by field_simp [hM₁_pos.ne']; ring
    linarith [show 6 * δ * (1 + η) * capFin b (Kseq m) x =
      (1 + η) * (6 * (δ * capFin b (Kseq m) x)) by ring,
      show 2 * (6 * (δ * capFin b (Kseq m) x)) = 12 * (δ * capFin b (Kseq m) x) by ring]
  have hb3 : K₂ * Δa < ε / 8 := by
    have hm := mul_lt_mul_of_pos_left (hΔa_lt.trans_le (min_le_right _ _)) hK₂_pos
    field_simp [hK₂_pos.ne'] at hm ⊢; linarith
  have hexp : (1 + 6 * δ) * (1 + η) * capFin b (Kseq m) x =
      capFin b (Kseq m) x + η * capFin b (Kseq m) x + 6 * δ * (1 + η) * capFin b (Kseq m) x := by
    ring
  exact ⟨sub_nonneg.mpr hanti_x, by linarith⟩

/-- Unconditional Cauchy transfer over every ordered field: if `HasEffectiveCapacity b Kseq a` holds
for some `a : V`, then for every `x : V` the sequence `n ↦ capFin b (Kseq n) x` is metric-Cauchy
(`∀ ε > 0, ∃ N, ∀ m n ≥ N, |capFin b (Kseq m) x - capFin b (Kseq n) x| < ε`). -/
theorem isCauchy_capFin_of_hasEffectiveCapacity {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) {a : V}
    (hCap : HasEffectiveCapacity b Kseq a) (x : V) {ε : K} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → |capFin b (Kseq m) x - capFin b (Kseq n) x| < ε := by
  obtain ⟨N, hstep⟩ := capFin_sub_lt_of_hasEffectiveCapacity hg hEx hCap x hε
  refine ⟨N, fun m n hm hn ↦ ?_⟩
  rcases le_total n m with hnm | hmn
  · obtain ⟨h0, hlt⟩ := hstep m n hn hnm; rw [abs_sub_comm, abs_of_nonneg h0]; linarith
  · obtain ⟨h0, hlt⟩ := hstep n m hm hmn; rw [abs_of_nonneg h0]; linarith

end EffectiveCapacityOrder

section CompleteEffectiveCapacity

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [UniformSpace K] [OrderTopology K] [IsUniformAddGroup K] [CompleteSpace K]

/-- Base-vertex invariance of `HasEffectiveCapacity` over a uniformly complete ordered field: if
`HasEffectiveCapacity b Kseq a` holds for some `a : V`, then `HasEffectiveCapacity b Kseq x` holds
for every `x : V`. -/
theorem hasEffectiveCapacity_of_hasEffectiveCapacity {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) {a : V}
    (hCap : HasEffectiveCapacity b Kseq a) (x : V) :
    HasEffectiveCapacity b Kseq x := by
  have hbasis := (nhds_basis_zero_abs_lt (α := K)).uniformity_of_nhds_zero
  have hcauchy : CauchySeq (fun n ↦ capFin b (Kseq n) x) := by
    rw [hbasis.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := isCauchy_capFin_of_hasEffectiveCapacity hg hEx hCap x hε
    exact ⟨N, fun m hm n hn ↦ hN n m hn hm⟩
  exact cauchySeq_tendsto_of_complete hcauchy

end CompleteEffectiveCapacity

/-! ### Capacity type classification -/

section CapacityTypeDefs

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]

/-- A graph has *null capacity* along `Kseq` if `c(a) = 0` for some vertex `a : V`. -/
def HasNullCapacity (b : V → V → K) (Kseq : ℕ → Set V) : Prop :=
  ∃ a : V, HasEffectiveCapacity b Kseq a ∧ effectiveCap b Kseq a = 0

theorem hasNullCapacity_def (b : V → V → K) (Kseq : ℕ → Set V) :
    HasNullCapacity b Kseq =
      ∃ a : V, HasEffectiveCapacity b Kseq a ∧ effectiveCap b Kseq a = 0 := by rfl

theorem hasNullCapacity_iff {b : V → V → K} {Kseq : ℕ → Set V} :
    HasNullCapacity b Kseq ↔
      ∃ a : V, HasEffectiveCapacity b Kseq a ∧ effectiveCap b Kseq a = 0 := .rfl

/-- A graph has *positive capacity* along `Kseq` if `c(a)` exists and `c(a) ≠ 0` for some vertex
`a : V`. -/
def HasPositiveCapacity (b : V → V → K) (Kseq : ℕ → Set V) : Prop :=
  ∃ a : V, HasEffectiveCapacity b Kseq a ∧ effectiveCap b Kseq a ≠ 0

theorem hasPositiveCapacity_def (b : V → V → K) (Kseq : ℕ → Set V) :
    HasPositiveCapacity b Kseq =
      ∃ a : V, HasEffectiveCapacity b Kseq a ∧ effectiveCap b Kseq a ≠ 0 := by rfl

theorem hasPositiveCapacity_iff {b : V → V → K} {Kseq : ℕ → Set V} :
    HasPositiveCapacity b Kseq ↔
      ∃ a : V, HasEffectiveCapacity b Kseq a ∧ effectiveCap b Kseq a ≠ 0 := .rfl

/-- A graph has *divergent capacity* along `Kseq` if `c(a)` fails to exist for some `a : V`. -/
def HasDivergentCapacity (b : V → V → K) (Kseq : ℕ → Set V) : Prop :=
  ∃ a : V, ¬ HasEffectiveCapacity b Kseq a

theorem hasDivergentCapacity_def (b : V → V → K) (Kseq : ℕ → Set V) :
    HasDivergentCapacity b Kseq = ∃ a : V, ¬ HasEffectiveCapacity b Kseq a := by rfl

theorem hasDivergentCapacity_iff {b : V → V → K} {Kseq : ℕ → Set V} :
    HasDivergentCapacity b Kseq ↔ ∃ a : V, ¬ HasEffectiveCapacity b Kseq a := .rfl

end CapacityTypeDefs

section OrderCapType

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K]

/-- On a nonempty connected locally finite weighted graph, null capacity holds for some vertex iff
it holds for all vertices (over every ordered field). -/
theorem hasNullCapacity_iff_forall [Nonempty V] {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) :
    HasNullCapacity b Kseq ↔
      ∀ a : V, HasEffectiveCapacity b Kseq a ∧ effectiveCap b Kseq a = 0 :=
  ⟨fun ⟨_, hCap, hZero⟩ a ↦ hasEffectiveCapacity_and_eq_zero_of_eq_zero hg hEx hCap hZero a,
   fun hall ↦ ⟨Classical.arbitrary V, hall _⟩⟩

/-- Exhaustion-independence of `HasNullCapacity`. -/
theorem hasNullCapacity_iff_of_isExhaustion {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kseq₁ Kseq₂ : ℕ → Set V}
    (hEx₁ : IsExhaustion b Kseq₁) (hEx₂ : IsExhaustion b Kseq₂) :
    HasNullCapacity b Kseq₁ ↔ HasNullCapacity b Kseq₂ := by
  refine exists_congr fun a ↦ ⟨fun ⟨h, h0⟩ ↦ ?_, fun ⟨h, h0⟩ ↦ ?_⟩
  · exact ⟨(hasEffectiveCapacity_iff_of_isExhaustion hb hlf hEx₁ hEx₂ a).mp h,
      (effectiveCap_eq_of_isExhaustion hb hlf hEx₁ hEx₂ h).symm.trans h0⟩
  · exact ⟨(hasEffectiveCapacity_iff_of_isExhaustion hb hlf hEx₁ hEx₂ a).mpr h,
      (effectiveCap_eq_of_isExhaustion hb hlf hEx₁ hEx₂
        ((hasEffectiveCapacity_iff_of_isExhaustion hb hlf hEx₁ hEx₂ a).mpr h)).trans h0⟩

/-- Exhaustion-independence of `HasPositiveCapacity`. -/
theorem hasPositiveCapacity_iff_of_isExhaustion {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kseq₁ Kseq₂ : ℕ → Set V}
    (hEx₁ : IsExhaustion b Kseq₁) (hEx₂ : IsExhaustion b Kseq₂) :
    HasPositiveCapacity b Kseq₁ ↔ HasPositiveCapacity b Kseq₂ := by
  refine exists_congr fun a ↦ ⟨fun ⟨h, hne⟩ ↦ ?_, fun ⟨h, hne⟩ ↦ ?_⟩
  · exact ⟨(hasEffectiveCapacity_iff_of_isExhaustion hb hlf hEx₁ hEx₂ a).mp h,
      (effectiveCap_eq_of_isExhaustion hb hlf hEx₁ hEx₂ h) ▸ hne⟩
  · exact ⟨(hasEffectiveCapacity_iff_of_isExhaustion hb hlf hEx₁ hEx₂ a).mpr h,
      (effectiveCap_eq_of_isExhaustion hb hlf hEx₂ hEx₁ h) ▸ hne⟩

/-- Exhaustion-independence of `HasDivergentCapacity`. -/
theorem hasDivergentCapacity_iff_of_isExhaustion {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kseq₁ Kseq₂ : ℕ → Set V}
    (hEx₁ : IsExhaustion b Kseq₁) (hEx₂ : IsExhaustion b Kseq₂) :
    HasDivergentCapacity b Kseq₁ ↔ HasDivergentCapacity b Kseq₂ :=
  exists_congr fun a ↦ not_congr (hasEffectiveCapacity_iff_of_isExhaustion hb hlf hEx₁ hEx₂ a)

end OrderCapType

section CompleteCapType

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [UniformSpace K] [OrderTopology K] [IsUniformAddGroup K] [CompleteSpace K]

/-- Over a uniformly complete ordered field, positive capacity holds for some vertex iff `0 < c(a)`
holds for all vertices. -/
theorem hasPositiveCapacity_iff_forall [Nonempty V] {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) :
    HasPositiveCapacity b Kseq ↔
      ∀ a : V, HasEffectiveCapacity b Kseq a ∧ 0 < effectiveCap b Kseq a := by
  refine ⟨fun ⟨a₀, hCap₀, hne₀⟩ a ↦ ?_,
    fun hall ↦ let a₀ := Classical.arbitrary V; ⟨a₀, (hall a₀).1, (hall a₀).2.ne'⟩⟩
  have hCapa := hasEffectiveCapacity_of_hasEffectiveCapacity hg hEx hCap₀ a
  refine ⟨hCapa, (effectiveCap_nonneg hg.isWeighted hg.isLocallyFinite hCapa).lt_of_ne' fun h0 ↦ ?_⟩
  exact hne₀ (hasEffectiveCapacity_and_eq_zero_of_eq_zero hg hEx hCapa h0 a₀).2

/-- Over a uniformly complete ordered field, divergent capacity holds for some vertex iff it holds
for all vertices. -/
theorem hasDivergentCapacity_iff_forall [Nonempty V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) :
    HasDivergentCapacity b Kseq ↔ ∀ a : V, ¬ HasEffectiveCapacity b Kseq a :=
  ⟨fun ⟨a₀, hnot⟩ _ hCapa ↦
    hnot (hasEffectiveCapacity_of_hasEffectiveCapacity hg hEx hCapa a₀),
   fun hall ↦ ⟨Classical.arbitrary V, hall _⟩⟩

/-- Exhaustive and mutually exclusive trichotomy among null, positive, and divergent capacity over
a uniformly complete ordered field. -/
theorem capacity_trichotomy [Nonempty V] {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) :
    (HasNullCapacity b Kseq ∧ ¬ HasPositiveCapacity b Kseq ∧ ¬ HasDivergentCapacity b Kseq) ∨
    (¬ HasNullCapacity b Kseq ∧ HasPositiveCapacity b Kseq ∧ ¬ HasDivergentCapacity b Kseq) ∨
    (¬ HasNullCapacity b Kseq ∧ ¬ HasPositiveCapacity b Kseq ∧ HasDivergentCapacity b Kseq) := by
  let a₀ : V := Classical.arbitrary V
  by_cases hCap : HasEffectiveCapacity b Kseq a₀
  · have hndiv : ¬ HasDivergentCapacity b Kseq := fun hdiv ↦
      (hasDivergentCapacity_iff_forall hg hEx).mp hdiv a₀ hCap
    rcases eq_or_ne (effectiveCap b Kseq a₀) 0 with h0 | hne
    · refine .inl ⟨⟨a₀, hCap, h0⟩, fun hpos ↦ ?_, hndiv⟩
      exact ((hasPositiveCapacity_iff_forall hg hEx).mp hpos a₀).2.ne' h0
    · refine .inr (.inl ⟨fun hnull ↦ hne ((hasNullCapacity_iff_forall hg hEx).mp hnull a₀).2,
        ⟨a₀, hCap, hne⟩, hndiv⟩)
  · refine .inr (.inr ⟨fun ⟨_, ha, _⟩ ↦
      hCap (hasEffectiveCapacity_of_hasEffectiveCapacity hg hEx ha a₀),
      fun ⟨_, ha, _⟩ ↦ hCap (hasEffectiveCapacity_of_hasEffectiveCapacity hg hEx ha a₀),
      ⟨a₀, hCap⟩⟩)

end CompleteCapType

end Papers.arxiv_2406_17344

end
