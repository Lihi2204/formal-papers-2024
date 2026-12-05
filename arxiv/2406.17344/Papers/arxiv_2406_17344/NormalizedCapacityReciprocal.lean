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

public import Papers.arxiv_2406_17344.Capacity
public import Papers.arxiv_2406_17344.GraphComponents

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Reciprocal of the Normalized Capacity and Local Harnack Inequality

This module formalizes the reciprocal of the real part of the normalized capacity on finite
connected subsets and along graph exhaustions, together with the uniform local Harnack inequality
and component-level finiteness invariance:

1. **Normalized capacity bounds and finite-subset reciprocal `greenFin`**:
   `dirichletSol_mem_archimedean`, `capFin_div_vertexWeight_mem_archimedean`,
   `capFin_div_vertexWeight_anti`, `realPart_capFin_div_vertexWeight_eq_tsum`, `greenFin`,
   `one_le_greenFin`, `greenFin_mono`, `greenFin_eq_inv_tsum`, `greenFin_lt_top_iff_asympEq_one`,
   and `greenFin_eq_top_iff_isInfinitesimal`.
2. **Exhaustion limit `greenLim` and effective-capacity representation**:
   `greenLim`, `greenFin_le_greenFin_succ`, `tendsto_greenFin_greenLim`, `greenFin_le_greenLim`,
   `one_le_greenLim`, `greenLim_eq_iSup_of_mem_zero`, `greenLim_eq_of_isExhaustion`,
   `effectiveCap_div_vertexWeight_mem_archimedean`, and `greenLim_eq_inv_realPart_effectiveCap`.
3. **Uniform local Harnack inequality, component invariance, and real-part constancy**:
   `exists_uniform_harnack_rat_of_reaches`, `exists_uniform_harnack_rat_of_communicates`,
   `asympLe_dirichletSol_of_reaches`, `asympEq_dirichletSol_of_communicates`,
   `greenFin_lt_top_iff_of_communicates`, `greenFin_eq_top_iff_of_communicates`,
   `greenLim_lt_top_iff_of_communicates`, `greenLim_eq_top_iff_of_communicates`, and
   `realPart_dirichletSol_eq_of_communicates_of_asympLt`.

## Main declarations

- `dirichletSol_mem_archimedean`, `capFin_div_vertexWeight_mem_archimedean`,
  `capFin_div_vertexWeight_anti`, `realPart_capFin_div_vertexWeight_eq_tsum`
- `greenFin`, `greenFin_eq_inv_ofReal`, `one_le_greenFin`, `greenFin_mono`, `greenFin_eq_inv_tsum`,
  `greenFin_lt_top_iff_asympEq_one`, `greenFin_eq_top_iff_isInfinitesimal`
- `greenLim`, `greenFin_le_greenFin_succ`, `tendsto_greenFin_greenLim`, `greenFin_le_greenLim`,
  `one_le_greenLim`, `greenLim_eq_iSup_of_mem_zero`, `greenLim_eq_of_isExhaustion`,
  `effectiveCap_div_vertexWeight_mem_archimedean`, `greenLim_eq_inv_realPart_effectiveCap`
- `exists_uniform_harnack_rat_of_reaches`, `exists_uniform_harnack_rat_of_communicates`,
  `asympLe_dirichletSol_of_reaches`, `asympEq_dirichletSol_of_communicates`
- `greenFin_lt_top_iff_of_communicates`, `greenFin_eq_top_iff_of_communicates`,
  `greenFin_lt_top_iff_of_stronglyConnectedComponent`,
  `greenFin_eq_top_iff_of_stronglyConnectedComponent`,
  `greenLim_lt_top_iff_of_communicates`, `greenLim_eq_top_iff_of_communicates`,
  `greenLim_lt_top_iff_of_stronglyConnectedComponent`,
  `greenLim_eq_top_iff_of_stronglyConnectedComponent`
- `realPart_dirichletSol_eq_of_communicates_of_asympLt`,
  `realPart_dirichletSol_eq_of_communicates_univ_of_asympLt`

## Source correspondence

- `main.tex` (`arXiv:2406.17344`, Section 4,
  lines 901–1008):
  - `\label{cor::GassolOfDP}` (Lemma 4.1, lines 906–922): `dirichletSol_mem_archimedean`,
    `capFin_div_vertexWeight_mem_archimedean`, `capFin_div_vertexWeight_anti`,
    `capFin_div_vertexWeight_le_one`, `realPart_capFin_div_vertexWeight_eq_tsum`,
    `one_le_greenFin`, `greenFin_mono`, `greenFin_eq_inv_tsum`.
  - Definition 4.2 and remarks (lines 928–942): `greenFin`, `greenLim`,
    `greenFin_le_greenFin_succ`, `tendsto_greenFin_greenLim`, `greenFin_le_greenLim`,
    `one_le_greenLim`, `greenLim_eq_iSup_of_mem_zero`, `greenLim_eq_of_isExhaustion`,
    `effectiveCap_div_vertexWeight_mem_archimedean`, `greenLim_eq_inv_realPart_effectiveCap`.
  - `\label{lemma::Harnack}` (Lemma 4.3, lines 948–964): `exists_uniform_harnack_rat_of_reaches`,
    `exists_uniform_harnack_rat_of_communicates`, `asympLe_dirichletSol_of_reaches`,
    `asympEq_dirichletSol_of_communicates`.
  - `\label{thm:Harnack}` (Theorem 4.4, lines 972–990): `greenFin_lt_top_iff_of_communicates`,
    `greenFin_eq_top_iff_of_communicates`, `greenFin_lt_top_iff_of_stronglyConnectedComponent`,
    `greenFin_eq_top_iff_of_stronglyConnectedComponent`, `greenLim_lt_top_iff_of_communicates`,
    `greenLim_eq_top_iff_of_communicates`, `greenLim_lt_top_iff_of_stronglyConnectedComponent`,
    `greenLim_eq_top_iff_of_stronglyConnectedComponent`.
  - Lemma 4.5 (lines 997–1007): `realPart_dirichletSol_eq_of_communicates_of_asympLt`,
    `realPart_dirichletSol_eq_of_communicates_univ_of_asympLt`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2406_17344

/-! ### Normalized capacity bounds and finite-subset reciprocal `greenFin` -/

section GreenFin

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every value `dirichletSol b Kset a x` belongs to `ValuationSubring.archimedean K` since
`0 ≤ dirichletSol b Kset a x ≤ 1`. -/
theorem dirichletSol_mem_archimedean (b : V → V → K) (Kset : Set V) (a x : V) :
    dirichletSol b Kset a x ∈ ValuationSubring.archimedean K :=
  ⟨1, by
    rw [abs_of_nonneg (dirichletSol_nonneg b Kset a x), Nat.cast_one]
    exact dirichletSol_le_one b Kset a x⟩

/-- Nonnegativity of the normalized capacity `capFin b Kset a / vertexWeight b a`. -/
theorem capFin_div_vertexWeight_nonneg {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (Kset : Set V) (a : V) :
    0 ≤ capFin b Kset a / vertexWeight b a :=
  div_nonneg (capFin_nonneg hb hlf Kset a) (vertexWeight_nonneg hb a)

/-- For any locally finite weighted graph `b`, the normalized capacity
`capFin b Kset a / vertexWeight b a` belongs to `ValuationSubring.archimedean K`. -/
theorem capFin_div_vertexWeight_mem_archimedean {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (Kset : Set V) (a : V) :
    capFin b Kset a / vertexWeight b a ∈ ValuationSubring.archimedean K :=
  ⟨1, by
    rw [abs_of_nonneg (capFin_div_vertexWeight_nonneg hb hlf Kset a), Nat.cast_one]
    exact capFin_div_vertexWeight_le_one hb hlf Kset a⟩

/-- Domain antitonicity of the normalized capacity: if `a ∈ Kset ⊆ Lset` for finite connected
subsets `Kset, Lset`, then
`capFin b Lset a / vertexWeight b a ≤ capFin b Kset a / vertexWeight b a`. -/
theorem capFin_div_vertexWeight_anti {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset Lset : Set V} {a : V} (ha : a ∈ Kset)
    (hKL : Kset ⊆ Lset) (hK : Kset.Finite) (hL : Lset.Finite)
    (hconnK : IsConnectedSubset b Kset) (hconnL : IsConnectedSubset b Lset) :
    capFin b Lset a / vertexWeight b a ≤ capFin b Kset a / vertexWeight b a :=
  div_le_div_of_nonneg_right (capFin_anti hb hlf ha hKL hK hL hconnK hconnL)
    (vertexWeight_nonneg hb a)

/-- Real-part expansion of the normalized capacity in terms of the punctured Dirichlet solution:
`ρ(cap_K(a) / b(a)) = ∑' x, (1 - ρ(v(x))) * ρ(p(a, x))`. -/
theorem realPart_capFin_div_vertexWeight_eq_tsum [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset) :
    realPart K ⟨capFin b Kset a / vertexWeight b a,
        capFin_div_vertexWeight_mem_archimedean hg.isWeighted hg.isLocallyFinite Kset a⟩ =
      ∑' x : V,
        (1 - realPart K ⟨dirichletSol b Kset a x, dirichletSol_mem_archimedean b Kset a x⟩) *
          realPart K ⟨normWeight b a x,
            normWeight_mem_archimedean hg.isWeighted hg.isLocallyFinite a x⟩ := by
  have hb := hg.isWeighted
  have hlf := hg.isLocallyFinite
  have hba : 0 < vertexWeight b a := vertexWeight_pos hg a
  let S : Finset V := (hlf.finite_adj a).toFinset
  let v := dirichletSol b Kset a
  have hv1 : v a = 1 := dirichletSol_self hb hlf hK hconn ha
  have hsupp_p : Function.support (normWeight b a) ⊆ (S : Set V) := fun x hx ↦ by
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact (normWeight_pos_iff hb hlf).mp ((normWeight_nonneg hb a x).lt_of_ne' hx)
  have h1_sum : (1 : K) = ∑ x ∈ S, normWeight b a x := by
    rw [← finsum_normWeight_eq_one hg a, finsum_eq_sum_of_support_subset _ hsupp_p]
  have hcap_eq : capFin b Kset a / vertexWeight b a =
      ∑ x ∈ S, (1 - v x) * normWeight b a x := by
    have hrhs : ∑ x ∈ S, (1 - v x) * normWeight b a x =
        (∑ x ∈ S, normWeight b a x) - ∑ x ∈ S, v x * normWeight b a x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [capFin_def, mul_div_cancel_right₀ _ hba.ne',
      graphLaplacian_eq_sub_transOp hb hlf v hba.ne', hv1, hrhs, h1_sum, transOp_eq_sum hb hlf v a]
  let termSub : V → ValuationSubring.archimedean K := fun x ↦
    (1 - ⟨v x, dirichletSol_mem_archimedean b Kset a x⟩) *
      ⟨normWeight b a x, normWeight_mem_archimedean hb hlf a x⟩
  have hsub_eq : (⟨capFin b Kset a / vertexWeight b a,
      capFin_div_vertexWeight_mem_archimedean hb hlf Kset a⟩ :
      ValuationSubring.archimedean K) = ∑ x ∈ S, termSub x := by
    apply Subtype.ext; push_cast; exact hcap_eq
  have hzero_out : ∀ x ∉ S,
      (1 - realPart K ⟨v x, dirichletSol_mem_archimedean b Kset a x⟩) *
        realPart K ⟨normWeight b a x, normWeight_mem_archimedean hb hlf a x⟩ = 0 := fun x hxS ↦ by
    have hp0 : normWeight b a x = 0 := by
      by_contra hp; exact hxS (hsupp_p hp)
    have hsub0 : (⟨normWeight b a x, normWeight_mem_archimedean hb hlf a x⟩ :
        ValuationSubring.archimedean K) = 0 := Subtype.ext hp0
    rw [hsub0, realPart_zero, mul_zero]
  rw [hsub_eq, realPart_sum, tsum_eq_sum hzero_out]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [realPart_mul, realPart_sub, realPart_one]

/-- Reciprocal `G_K(a) = (ρ(cap_K(a) / b(a)))⁻¹ ∈ [1, ∞]` of the real part of the normalized
capacity on `Kset` at `a` (totalized to `0` if `cap_K(a) / b(a) ∉ K_f`). -/
noncomputable def greenFin (b : V → V → K) (Kset : Set V) (a : V) : ℝ≥0∞ := by
  classical
  exact if h : capFin b Kset a / vertexWeight b a ∈ ValuationSubring.archimedean K then
    (ENNReal.ofReal (realPart K ⟨capFin b Kset a / vertexWeight b a, h⟩))⁻¹
  else 0

theorem greenFin_def (b : V → V → K) (Kset : Set V) (a : V) :
    greenFin b Kset a = (by
      classical
      exact if h : capFin b Kset a / vertexWeight b a ∈ ValuationSubring.archimedean K then
        (ENNReal.ofReal (realPart K ⟨capFin b Kset a / vertexWeight b a, h⟩))⁻¹
      else 0) := by rfl

/-- On any locally finite weighted graph, `greenFin b Kset a` is the extended-nonnegative-real
reciprocal of `realPart K (capFin b Kset a / vertexWeight b a)`. -/
theorem greenFin_eq_inv_ofReal {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (Kset : Set V) (a : V) :
    greenFin b Kset a =
      (ENNReal.ofReal (realPart K ⟨capFin b Kset a / vertexWeight b a,
        capFin_div_vertexWeight_mem_archimedean hb hlf Kset a⟩))⁻¹ := by
  classical simp [greenFin_def, capFin_div_vertexWeight_mem_archimedean hb hlf Kset a]

/-- Lower bound `1 ≤ greenFin b Kset a` on any locally finite weighted graph. -/
theorem one_le_greenFin {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (Kset : Set V) (a : V) :
    1 ≤ greenFin b Kset a := by
  rw [greenFin_eq_inv_ofReal hb hlf Kset a, ← inv_one, ENNReal.inv_le_inv, ENNReal.ofReal_le_one]
  exact realPart_le_one (capFin_div_vertexWeight_le_one hb hlf Kset a)

/-- Domain monotonicity of `greenFin`: if `a ∈ Kset ⊆ Lset` for finite connected subsets, then
`greenFin b Kset a ≤ greenFin b Lset a`. -/
theorem greenFin_mono {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset Lset : Set V} {a : V} (ha : a ∈ Kset)
    (hKL : Kset ⊆ Lset) (hK : Kset.Finite) (hL : Lset.Finite)
    (hconnK : IsConnectedSubset b Kset) (hconnL : IsConnectedSubset b Lset) :
    greenFin b Kset a ≤ greenFin b Lset a := by
  rw [greenFin_eq_inv_ofReal hb hlf Kset a, greenFin_eq_inv_ofReal hb hlf Lset a,
    ENNReal.inv_le_inv]
  exact ENNReal.ofReal_le_ofReal
    (realPart_mono (capFin_div_vertexWeight_anti hb hlf ha hKL hK hL hconnK hconnL))

/-- Series representation of `greenFin b Kset a` in terms of `realPart K` of `dirichletSol` and
`normWeight`. -/
theorem greenFin_eq_inv_tsum [Nontrivial V] {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kset : Set V} (hK : Kset.Finite) (hconn : IsConnectedSubset b Kset) {a : V}
    (ha : a ∈ Kset) :
    greenFin b Kset a =
      (ENNReal.ofReal (∑' x : V,
        (1 - realPart K ⟨dirichletSol b Kset a x, dirichletSol_mem_archimedean b Kset a x⟩) *
          realPart K ⟨normWeight b a x,
            normWeight_mem_archimedean hg.isWeighted hg.isLocallyFinite a x⟩))⁻¹ := by
  rw [greenFin_eq_inv_ofReal hg.isWeighted hg.isLocallyFinite Kset a,
    realPart_capFin_div_vertexWeight_eq_tsum hg hK hconn ha]

/-- `greenFin b Kset a < ⊤` holds if and only if `capFin b Kset a / vertexWeight b a ≃ 1`. -/
theorem greenFin_lt_top_iff_asympEq_one {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (Kset : Set V) (a : V) :
    greenFin b Kset a < ⊤ ↔ AsympEq (capFin b Kset a / vertexWeight b a) 1 := by
  rw [greenFin_eq_inv_ofReal hb hlf Kset a, ENNReal.inv_lt_top, ENNReal.ofReal_pos,
    realPart_pos_iff_asympEq_one (capFin_div_vertexWeight_nonneg hb hlf Kset a)]

/-- `greenFin b Kset a = ⊤` holds if and only if `capFin b Kset a / vertexWeight b a` is
infinitesimal in `K`. -/
theorem greenFin_eq_top_iff_isInfinitesimal {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (Kset : Set V) (a : V) :
    greenFin b Kset a = ⊤ ↔ IsInfinitesimal (capFin b Kset a / vertexWeight b a) := by
  let u : ValuationSubring.archimedean K :=
    ⟨capFin b Kset a / vertexWeight b a, capFin_div_vertexWeight_mem_archimedean hb hlf Kset a⟩
  have hnn : 0 ≤ realPart K u := realPart_nonneg (capFin_div_vertexWeight_nonneg hb hlf Kset a)
  have hle0 : realPart K u ≤ 0 ↔ realPart K u = 0 := ⟨fun h ↦ le_antisymm h hnn, fun h ↦ h.le⟩
  rw [greenFin_eq_inv_ofReal hb hlf Kset a, ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero, hle0,
    realPart_eq_zero_iff_isInfinitesimal]

end GreenFin

/-! ### Exhaustion limit `greenLim` and effective-capacity representation -/

section GreenLim

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Exhaustion limit `G(a) = limsup_{n → ∞} G_{K_n}(a) ∈ [1, ∞]` of the finite-subset normalized
capacity reciprocals. -/
noncomputable def greenLim (b : V → V → K) (Kseq : ℕ → Set V) (a : V) : ℝ≥0∞ :=
  Filter.limsup (fun n ↦ greenFin b (Kseq n) a) Filter.atTop

theorem greenLim_def (b : V → V → K) (Kseq : ℕ → Set V) (a : V) :
    greenLim b Kseq a = Filter.limsup (fun n ↦ greenFin b (Kseq n) a) Filter.atTop := by rfl

/-- Stepwise monotonicity `greenFin b (Kseq n) a ≤ greenFin b (Kseq (n + 1)) a` along an exhaustion
whenever `a ∈ Kseq n`. -/
theorem greenFin_le_greenFin_succ {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq)
    {a : V} {n : ℕ} (ha : a ∈ Kseq n) :
    greenFin b (Kseq n) a ≤ greenFin b (Kseq (n + 1)) a :=
  greenFin_mono hb hlf ha (hEx.monotone (Nat.le_succ n)) (hEx.finite n) (hEx.finite (n + 1))
    (hEx.isConnectedSubset n) (hEx.isConnectedSubset (n + 1))

/-- Along any exhaustion `Kseq`, `n ↦ greenFin b (Kseq n) a` converges in `ℝ≥0∞` to
`greenLim b Kseq a` (so the `limsup` is an actual limit). -/
theorem tendsto_greenFin_greenLim {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) (a : V) :
    Filter.Tendsto (fun n ↦ greenFin b (Kseq n) a) Filter.atTop (nhds (greenLim b Kseq a)) := by
  obtain ⟨n₀, han₀⟩ := hEx.exists_mem a
  have hmono : Monotone (fun k ↦ greenFin b (Kseq (k + n₀)) a) := fun i j hij ↦
    greenFin_mono hb hlf (hEx.monotone (Nat.le_add_left n₀ i) han₀)
      (hEx.monotone (Nat.add_le_add_right hij n₀)) (hEx.finite _) (hEx.finite _)
      (hEx.isConnectedSubset _) (hEx.isConnectedSubset _)
  have htend : Filter.Tendsto (fun n ↦ greenFin b (Kseq n) a) Filter.atTop
      (nhds (⨆ k, greenFin b (Kseq (k + n₀)) a)) :=
    (Filter.tendsto_add_atTop_iff_nat n₀).mp (tendsto_atTop_iSup hmono)
  rwa [greenLim_def, htend.limsup_eq]

/-- Along an exhaustion `Kseq`, `greenFin b (Kseq n) a ≤ greenLim b Kseq a` whenever `a ∈ Kseq n`.
-/
theorem greenFin_le_greenLim {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq)
    {a : V} {n : ℕ} (ha : a ∈ Kseq n) :
    greenFin b (Kseq n) a ≤ greenLim b Kseq a :=
  ge_of_tendsto (tendsto_greenFin_greenLim hb hlf hEx a)
    (Filter.eventually_atTop.mpr ⟨n, fun m hnm ↦
      greenFin_mono hb hlf ha (hEx.monotone hnm) (hEx.finite n) (hEx.finite m)
        (hEx.isConnectedSubset n) (hEx.isConnectedSubset m)⟩)

/-- Along any exhaustion `Kseq`, `1 ≤ greenLim b Kseq a`. -/
theorem one_le_greenLim {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) (a : V) :
    1 ≤ greenLim b Kseq a := by
  obtain ⟨n₀, han₀⟩ := hEx.exists_mem a
  exact (one_le_greenFin hb hlf (Kseq n₀) a).trans (greenFin_le_greenLim hb hlf hEx han₀)

/-- When `a ∈ Kseq 0`, `greenLim b Kseq a` equals the global supremum `⨆ n, greenFin b (Kseq n) a`.
-/
theorem greenLim_eq_iSup_of_mem_zero {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq)
    {a : V} (ha0 : a ∈ Kseq 0) :
    greenLim b Kseq a = ⨆ n, greenFin b (Kseq n) a := by
  have hmono : Monotone (fun n ↦ greenFin b (Kseq n) a) := fun m n hmn ↦
    greenFin_mono hb hlf (hEx.monotone (Nat.zero_le m) ha0) (hEx.monotone hmn)
      (hEx.finite m) (hEx.finite n) (hEx.isConnectedSubset m) (hEx.isConnectedSubset n)
  exact tendsto_nhds_unique (tendsto_greenFin_greenLim hb hlf hEx a) (tendsto_atTop_iSup hmono)

/-- Exhaustion-independence of `greenLim`: any two exhaustions yield the same value `G(a)`. -/
theorem greenLim_eq_of_isExhaustion {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kseq₁ Kseq₂ : ℕ → Set V}
    (hEx₁ : IsExhaustion b Kseq₁) (hEx₂ : IsExhaustion b Kseq₂) (a : V) :
    greenLim b Kseq₁ a = greenLim b Kseq₂ a := by
  have hle : ∀ {S₁ S₂ : ℕ → Set V}, IsExhaustion b S₁ → IsExhaustion b S₂ →
      greenLim b S₁ a ≤ greenLim b S₂ a := fun {S₁ S₂} h₁ h₂ ↦ by
    obtain ⟨n₀, han₀⟩ := h₁.exists_mem a
    refine le_of_tendsto (tendsto_greenFin_greenLim hb hlf h₁ a)
      (Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩)
    have han : a ∈ S₁ n := h₁.monotone hn han₀
    obtain ⟨m, hsub⟩ := h₂.exists_subset (h₁.finite n)
    exact (greenFin_mono hb hlf han hsub (h₁.finite n) (h₂.finite m)
      (h₁.isConnectedSubset n) (h₂.isConnectedSubset m)).trans
      (greenFin_le_greenLim hb hlf h₂ (hsub han))
  exact le_antisymm (hle hEx₁ hEx₂) (hle hEx₂ hEx₁)

/-- Whenever `HasEffectiveCapacity b Kseq a` holds along an exhaustion `Kseq`, the normalized
effective capacity `effectiveCap b Kseq a / vertexWeight b a` belongs to
`ValuationSubring.archimedean K`. -/
theorem effectiveCap_div_vertexWeight_mem_archimedean [TopologicalSpace K] [OrderTopology K]
    {b : V → V → K} (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b)
    {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) {a : V}
    (hCap : HasEffectiveCapacity b Kseq a) :
    effectiveCap b Kseq a / vertexWeight b a ∈ ValuationSubring.archimedean K := by
  obtain ⟨n₀, han₀⟩ := hEx.exists_mem a
  have hnn : 0 ≤ effectiveCap b Kseq a / vertexWeight b a :=
    div_nonneg (effectiveCap_nonneg hb hlf hCap) (vertexWeight_nonneg hb a)
  have hle1 : effectiveCap b Kseq a / vertexWeight b a ≤ 1 :=
    (div_le_div_of_nonneg_right (effectiveCap_le_capFin hb hlf hEx hCap han₀)
      (vertexWeight_nonneg hb a)).trans (capFin_div_vertexWeight_le_one hb hlf (Kseq n₀) a)
  exact ⟨1, by rw [abs_of_nonneg hnn, Nat.cast_one]; exact hle1⟩

/-- Effective-capacity formula for `greenLim`: when `HasEffectiveCapacity b Kseq a` holds,
`G(a) = (ρ(c(a) / b(a)))⁻¹` (with `(ENNReal.ofReal 0)⁻¹ = ⊤` in the null-capacity case). -/
theorem greenLim_eq_inv_realPart_effectiveCap [TopologicalSpace K] [OrderTopology K]
    [Nontrivial V] {b : V → V → K} (hg : IsOrderedFieldGraph b)
    {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq) {a : V}
    (hCap : HasEffectiveCapacity b Kseq a) :
    greenLim b Kseq a =
      (ENNReal.ofReal (realPart K ⟨effectiveCap b Kseq a / vertexWeight b a,
        effectiveCap_div_vertexWeight_mem_archimedean hg.isWeighted hg.isLocallyFinite
          hEx hCap⟩))⁻¹ := by
  have hb := hg.isWeighted
  have hlf := hg.isLocallyFinite
  have hba : 0 < vertexWeight b a := vertexWeight_pos hg a
  have htend_cap := tendsto_capFin_effectiveCap hCap
  have htend_div : Filter.Tendsto (fun n ↦ capFin b (Kseq n) a / vertexWeight b a) Filter.atTop
      (nhds (effectiveCap b Kseq a / vertexWeight b a)) := by
    rw [tendsto_order] at htend_cap ⊢
    refine ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
    · filter_upwards [htend_cap.1 (l * vertexWeight b a) ((lt_div_iff₀ hba).mp hl)] with n hn
      exact (lt_div_iff₀ hba).mpr hn
    · filter_upwards [htend_cap.2 (u * vertexWeight b a) ((div_lt_iff₀ hba).mp hu)] with n hn
      exact (div_lt_iff₀ hba).mpr hn
  let uSeq : ℕ → ValuationSubring.archimedean K := fun n ↦
    ⟨capFin b (Kseq n) a / vertexWeight b a,
      capFin_div_vertexWeight_mem_archimedean hb hlf (Kseq n) a⟩
  let uLim : ValuationSubring.archimedean K :=
    ⟨effectiveCap b Kseq a / vertexWeight b a,
      effectiveCap_div_vertexWeight_mem_archimedean hb hlf hEx hCap⟩
  have htend_rp : Filter.Tendsto (fun n ↦ realPart K (uSeq n)) Filter.atTop
      (nhds (realPart K uLim)) := tendsto_realPart htend_div
  have htend_inv : Filter.Tendsto (fun n ↦ (ENNReal.ofReal (realPart K (uSeq n)))⁻¹) Filter.atTop
      (nhds (ENNReal.ofReal (realPart K uLim))⁻¹) :=
    (continuous_inv.comp ENNReal.continuous_ofReal).tendsto _ |>.comp htend_rp
  have heq : (fun n ↦ (ENNReal.ofReal (realPart K (uSeq n)))⁻¹) =
      fun n ↦ greenFin b (Kseq n) a :=
    funext fun n ↦ (greenFin_eq_inv_ofReal hb hlf (Kseq n) a).symm
  rw [heq] at htend_inv
  exact tendsto_nhds_unique (tendsto_greenFin_greenLim hb hlf hEx a) htend_inv

end GreenLim

/-! ### Uniform local Harnack inequality and component-level finiteness invariance -/

section Harnack

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem exists_uniform_harnack_rat_of_adjStep {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset : Set V} {x y : V}
    (hadj : AdjStep (realTransMat b Kset) x y) :
    ∃ c : ℚ, 0 < c ∧ ∀ Lset : Set V, Lset.Finite → IsConnectedSubset b Lset → Kset ⊆ Lset →
      ∀ a ∈ Lset, (c : K) * dirichletSol b Lset a y ≤ dirichletSol b Lset a x := by
  rcases (adjStep_realTransMat_iff hb hlf).mp hadj with ⟨_, rfl⟩ | ⟨hxK, hp⟩
  · exact ⟨1, one_pos, fun _ _ _ _ _ _ ↦ by simp⟩
  · obtain ⟨q, hq_pos, hq_le⟩ := asympLe_iff.mp (asympEq_iff.mp hp).2
    rw [abs_one, abs_of_nonneg (normWeight_nonneg hb x y), mul_comm] at hq_le
    have hqK_pos : (0 : K) < (q : K) := by exact_mod_cast hq_pos
    have hq_inv_le : ((q⁻¹ : ℚ) : K) ≤ normWeight b x y := by
      push_cast; exact (inv_le_iff_one_le_mul₀ hqK_pos).mpr hq_le
    let c : ℚ := min q⁻¹ 1
    have hc_pos : 0 < c := lt_min (inv_pos.mpr hq_pos) one_pos
    have hc_le1 : (c : K) ≤ 1 := by exact_mod_cast min_le_right q⁻¹ 1
    have hc_le_p : (c : K) ≤ normWeight b x y :=
      (by exact_mod_cast min_le_left q⁻¹ 1 : (c : K) ≤ ((q⁻¹ : ℚ) : K)).trans hq_inv_le
    refine ⟨c, hc_pos, fun Lset hL hconnL hKL a haL ↦ ?_⟩
    have hxL : x ∈ Lset := hKL hxK
    have hvy_nn : 0 ≤ dirichletSol b Lset a y := dirichletSol_nonneg b Lset a y
    rcases eq_or_ne x a with hxa | hxa
    · rw [hxa, dirichletSol_self hb hlf hL hconnL haL]
      exact (mul_le_of_le_one_left hvy_nn hc_le1).trans (dirichletSol_le_one b Lset a y)
    · have hbx_ne : vertexWeight b x ≠ 0 := fun h0 ↦ by
        have hp0 : normWeight b x y = 0 := by simp [normWeight_def, h0]
        have hcK_pos : (0 : K) < (c : K) := by exact_mod_cast hc_pos
        linarith
      have hlap0 := dirichletSol_laplacian_eq_zero hb hlf hL hconnL haL hxL hxa
      rw [graphLaplacian_eq_sub_transOp hb hlf _ hbx_ne, sub_eq_zero, transOp_def] at hlap0
      have hfin : Function.HasFiniteSupport (fun z ↦ dirichletSol b Lset a z * normWeight b x z) :=
        (hasFiniteSupport_normWeight hb hlf x).subset fun z hz ↦ right_ne_zero_of_mul hz
      calc (c : K) * dirichletSol b Lset a y
          ≤ normWeight b x y * dirichletSol b Lset a y := mul_le_mul_of_nonneg_right hc_le_p hvy_nn
        _ = dirichletSol b Lset a y * normWeight b x y := mul_comm _ _
        _ ≤ dirichletSol b Lset a x := hlap0 ▸ single_le_finsum y hfin fun z ↦
            mul_nonneg (dirichletSol_nonneg b Lset a z) (normWeight_nonneg hb x z)

/-- Uniform rational local Harnack inequality: if `Reaches (realTransMat b Kset) x y`, there exists
a positive rational `c` independent of `Lset` and `a` such that
`(c : K) * dirichletSol b Lset a y ≤ dirichletSol b Lset a x` for every finite connected
`Lset ⊇ Kset` and every `a ∈ Lset`. -/
theorem exists_uniform_harnack_rat_of_reaches {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset : Set V} {x y : V}
    (hreach : Reaches (realTransMat b Kset) x y) :
    ∃ c : ℚ, 0 < c ∧ ∀ Lset : Set V, Lset.Finite → IsConnectedSubset b Lset → Kset ⊆ Lset →
      ∀ a ∈ Lset, (c : K) * dirichletSol b Lset a y ≤ dirichletSol b Lset a x := by
  rw [reaches_iff] at hreach
  induction hreach with
  | refl => exact ⟨1, one_pos, fun _ _ _ _ _ _ ↦ by simp⟩
  | @tail u w _ hadj ih =>
    obtain ⟨c₁, hc₁_pos, ih₁⟩ := ih
    obtain ⟨c₂, hc₂_pos, ih₂⟩ := exists_uniform_harnack_rat_of_adjStep hb hlf hadj
    refine ⟨c₁ * c₂, mul_pos hc₁_pos hc₂_pos, fun Lset hL hconnL hKL a haL ↦ ?_⟩
    have hc₁K_nn : (0 : K) ≤ (c₁ : K) := by exact_mod_cast hc₁_pos.le
    calc ((c₁ * c₂ : ℚ) : K) * dirichletSol b Lset a w
        = (c₁ : K) * ((c₂ : K) * dirichletSol b Lset a w) := by push_cast; ring
      _ ≤ (c₁ : K) * dirichletSol b Lset a u :=
          mul_le_mul_of_nonneg_left (ih₂ Lset hL hconnL hKL a haL) hc₁K_nn
      _ ≤ dirichletSol b Lset a x := ih₁ Lset hL hconnL hKL a haL

/-- Uniform two-sided rational Harnack bounds across all finite connected supersets `Lset ⊇ Kset`
when `Communicates (realTransMat b Kset) x y`. -/
theorem exists_uniform_harnack_rat_of_communicates {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset : Set V} {x y : V}
    (hcomm : Communicates (realTransMat b Kset) x y) :
    ∃ c₁ c₂ : ℚ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ Lset : Set V, Lset.Finite → IsConnectedSubset b Lset → Kset ⊆ Lset → ∀ a ∈ Lset,
        (c₁ : K) * dirichletSol b Lset a y ≤ dirichletSol b Lset a x ∧
          dirichletSol b Lset a x ≤ (c₂ : K) * dirichletSol b Lset a y := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_uniform_harnack_rat_of_reaches hb hlf (communicates_iff.mp hcomm).1
  obtain ⟨q₂, hq₂, h₂⟩ := exists_uniform_harnack_rat_of_reaches hb hlf (communicates_iff.mp hcomm).2
  refine ⟨c₁, q₂⁻¹, hc₁, inv_pos.mpr hq₂, fun Lset hL hconnL hKL a haL ↦
    ⟨h₁ Lset hL hconnL hKL a haL, ?_⟩⟩
  have hq₂K_pos : (0 : K) < (q₂ : K) := by exact_mod_cast hq₂
  have hmul := mul_le_mul_of_nonneg_left (h₂ Lset hL hconnL hKL a haL) (inv_nonneg.mpr hq₂K_pos.le)
  push_cast; rwa [inv_mul_cancel_left₀ hq₂K_pos.ne'] at hmul

/-- Local Harnack inequality on a finite connected subset `Kset`: if
`Reaches (realTransMat b Kset) x y`, then `dirichletSol b Kset a y ≲ dirichletSol b Kset a x`. -/
theorem asympLe_dirichletSol_of_reaches {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset) {x y : V}
    (hreach : Reaches (realTransMat b Kset) x y) :
    AsympLe (dirichletSol b Kset a y) (dirichletSol b Kset a x) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_uniform_harnack_rat_of_reaches hb hlf hreach
  have hcK_pos : (0 : K) < (c : K) := by exact_mod_cast hc_pos
  refine asympLe_iff.mpr ⟨c⁻¹, inv_pos.mpr hc_pos, ?_⟩
  rw [abs_of_nonneg (dirichletSol_nonneg b Kset a y),
    abs_of_nonneg (dirichletSol_nonneg b Kset a x)]
  have hmul := mul_le_mul_of_nonneg_left (hc Kset hK hconn Set.Subset.rfl a ha)
    (inv_nonneg.mpr hcK_pos.le)
  push_cast; rwa [inv_mul_cancel_left₀ hcK_pos.ne'] at hmul

/-- Two-sided local Harnack equivalence: if `Communicates (realTransMat b Kset) x y`, then
`dirichletSol b Kset a x ≃ dirichletSol b Kset a y`. -/
theorem asympEq_dirichletSol_of_communicates {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset) {x y : V}
    (hcomm : Communicates (realTransMat b Kset) x y) :
    AsympEq (dirichletSol b Kset a x) (dirichletSol b Kset a y) :=
  asympEq_iff.mpr
    ⟨asympLe_dirichletSol_of_reaches hb hlf hK hconn ha (communicates_iff.mp hcomm).2,
     asympLe_dirichletSol_of_reaches hb hlf hK hconn ha (communicates_iff.mp hcomm).1⟩

/-- Finiteness of `greenFin` is invariant across communicating vertices inside a finite connected
subset `Kset`. -/
theorem greenFin_lt_top_iff_of_communicates {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {x y : V} (hx : x ∈ Kset) (hy : y ∈ Kset)
    (hcomm : Communicates (realTransMat b Kset) x y) :
    greenFin b Kset x < ⊤ ↔ greenFin b Kset y < ⊤ := by
  have hb := hg.isWeighted; have hlf := hg.isLocallyFinite
  have hvxy_pos : 0 < dirichletSol b Kset x y := dirichletSol_pos hb hlf hK hconn hx hy
  have hvxy_eq1 : AsympEq (dirichletSol b Kset x y) 1 := by
    have h := (asympEq_dirichletSol_of_communicates hb hlf hK hconn hx hcomm).symm
    rwa [dirichletSol_self hb hlf hK hconn hx] at h
  have hvyx_eq1 : AsympEq (dirichletSol b Kset y x) 1 := by
    have h := (asympEq_dirichletSol_of_communicates hb hlf hK hconn hy hcomm.symm).symm
    rwa [dirichletSol_self hb hlf hK hconn hy] at h
  have hcap_y : capFin b Kset y =
      (dirichletSol b Kset y x / dirichletSol b Kset x y) * capFin b Kset x := by
    apply mul_left_cancel₀ hvxy_pos.ne'
    rw [dirichletSol_mul_capFin_comm hb hlf hK hconn hx hy]; field_simp [hvxy_pos.ne']
  have hcap_eq : AsympEq (capFin b Kset x) (capFin b Kset y) := by
    rw [hcap_y]; simpa using ((hvyx_eq1.div hvxy_eq1).mul (.refl (capFin b Kset x))).symm
  have hdiv_eq := hcap_eq.div (asympEq_vertexWeight_of_communicates_realTransMat hb hlf hcomm)
  rw [greenFin_lt_top_iff_asympEq_one hb hlf, greenFin_lt_top_iff_asympEq_one hb hlf]
  exact ⟨hdiv_eq.symm.trans, hdiv_eq.trans⟩

/-- Infiniteness of `greenFin` is invariant across communicating vertices inside a finite connected
subset `Kset`. -/
theorem greenFin_eq_top_iff_of_communicates {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {x y : V} (hx : x ∈ Kset) (hy : y ∈ Kset)
    (hcomm : Communicates (realTransMat b Kset) x y) :
    greenFin b Kset x = ⊤ ↔ greenFin b Kset y = ⊤ := by
  simp_rw [← not_lt_top_iff]
  exact not_congr (greenFin_lt_top_iff_of_communicates hg hK hconn hx hy hcomm)

/-- Strongly-connected-component form of finiteness invariance for `greenFin` on a finite connected
subset `Kset`. -/
theorem greenFin_lt_top_iff_of_stronglyConnectedComponent {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {x y : V}
    (hSCC : ∃ C, IsStronglyConnectedComponent b Kset C ∧ x ∈ C ∧ y ∈ C) :
    greenFin b Kset x < ⊤ ↔ greenFin b Kset y < ⊤ := by
  rcases hSCC with ⟨C, hC, hxC, hyC⟩
  obtain ⟨hirr, hsub⟩ := (isStronglyConnectedComponent_iff_isIrreducibleClass_and_subset
    hg.isWeighted hg.isLocallyFinite).mp hC
  exact greenFin_lt_top_iff_of_communicates hg hK hconn (hsub hxC) (hsub hyC)
    (hirr.communicates hxC hyC)

/-- Strongly-connected-component form of infiniteness invariance for `greenFin` on a finite
connected subset `Kset`. -/
theorem greenFin_eq_top_iff_of_stronglyConnectedComponent {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kset : Set V} (hK : Kset.Finite)
    (hconn : IsConnectedSubset b Kset) {x y : V}
    (hSCC : ∃ C, IsStronglyConnectedComponent b Kset C ∧ x ∈ C ∧ y ∈ C) :
    greenFin b Kset x = ⊤ ↔ greenFin b Kset y = ⊤ := by
  simp_rw [← not_lt_top_iff]
  exact not_congr (greenFin_lt_top_iff_of_stronglyConnectedComponent hg hK hconn hSCC)

private theorem greenLim_lt_top_of_communicates [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq)
    {x y : V} (hcomm : Communicates (realTransMat b Set.univ) x y)
    (hy_lt : greenLim b Kseq y < ⊤) :
    greenLim b Kseq x < ⊤ := by
  have hb := hg.isWeighted; have hlf := hg.isLocallyFinite
  obtain ⟨hbxy, m, γ, hγ0, hγlast, hpath, hedge⟩ :=
    (communicates_realTransMat_iff_exists_graphPath hb hlf (Set.mem_univ x) (Set.mem_univ y)).mp
      hcomm
  obtain ⟨n₀, hsub₀⟩ := hEx.exists_subset (Set.finite_range γ)
  have hx0 : x ∈ Kseq n₀ := hsub₀ ⟨0, hγ0⟩
  have hy0 : y ∈ Kseq n₀ := hsub₀ ⟨Fin.last m, hγlast⟩
  have hcomm0 : Communicates (realTransMat b (Kseq n₀)) x y :=
    (communicates_realTransMat_iff_exists_graphPath hb hlf hx0 hy0).mpr
      ⟨hbxy, m, γ, hγ0, hγlast, isGraphPath_iff.mpr ⟨fun i ↦ hsub₀ ⟨i, rfl⟩, hpath.adj⟩, hedge⟩
  obtain ⟨c, hc_pos, hc⟩ :=
    exists_uniform_harnack_rat_of_reaches hb hlf (communicates_iff.mp hcomm0).2
  obtain ⟨q, hq_pos, hq⟩ := asympLe_iff.mp (asympEq_iff.mp hbxy).1
  rw [abs_of_pos (vertexWeight_pos hg x), abs_of_pos (vertexWeight_pos hg y)] at hq
  let r : ℚ := c / q
  have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast div_pos hc_pos hq_pos
  have hconst_ne0 : ENNReal.ofReal (r : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr hrR_pos).ne'
  have hconst_lt_top : (ENNReal.ofReal (r : ℝ))⁻¹ < ⊤ :=
    ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hrR_pos)
  have hbound : ∀ n ≥ n₀,
      greenFin b (Kseq n) x ≤ (ENNReal.ofReal (r : ℝ))⁻¹ * greenLim b Kseq y := fun n hn ↦ by
    have hxn : x ∈ Kseq n := hEx.monotone hn hx0
    have hyn : y ∈ Kseq n := hEx.monotone hn hy0
    have hc_xy : (c : K) ≤ dirichletSol b (Kseq n) x y := by
      simpa [dirichletSol_self hb hlf (hEx.finite n) (hEx.isConnectedSubset n) hxn] using
        hc (Kseq n) (hEx.finite n) (hEx.isConnectedSubset n) (hEx.monotone hn) x hxn
    have hcap_le : (c : K) * capFin b (Kseq n) y ≤ capFin b (Kseq n) x := by
      calc (c : K) * capFin b (Kseq n) y
          ≤ dirichletSol b (Kseq n) x y * capFin b (Kseq n) y :=
            mul_le_mul_of_nonneg_right hc_xy (capFin_nonneg hb hlf (Kseq n) y)
        _ = dirichletSol b (Kseq n) y x * capFin b (Kseq n) x :=
            dirichletSol_mul_capFin_comm hb hlf (hEx.finite n) (hEx.isConnectedSubset n) hxn hyn
        _ ≤ capFin b (Kseq n) x :=
            mul_le_of_le_one_left (capFin_nonneg hb hlf (Kseq n) x)
              (dirichletSol_le_one b (Kseq n) y x)
    have hbx_pos := vertexWeight_pos hg x; have hby_pos := vertexWeight_pos hg y
    have hcK_pos : (0 : K) < (c : K) := by exact_mod_cast hc_pos
    have hqK_pos : (0 : K) < (q : K) := by exact_mod_cast hq_pos
    have hdiv_le : (r : K) * (capFin b (Kseq n) y / vertexWeight b y) ≤
        capFin b (Kseq n) x / vertexWeight b x := by
      have h1 : (c : K) * capFin b (Kseq n) y * vertexWeight b x ≤
          capFin b (Kseq n) x * ((q : K) * vertexWeight b y) :=
        mul_le_mul hcap_le hq hbx_pos.le (capFin_nonneg hb hlf (Kseq n) x)
      calc (r : K) * (capFin b (Kseq n) y / vertexWeight b y)
          = (c : K) * capFin b (Kseq n) y / ((q : K) * vertexWeight b y) := by
            dsimp [r]; push_cast; ring
        _ ≤ capFin b (Kseq n) x / vertexWeight b x :=
            (div_le_div_iff₀ (mul_pos hqK_pos hby_pos) hbx_pos).mpr h1
    let ux : ValuationSubring.archimedean K :=
      ⟨capFin b (Kseq n) x / vertexWeight b x,
        capFin_div_vertexWeight_mem_archimedean hb hlf (Kseq n) x⟩
    let uy : ValuationSubring.archimedean K :=
      ⟨capFin b (Kseq n) y / vertexWeight b y,
        capFin_div_vertexWeight_mem_archimedean hb hlf (Kseq n) y⟩
    have hrp_le : (r : ℝ) * realPart K uy ≤ realPart K ux := by
      have hm := realPart_mono (k₁ := (r : ValuationSubring.archimedean K) * uy) (k₂ := ux) hdiv_le
      rwa [realPart_mul, realPart_ratCast] at hm
    have hof_le : ENNReal.ofReal (r : ℝ) * ENNReal.ofReal (realPart K uy) ≤
        ENNReal.ofReal (realPart K ux) := by
      rw [← ENNReal.ofReal_mul hrR_pos.le]; exact ENNReal.ofReal_le_ofReal hrp_le
    have hmul_inv : (ENNReal.ofReal (realPart K ux))⁻¹ ≤
        (ENNReal.ofReal (r : ℝ))⁻¹ * (ENNReal.ofReal (realPart K uy))⁻¹ := by
      have hrp_le' := ENNReal.inv_le_inv.mpr hof_le
      rwa [ENNReal.mul_inv (Or.inl hconst_ne0) (Or.inl ENNReal.ofReal_ne_top)] at hrp_le'
    rw [← greenFin_eq_inv_ofReal hb hlf (Kseq n) x, ← greenFin_eq_inv_ofReal hb hlf (Kseq n) y]
      at hmul_inv
    exact hmul_inv.trans (by gcongr; exact greenFin_le_greenLim hb hlf hEx hyn)
  have hlim_le : greenLim b Kseq x ≤ (ENNReal.ofReal (r : ℝ))⁻¹ * greenLim b Kseq y :=
    le_of_tendsto (tendsto_greenFin_greenLim hb hlf hEx x)
      (Filter.eventually_atTop.mpr ⟨n₀, hbound⟩)
  exact hlim_le.trans_lt (ENNReal.mul_lt_top hconst_lt_top hy_lt)

/-- Finiteness of `greenLim` is invariant across communicating vertices under
`realTransMat b Set.univ`. -/
theorem greenLim_lt_top_iff_of_communicates [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq)
    {x y : V} (hcomm : Communicates (realTransMat b Set.univ) x y) :
    greenLim b Kseq x < ⊤ ↔ greenLim b Kseq y < ⊤ :=
  ⟨greenLim_lt_top_of_communicates hg hEx hcomm.symm,
   greenLim_lt_top_of_communicates hg hEx hcomm⟩

/-- Infiniteness of `greenLim` is invariant across communicating vertices under
`realTransMat b Set.univ`. -/
theorem greenLim_eq_top_iff_of_communicates [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq)
    {x y : V} (hcomm : Communicates (realTransMat b Set.univ) x y) :
    greenLim b Kseq x = ⊤ ↔ greenLim b Kseq y = ⊤ := by
  simp_rw [← not_lt_top_iff]
  exact not_congr (greenLim_lt_top_iff_of_communicates hg hEx hcomm)

/-- Strongly-connected-component form of finiteness invariance for `greenLim`. -/
theorem greenLim_lt_top_iff_of_stronglyConnectedComponent [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq)
    {x y : V} (hSCC : ∃ C, IsStronglyConnectedComponent b Set.univ C ∧ x ∈ C ∧ y ∈ C) :
    greenLim b Kseq x < ⊤ ↔ greenLim b Kseq y < ⊤ := by
  rcases hSCC with ⟨C, hC, hxC, hyC⟩
  obtain ⟨hirr, _⟩ := (isStronglyConnectedComponent_iff_isIrreducibleClass_and_subset
    hg.isWeighted hg.isLocallyFinite).mp hC
  exact greenLim_lt_top_iff_of_communicates hg hEx (hirr.communicates hxC hyC)

/-- Strongly-connected-component form of infiniteness invariance for `greenLim`. -/
theorem greenLim_eq_top_iff_of_stronglyConnectedComponent [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) {Kseq : ℕ → Set V} (hEx : IsExhaustion b Kseq)
    {x y : V} (hSCC : ∃ C, IsStronglyConnectedComponent b Set.univ C ∧ x ∈ C ∧ y ∈ C) :
    greenLim b Kseq x = ⊤ ↔ greenLim b Kseq y = ⊤ := by
  simp_rw [← not_lt_top_iff]
  exact not_congr (greenLim_lt_top_iff_of_stronglyConnectedComponent hg hEx hSCC)

/-! ### Constancy of `realPart (dirichletSol ...)` on infinitely heavier irreducible classes -/

private theorem realPart_dirichletSol_eq_of_adjStep_of_asympLt {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b) {Kset : Set V}
    (hK : Kset.Finite) (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset)
    {U : Set V} {x₁ x₂ : V} (hadj : AdjStep (realTransMat b U) x₁ x₂)
    (hba : AsympLt (vertexWeight b a) (vertexWeight b x₁)) :
    realPart K ⟨dirichletSol b Kset a x₁, dirichletSol_mem_archimedean b Kset a x₁⟩ =
      realPart K ⟨dirichletSol b Kset a x₂, dirichletSol_mem_archimedean b Kset a x₂⟩ := by
  rcases eq_or_ne x₁ x₂ with rfl | hne
  · rfl
  · rcases (adjStep_realTransMat_iff hb hlf).mp hadj with ⟨_, heq⟩ | ⟨_, hp⟩
    · exact (hne heq).elim
    · rw [normWeight_def, asympEq_div_one_iff hba.ne_zero_right] at hp
      have hb_edge : AsympLt (vertexWeight b a) (b x₁ x₂) := hba.trans_asympLe (asympEq_iff.mp hp).2
      by_contra hdiff
      let δ : ValuationSubring.archimedean K :=
        ⟨dirichletSol b Kset a x₁, dirichletSol_mem_archimedean b Kset a x₁⟩ -
          ⟨dirichletSol b Kset a x₂, dirichletSol_mem_archimedean b Kset a x₂⟩
      have hrp_sq_pos : 0 < realPart K (δ * δ) := by
        rw [realPart_mul, realPart_sub]; exact mul_self_pos.mpr (sub_ne_zero.mpr hdiff)
      have hδ_coe : ((δ * δ : ValuationSubring.archimedean K) : K) =
          (dirichletSol b Kset a x₁ - dirichletSol b Kset a x₂) ^ 2 := by
        dsimp [δ]; ring
      have hsq_eq1 : AsympEq ((dirichletSol b Kset a x₁ - dirichletSol b Kset a x₂) ^ 2) 1 := by
        rw [← hδ_coe]
        exact (realPart_pos_iff_asympEq_one (k := δ * δ) (hδ_coe ▸ sq_nonneg _)).mp hrp_sq_pos
      have hedge_sq : AsympEq (b x₁ x₂ * (dirichletSol b Kset a x₁ - dirichletSol b Kset a x₂) ^ 2)
          (b x₁ x₂) := by simpa using (AsympEq.refl (b x₁ x₂)).mul hsq_eq1
      have hcap_le_ba : capFin b Kset a ≤ vertexWeight b a := by
        rcases eq_or_ne (vertexWeight b a) 0 with hba0 | hba_ne
        · simp [capFin_def, hba0]
        · exact (div_le_one ((vertexWeight_nonneg hb a).lt_of_ne' hba_ne)).mp
            (capFin_div_vertexWeight_le_one hb hlf Kset a)
      have hterm_le : b x₁ x₂ * (dirichletSol b Kset a x₁ - dirichletSol b Kset a x₂) ^ 2 ≤
          vertexWeight b a :=
        (mul_sq_sub_le_energyForm hb hlf (hasFiniteSupport_dirichletSol b Kset a) x₁ x₂).trans
          ((capFin_eq_energyForm hb hlf hK hconn ha).symm.trans_le hcap_le_ba)
      exact not_asympLe_of_asympLt hb_edge ((asympEq_iff.mp hedge_sq).2.trans
        (asympLe_iff.mpr ⟨1, one_pos, by
          rw [Rat.cast_one, one_mul,
            abs_of_nonneg (mul_nonneg (hb.nonneg x₁ x₂) (sq_nonneg _)),
            abs_of_nonneg (vertexWeight_nonneg hb a)]
          exact hterm_le⟩))

/-- If `AsympLt (vertexWeight b a) (vertexWeight b x)`, then `realPart K` of the punctured Dirichlet
solution `dirichletSol b Kset a` is constant on `irreducibleClass (realTransMat b U) x`. -/
theorem realPart_dirichletSol_eq_of_communicates_of_asympLt {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b) {Kset : Set V}
    (hK : Kset.Finite) (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset)
    {U : Set V} {x y : V} (hba : AsympLt (vertexWeight b a) (vertexWeight b x))
    (hy : y ∈ irreducibleClass (realTransMat b U) x) :
    realPart K ⟨dirichletSol b Kset a y, dirichletSol_mem_archimedean b Kset a y⟩ =
      realPart K ⟨dirichletSol b Kset a x, dirichletSol_mem_archimedean b Kset a x⟩ := by
  have hcomm : Communicates (realTransMat b U) x y := mem_irreducibleClass_iff.mp hy
  obtain ⟨n, γ, hγ0, hγlast, hdir⟩ :=
    reaches_iff_exists_directedPath.mp (communicates_iff.mp hcomm).1
  have hprefix : ∀ k : Fin (n + 1), Reaches (realTransMat b U) x (γ k) := fun k ↦ by
    induction k using Fin.induction with
    | zero => simp [hγ0]
    | succ i ih => exact ih.trans (AdjStep.reaches (isDirectedPath_iff.mp hdir i))
  have hconst : ∀ k : Fin (n + 1),
      realPart K ⟨dirichletSol b Kset a (γ k), dirichletSol_mem_archimedean b Kset a (γ k)⟩ =
        realPart K ⟨dirichletSol b Kset a x, dirichletSol_mem_archimedean b Kset a x⟩ := by
    intro k; induction k using Fin.induction with
    | zero => simp [hγ0]
    | succ i ih =>
      have hba_i : AsympLt (vertexWeight b a) (vertexWeight b (γ i.castSucc)) :=
        hba.trans_asympLe
          (asympLe_vertexWeight_of_reaches_realTransMat hb hlf (hprefix i.castSucc))
      exact (realPart_dirichletSol_eq_of_adjStep_of_asympLt hb hlf hK hconn ha
        (isDirectedPath_iff.mp hdir i) hba_i).symm.trans ih
  simpa [hγlast] using hconst (Fin.last n)

/-- Full-graph specialization (`U = Set.univ`) of
`realPart_dirichletSol_eq_of_communicates_of_asympLt`. -/
theorem realPart_dirichletSol_eq_of_communicates_univ_of_asympLt {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b) {Kset : Set V}
    (hK : Kset.Finite) (hconn : IsConnectedSubset b Kset) {a : V} (ha : a ∈ Kset)
    {x y : V} (hba : AsympLt (vertexWeight b a) (vertexWeight b x))
    (hy : y ∈ irreducibleClass (realTransMat b Set.univ) x) :
    realPart K ⟨dirichletSol b Kset a y, dirichletSol_mem_archimedean b Kset a y⟩ =
      realPart K ⟨dirichletSol b Kset a x, dirichletSol_mem_archimedean b Kset a x⟩ :=
  realPart_dirichletSol_eq_of_communicates_of_asympLt hb hlf hK hconn ha hba hy

end Harnack

end Papers.arxiv_2406_17344

end
