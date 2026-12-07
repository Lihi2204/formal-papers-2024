module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan He, Honglin Wen, Yufan Zhang, Yize
   Chen, Danny H. K. Tsang, "Efficient Unit Commitment Constraint Screening under Uncertainty",
   arXiv:2408.05185 (v1), https://arxiv.org/abs/2408.05185v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05185.MultiAreaModel
public import Papers.arxiv_2408_05185.ParametricMplp

import Mathlib.Tactic.FinCases

/-!
# Multi-Area Screening MPLP Formulations and Two-Area Benchmark Witnesses

This module constructs the explicit right-hand-side multi-parametric linear program
($\mathrm{MPLP}$) matrix encodings for area-decomposed intra-area line-flow screening from Section
4.2 of `arXiv:2408.05185v1` ("Efficient Unit Commitment Constraint Screening under Uncertainty" by
Xuan He, Honglin Wen, Yufan Zhang, Yize Chen, and Danny H. K. Tsang), derives unconditional primal
optimal attainment from feasibility via Kirchhoff nodal balance, proves piecewise affinity with
respect to both effective nodal load `lEffg = lHatg - sg` and tie-line scheduling `sg`, and
verifies joint non-vacuity on a non-degenerate two-area, four-bus benchmark grid:

1. **Area `g` RHS MPLP matrix assembly**:
   - `AreaRowIdx`, `areaRowEquiv`, `areaRowF`, `areaScreeningMplpF`, `intraFlowCoeff`,
     `nodalOutflowCoeff`, `refBusCoeff`, `areaRowA`, `areaRowB`, `areaScreeningMplpCost`,
     `areaScreeningMplpA`, `areaScreeningMplpB`.
2. **Feasibility, objective bridge, and piecewise affinity**:
   - `mem_mplpFeasible_areaScreening_iff`, `mem_mplpFeasible_areaScreening_sub_iff`,
     `areaScreeningObj_eq`, `areaScreeningSet`, `areaScreeningMinFlow`, `areaScreeningMaxFlow`,
     `exists_mplpOptSet_nonempty_areaScreening`, `areaScreening_mplp_piecewiseAffine`, and
     `areaScreening_tieSchedule_piecewiseAffine`.
3. **Two-area benchmark grid and joint witnesses**:
   - `twoAreaBusVec`, `twoAreaLineVec`, `twoAreaGrid`, `twoAreaForecast`, `twoAreaWitness`, and
     `twoArea_screening_mplp_witness`.

## Source correspondence

- `arxiv_ver.tex`: Section 4.2 area screening MPLP
  (Eq. `(20)` and Eq. `(21)`), together with tie-line
  scheduling parameterization (lines 399–403) and Figure 5 (`uc_de.jpg`).

## Formalization Notes

- Matches `MultiAreaModel.lean` on area-indexed commitments in `arxiv_ver.tex` Eq. `(20b)` and
  explicit inter-area tie lines omitted in Eqs. `(18)`–`(20)`.
-/

public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2408_05185

namespace MultiAreaPowerGrid

section AreaScreeningMplp

/-- Row index type for Area `g`'s RHS MPLP screening model. -/
abbrev AreaRowIdx (Ng Mg : ℕ) :=
  ((Fin Ng ⊕ Fin Ng) ⊕ (Fin Ng ⊕ Fin Ng)) ⊕
    ((Fin Ng ⊕ Fin Ng) ⊕ (Fin 1 ⊕ Fin 1) ⊕ (Fin Mg ⊕ Fin Mg))

/-- Row equivalence for Area `g`'s RHS MPLP screening model. -/
def areaRowEquiv (Ng Mg : ℕ) :
    AreaRowIdx Ng Mg ≃ Fin (((Ng + Ng) + (Ng + Ng)) + ((Ng + Ng) + ((1 + 1) + (Mg + Mg)))) :=
  sumFinEquiv (sumFinEquiv (pairFinEquiv Ng Ng) (pairFinEquiv Ng Ng))
    (sumFinEquiv (pairFinEquiv Ng Ng) (sumFinEquiv (pairFinEquiv 1 1) (pairFinEquiv Mg Mg)))

/-- Parameter coupling entries for Area `g`'s RHS MPLP screening model. -/
def areaRowF {numAreas : ℕ} {numBuses numIntraLines : Fin numAreas → ℕ} (g : Fin numAreas) :
    AreaRowIdx (numBuses g) (numIntraLines g) → Fin (numBuses g) → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl (Sum.inl i)) => kdelta i 1
  | Sum.inr (Sum.inl (Sum.inr i)) => kdelta i (-1)
  | Sum.inr (Sum.inr _) => 0

/-- Parameter coupling matrix `F` for Area `g`'s RHS MPLP screening model in effective load
`lEffg = lHatg - sg`. -/
def areaScreeningMplpF {numAreas : ℕ} {numBuses numIntraLines : Fin numAreas → ℕ}
    (g : Fin numAreas) :
    Matrix
      (Fin (((numBuses g + numBuses g) + (numBuses g + numBuses g)) +
        ((numBuses g + numBuses g) + ((1 + 1) + (numIntraLines g + numIntraLines g)))))
      (Fin (numBuses g)) ℝ :=
  mkMat (areaRowEquiv (numBuses g) (numIntraLines g)) (Equiv.refl (Fin (numBuses g)))
    (areaRowF g)

variable {numAreas : ℕ} {numBuses numIntraLines : Fin numAreas → ℕ} {numTieLines : ℕ}
variable (G : MultiAreaPowerGrid numAreas numBuses numIntraLines numTieLines)

/-- Linear coefficient of bus voltage angle `k` in intra-area line flow `intraLineFlow g δg e`. -/
noncomputable def intraFlowCoeff (g : Fin numAreas) (e : Fin (numIntraLines g))
    (k : Fin (numBuses g)) : ℝ :=
  ((if G.fromBus g e = k then (1 : ℝ) else 0) -
   (if G.toBus g e = k then 1 else 0)) / G.reactance g e

private lemma sum_intraFlowCoeff_mul (g : Fin numAreas) (e : Fin (numIntraLines g))
    (δg : Fin (numBuses g) → ℝ) :
    (∑ k : Fin (numBuses g), G.intraFlowCoeff g e k * δg k) = G.intraLineFlow g δg e := by
  simp only [intraFlowCoeff, div_mul_eq_mul_div, sub_mul, one_mul, zero_mul, ite_mul,
    sub_div, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, intraLineFlow_apply]

/-- Linear coefficient of bus voltage angle `k` in nodal outflow `intraNodalOutflow g δg i`. -/
noncomputable def nodalOutflowCoeff (g : Fin numAreas) (i k : Fin (numBuses g)) : ℝ :=
  ∑ e : Fin (numIntraLines g),
    ((if G.fromBus g e = i then 1 else 0) - (if G.toBus g e = i then 1 else 0)) *
      G.intraFlowCoeff g e k

private lemma sum_nodalOutflowCoeff_mul (g : Fin numAreas) (i : Fin (numBuses g))
    (δg : Fin (numBuses g) → ℝ) :
    (∑ k : Fin (numBuses g), G.nodalOutflowCoeff g i k * δg k) = G.intraNodalOutflow g δg i := by
  simp only [nodalOutflowCoeff, Finset.sum_mul]
  rw [Finset.sum_comm, intraNodalOutflow_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hfac :
      (∑ k : Fin (numBuses g),
        ((if G.fromBus g e = i then (1 : ℝ) else 0) - (if G.toBus g e = i then 1 else 0)) *
          G.intraFlowCoeff g e k * δg k) =
      ((if G.fromBus g e = i then (1 : ℝ) else 0) - (if G.toBus g e = i then 1 else 0)) *
        ∑ k : Fin (numBuses g), G.intraFlowCoeff g e k * δg k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hfac, G.sum_intraFlowCoeff_mul]
  split_ifs <;> ring

/-- Reference-bus voltage-angle indicator coefficient in Area `g`. -/
def refBusCoeff (g : Fin numAreas) (k : Fin (numBuses g)) : ℝ :=
  if h : g = G.refArea then
    if k = Fin.cast (congrArg numBuses h.symm) G.refBus then 1 else 0
  else 0

private lemma sum_refBusCoeff_mul (g : Fin numAreas) (δg : Fin (numBuses g) → ℝ) :
    (∑ k : Fin (numBuses g), G.refBusCoeff g k * δg k) =
      if h : g = G.refArea then δg (Fin.cast (congrArg numBuses h.symm) G.refBus) else 0 := by
  by_cases h : g = G.refArea <;> simp [refBusCoeff, h]

private lemma intra_box_iff (g : Fin numAreas) (e : Fin (numIntraLines g))
    (δg : Fin (numBuses g) → ℝ) :
    ((∀ e', (∑ k, (if e' = e then (0 : ℝ) else -G.intraFlowCoeff g e' k) * δg k) ≤
        if e' = e then 0 else G.intraFlowLimit g e') ∧
      ∀ e', (∑ k, (if e' = e then (0 : ℝ) else G.intraFlowCoeff g e' k) * δg k) ≤
        if e' = e then 0 else G.intraFlowLimit g e') ↔
      ∀ e' ≠ e, -G.intraFlowLimit g e' ≤ G.intraLineFlow g δg e' ∧
        G.intraLineFlow g δg e' ≤ G.intraFlowLimit g e' := by
  refine ⟨fun ⟨hlo, hhi⟩ e' he' ↦ ?_, fun h ↦ ⟨fun e' ↦ ?_, fun e' ↦ ?_⟩⟩
  · have h1 := hlo e'
    have h2 := hhi e'
    simp only [he', ↓reduceIte, neg_mul, Finset.sum_neg_distrib, G.sum_intraFlowCoeff_mul] at h1 h2
    exact ⟨by linarith, h2⟩
  · by_cases he' : e' = e
    · simp [he']
    · simp only [he', ↓reduceIte, neg_mul, Finset.sum_neg_distrib, G.sum_intraFlowCoeff_mul]
      linarith [(h e' he').1]
  · by_cases he' : e' = e
    · simp [he']
    · simp only [he', ↓reduceIte, G.sum_intraFlowCoeff_mul]
      exact (h e' he').2

/-- Constraint matrix entries for Area `g`'s RHS MPLP screening model. -/
noncomputable def areaRowA (g : Fin numAreas) (e : Fin (numIntraLines g)) :
    AreaRowIdx (numBuses g) (numIntraLines g) →
      (Fin (numBuses g) ⊕ Fin (numBuses g)) ⊕ Fin (numBuses g) → ℝ
  | Sum.inl (Sum.inl (Sum.inl i)) => Sum.elim (Sum.elim (kdelta i (-1)) 0) 0
  | Sum.inl (Sum.inl (Sum.inr i)) => Sum.elim (Sum.elim (kdelta i 1) 0) 0
  | Sum.inl (Sum.inr (Sum.inl i)) =>
      Sum.elim (Sum.elim (kdelta i (G.genMin g i)) (kdelta i (-1))) 0
  | Sum.inl (Sum.inr (Sum.inr i)) =>
      Sum.elim (Sum.elim (kdelta i (-G.genMax g i)) (kdelta i 1)) 0
  | Sum.inr (Sum.inl (Sum.inl i)) => Sum.elim (Sum.elim 0 (kdelta i 1)) (G.nodalOutflowCoeff g i)
  | Sum.inr (Sum.inl (Sum.inr i)) =>
      Sum.elim (Sum.elim 0 (kdelta i (-1))) (-G.nodalOutflowCoeff g i)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl _))) => Sum.elim 0 (G.refBusCoeff g)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr _))) => Sum.elim 0 (-G.refBusCoeff g)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl e'))) =>
      Sum.elim 0 (fun k ↦ if e' = e then 0 else -G.intraFlowCoeff g e' k)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr e'))) =>
      Sum.elim 0 (fun k ↦ if e' = e then 0 else G.intraFlowCoeff g e' k)

/-- Constant RHS entries for Area `g`'s RHS MPLP screening model. -/
def areaRowB (g : Fin numAreas) (e : Fin (numIntraLines g)) :
    AreaRowIdx (numBuses g) (numIntraLines g) → ℝ
  | Sum.inl (Sum.inl (Sum.inl _)) => 0
  | Sum.inl (Sum.inl (Sum.inr _)) => 1
  | Sum.inl (Sum.inr _) => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl e'))) => if e' = e then 0 else G.intraFlowLimit g e'
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr e'))) => if e' = e then 0 else G.intraFlowLimit g e'

/-- Cost vector for Area `g`'s RHS MPLP screening model on intra-area line `e` in `(ug, xg, δg)`. -/
noncomputable def areaScreeningMplpCost (g : Fin numAreas) (e : Fin (numIntraLines g)) (sgn : ℝ) :
    Fin (numBuses g + numBuses g + numBuses g) → ℝ :=
  Sum.elim (fun _ ↦ (0 : ℝ)) (fun k ↦ sgn * G.intraFlowCoeff g e k) ∘
    (col3Equiv (numBuses g)).symm

/-- Constraint matrix `A` for Area `g`'s RHS MPLP screening model. -/
noncomputable def areaScreeningMplpA (g : Fin numAreas) (e : Fin (numIntraLines g)) :
    Matrix
      (Fin (((numBuses g + numBuses g) + (numBuses g + numBuses g)) +
        ((numBuses g + numBuses g) + ((1 + 1) + (numIntraLines g + numIntraLines g)))))
      (Fin (numBuses g + numBuses g + numBuses g)) ℝ :=
  mkMat (areaRowEquiv (numBuses g) (numIntraLines g)) (col3Equiv (numBuses g)) (G.areaRowA g e)

/-- Constant right-hand-side vector `b` for Area `g`'s RHS MPLP screening model. -/
def areaScreeningMplpB (g : Fin numAreas) (e : Fin (numIntraLines g)) :
    Fin (((numBuses g + numBuses g) + (numBuses g + numBuses g)) +
      ((numBuses g + numBuses g) + ((1 + 1) + (numIntraLines g + numIntraLines g)))) → ℝ :=
  G.areaRowB g e ∘ (areaRowEquiv (numBuses g) (numIntraLines g)).symm

/-- Exact equivalence between MPLP feasibility for Area `g`'s screening LP at effective area load
`lEffg` and Area `g`'s local screening constraints. -/
theorem mem_mplpFeasible_areaScreening_iff (g : Fin numAreas) (e : Fin (numIntraLines g))
    (lEffg : Fin (numBuses g) → ℝ) (y : Fin (numBuses g + numBuses g + numBuses g) → ℝ) :
    y ∈ Optimization.mplpFeasible (G.areaScreeningMplpA g e) (G.areaScreeningMplpB g e)
      (areaScreeningMplpF g) lEffg ↔
      let uxδ := col3Unpack y
      (∀ i, 0 ≤ uxδ.1 i ∧ uxδ.1 i ≤ 1) ∧
      (∀ i, uxδ.1 i * G.genMin g i ≤ uxδ.2.1 i ∧
        uxδ.2.1 i ≤ uxδ.1 i * G.genMax g i) ∧
      (∀ i, G.intraNodalOutflow g uxδ.2.2 i + uxδ.2.1 i = lEffg i) ∧
      (∀ h : g = G.refArea, uxδ.2.2 (Fin.cast (congrArg numBuses h.symm) G.refBus) = 0) ∧
      (∀ e' ≠ e, -G.intraFlowLimit g e' ≤ G.intraLineFlow g uxδ.2.2 e' ∧
        G.intraLineFlow g uxδ.2.2 e' ≤ G.intraFlowLimit g e') := by
  rw [areaScreeningMplpA, areaScreeningMplpB, areaScreeningMplpF,
    mem_mplpFeasible_mkMat_iff (areaRowEquiv (numBuses g) (numIntraLines g))
      (col3Equiv (numBuses g)) (Equiv.refl (Fin (numBuses g)))]
  simp only [Sum.forall, Fin.forall_fin_one, Fintype.sum_sum_type, areaRowA, areaRowB, areaRowF,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.neg_apply, zero_mul, neg_mul,
    Finset.sum_const_zero, add_zero, zero_add, sum_kdelta_mul, one_mul, Equiv.refl_apply,
    Finset.sum_neg_distrib, G.sum_nodalOutflowCoeff_mul, G.sum_refBusCoeff_mul]
  have hcol22 :
      (col3Unpack y).2.2 = fun k ↦ y (col3Equiv (numBuses g) (Sum.inr k)) :=
    funext (col3Unpack_snd_snd y)
  simp only [col3Unpack_fst, col3Unpack_snd_fst]
  rw [hcol22, G.intra_box_iff g e]
  refine ⟨fun ⟨⟨⟨hu0, hu1⟩, ⟨hmin, hmax⟩⟩, ⟨hbal1, hbal2⟩, ⟨href1, href2⟩, hline⟩ ↦
      ⟨fun i ↦ ⟨by linarith [hu0 i], hu1 i⟩,
       fun i ↦ ⟨by linarith [hmin i], by linarith [hmax i]⟩,
       fun i ↦ by linarith [hbal1 i, hbal2 i],
       fun h ↦ by
         have hr1 : (if h' : g = G.refArea then
             y (col3Equiv (numBuses g) (Sum.inr (Fin.cast (congrArg numBuses h'.symm) G.refBus)))
           else 0) = 0 := le_antisymm href1 (by linarith)
         simpa [h] using hr1, hline⟩,
    fun ⟨hu, hgen, hbal, href, hline⟩ ↦
      ⟨⟨⟨fun i ↦ by linarith [(hu i).1], fun i ↦ (hu i).2⟩,
        ⟨fun i ↦ by linarith [(hgen i).1], fun i ↦ by linarith [(hgen i).2]⟩⟩,
       ⟨fun i ↦ by linarith [hbal i], fun i ↦ by linarith [hbal i]⟩,
       ⟨by split_ifs with h <;> simp [href, h], by split_ifs with h <;> simp [href, h]⟩, hline⟩⟩

/-- Bridge connecting Area `g` screening MPLP feasibility at `lHatg - sg` to
`MultiAreaPowerGrid.areaScreeningDomain g lHatg {sg}`. -/
theorem mem_mplpFeasible_areaScreening_sub_iff (g : Fin numAreas) (e : Fin (numIntraLines g))
    (lHatg sg : Fin (numBuses g) → ℝ)
    (y : Fin (numBuses g + numBuses g + numBuses g) → ℝ) :
    y ∈ Optimization.mplpFeasible (G.areaScreeningMplpA g e) (G.areaScreeningMplpB g e)
      (areaScreeningMplpF g) (lHatg - sg) ↔
      let uxδ := col3Unpack y
      (uxδ.1, uxδ.2.1, uxδ.2.2, sg) ∈ G.areaScreeningDomain g lHatg {sg} ∧
      (∀ e' ≠ e, -G.intraFlowLimit g e' ≤ G.intraLineFlow g uxδ.2.2 e' ∧
        G.intraLineFlow g uxδ.2.2 e' ≤ G.intraFlowLimit g e') := by
  rw [G.mem_mplpFeasible_areaScreening_iff g e (lHatg - sg) y]
  dsimp only
  rw [mem_areaScreeningDomain_iff]
  simp only [Pi.sub_apply, Set.mem_singleton_iff]
  simp_rw [show ∀ a b c d : ℝ, (a + b = c - d) ↔ (a + d + b = c) from
    fun a b c d ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  tauto

/-- Objective identity for Area `g`'s RHS MPLP screening model. -/
theorem areaScreeningObj_eq (g : Fin numAreas) (e : Fin (numIntraLines g)) (sgn : ℝ)
    (y : Fin (numBuses g + numBuses g + numBuses g) → ℝ) :
    G.areaScreeningMplpCost g e sgn ⬝ᵥ y = sgn * G.intraLineFlow g (col3Unpack y).2.2 e := by
  rw [dotProduct, ← (col3Equiv (numBuses g)).sum_comp
    fun x ↦ G.areaScreeningMplpCost g e sgn x * y x]
  simp only [areaScreeningMplpCost, Function.comp_apply, Equiv.symm_apply_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
  have hmul :
      (∑ k : Fin (numBuses g),
        sgn * G.intraFlowCoeff g e k * y (col3Equiv (numBuses g) (Sum.inr k))) =
      sgn * ∑ k : Fin (numBuses g), G.intraFlowCoeff g e k * (col3Unpack y).2.2 k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [col3Unpack_snd_snd, mul_assoc]
  rw [hmul, G.sum_intraFlowCoeff_mul]

/-- LP-relaxed local screening feasible set for Area `g` line `e` at effective load `lEffg`. -/
def areaScreeningSet (g : Fin numAreas) (e : Fin (numIntraLines g))
    (lEffg : Fin (numBuses g) → ℝ) :
    Set ((Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ)) :=
  {uxδ | (∀ i, 0 ≤ uxδ.1 i ∧ uxδ.1 i ≤ 1) ∧
    (∀ i, uxδ.1 i * G.genMin g i ≤ uxδ.2.1 i ∧ uxδ.2.1 i ≤ uxδ.1 i * G.genMax g i) ∧
    (∀ i, G.intraNodalOutflow g uxδ.2.2 i + uxδ.2.1 i = lEffg i) ∧
    (∀ h : g = G.refArea, uxδ.2.2 (Fin.cast (congrArg numBuses h.symm) G.refBus) = 0) ∧
    (∀ e' ≠ e, -G.intraFlowLimit g e' ≤ G.intraLineFlow g uxδ.2.2 e' ∧
      G.intraLineFlow g uxδ.2.2 e' ≤ G.intraFlowLimit g e')}

/-- Membership characterization for `MultiAreaPowerGrid.areaScreeningSet`. -/
@[grind =]
theorem mem_areaScreeningSet_iff (g : Fin numAreas) (e : Fin (numIntraLines g))
    (lEffg : Fin (numBuses g) → ℝ)
    (uxδ : (Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ)) :
    uxδ ∈ G.areaScreeningSet g e lEffg ↔
      (∀ i, 0 ≤ uxδ.1 i ∧ uxδ.1 i ≤ 1) ∧
      (∀ i, uxδ.1 i * G.genMin g i ≤ uxδ.2.1 i ∧ uxδ.2.1 i ≤ uxδ.1 i * G.genMax g i) ∧
      (∀ i, G.intraNodalOutflow g uxδ.2.2 i + uxδ.2.1 i = lEffg i) ∧
      (∀ h : g = G.refArea, uxδ.2.2 (Fin.cast (congrArg numBuses h.symm) G.refBus) = 0) ∧
      (∀ e' ≠ e, -G.intraFlowLimit g e' ≤ G.intraLineFlow g uxδ.2.2 e' ∧
        G.intraLineFlow g uxδ.2.2 e' ≤ G.intraFlowLimit g e') := Iff.rfl

/-- Minimum screened intra-area line flow `L^{g,*}_{min,e}(lEffg)` in Area `g`. -/
noncomputable def areaScreeningMinFlow (g : Fin numAreas) (e : Fin (numIntraLines g))
    (lEffg : Fin (numBuses g) → ℝ) : ℝ :=
  sInf ((fun uxδ : (Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ) ↦
    G.intraLineFlow g uxδ.2.2 e) '' G.areaScreeningSet g e lEffg)

/-- Definitional expansion of `MultiAreaPowerGrid.areaScreeningMinFlow`. -/
theorem areaScreeningMinFlow_def (g : Fin numAreas) (e : Fin (numIntraLines g))
    (lEffg : Fin (numBuses g) → ℝ) :
    G.areaScreeningMinFlow g e lEffg =
      sInf ((fun uxδ : (Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ) ×
          (Fin (numBuses g) → ℝ) ↦
        G.intraLineFlow g uxδ.2.2 e) '' G.areaScreeningSet g e lEffg) := by rfl

/-- Maximum screened intra-area line flow `L^{g,*}_{max,e}(lEffg)` in Area `g`. -/
noncomputable def areaScreeningMaxFlow (g : Fin numAreas) (e : Fin (numIntraLines g))
    (lEffg : Fin (numBuses g) → ℝ) : ℝ :=
  sSup ((fun uxδ : (Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ) ↦
    G.intraLineFlow g uxδ.2.2 e) '' G.areaScreeningSet g e lEffg)

/-- Definitional expansion of `MultiAreaPowerGrid.areaScreeningMaxFlow`. -/
theorem areaScreeningMaxFlow_def (g : Fin numAreas) (e : Fin (numIntraLines g))
    (lEffg : Fin (numBuses g) → ℝ) :
    G.areaScreeningMaxFlow g e lEffg =
      sSup ((fun uxδ : (Fin (numBuses g) → ℝ) × (Fin (numBuses g) → ℝ) ×
          (Fin (numBuses g) → ℝ) ↦
        G.intraLineFlow g uxδ.2.2 e) '' G.areaScreeningSet g e lEffg) := by rfl

private lemma abs_unit_mul_le_max_area {u x gMin gMax : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hmin : u * gMin ≤ x) (hmax : x ≤ u * gMax) :
    |x| ≤ max |gMin| |gMax| := by
  have h1 : -|gMin| ≤ u * gMin := by
    have hmul : |u * gMin| ≤ |gMin| := by
      rw [abs_mul, abs_of_nonneg hu0]
      exact mul_le_of_le_one_left (abs_nonneg gMin) hu1
    linarith [neg_le_abs (u * gMin), hmul]
  have h2 : u * gMax ≤ |gMax| := by
    have hmul : |u * gMax| ≤ |gMax| := by
      rw [abs_mul, abs_of_nonneg hu0]
      exact mul_le_of_le_one_left (abs_nonneg gMax) hu1
    linarith [le_abs_self (u * gMax), hmul]
  exact abs_le.mpr ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans h1 hmin),
    le_trans (le_trans hmax h2) (le_max_right _ _)⟩

/-- Unconditional optimal attainment for Area `g`'s screening MPLP whenever
`G.areaScreeningSet g e lEffg` is nonempty, via Kirchhoff nodal power balance at `G.fromBus g e`. -/
theorem exists_mplpOptSet_nonempty_areaScreening (g : Fin numAreas) (e : Fin (numIntraLines g))
    (sgn : ℝ) {lEffg : Fin (numBuses g) → ℝ} (hfeas : (G.areaScreeningSet g e lEffg).Nonempty) :
    (Optimization.mplpOptSet (G.areaScreeningMplpCost g e sgn) (G.areaScreeningMplpA g e)
      (G.areaScreeningMplpB g e) (areaScreeningMplpF g) lEffg).Nonempty := by
  refine Optimization.exists_mplpOptSet_nonempty_of_feasible_bddBelow ?_ ?_
  · obtain ⟨uxδ, huxδ⟩ := hfeas
    rw [G.mem_areaScreeningSet_iff] at huxδ
    exact ⟨col3Pack uxδ.1 uxδ.2.1 uxδ.2.2,
      (G.mem_mplpFeasible_areaScreening_iff g e lEffg _).mpr (by simpa using huxδ)⟩
  · let i₀ : Fin (numBuses g) := G.fromBus g e
    let bound : ℝ := |lEffg i₀| + max |G.genMin g i₀| |G.genMax g i₀| +
      ∑ e' ∈ Finset.univ.erase e, |G.intraFlowLimit g e'|
    refine ⟨-|sgn| * bound, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [G.mem_mplpFeasible_areaScreening_iff] at hy
    obtain ⟨hu, hx, hbal, _, hbox⟩ := hy
    have hflow : |G.intraLineFlow g (col3Unpack y).2.2 e| ≤ bound := by
      by_cases hloop : G.fromBus g e = G.toBus g e
      · have h0 : G.intraLineFlow g (col3Unpack y).2.2 e = 0 := by
          rw [intraLineFlow_apply, hloop, sub_self, zero_div]
        rw [h0, abs_zero]
        exact add_nonneg (add_nonneg (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _)))
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      · have hsplit := Finset.add_sum_erase Finset.univ
          (fun e' : Fin (numIntraLines g) ↦
            (if G.fromBus g e' = i₀ then G.intraLineFlow g (col3Unpack y).2.2 e' else 0) -
            (if G.toBus g e' = i₀ then G.intraLineFlow g (col3Unpack y).2.2 e' else 0))
          (Finset.mem_univ e)
        have hnode := hbal i₀
        rw [intraNodalOutflow_apply, ← hsplit] at hnode
        have hneq : G.toBus g e ≠ i₀ := Ne.symm hloop
        have hself :
            ((if G.fromBus g e = i₀ then G.intraLineFlow g (col3Unpack y).2.2 e else 0) -
             (if G.toBus g e = i₀ then G.intraLineFlow g (col3Unpack y).2.2 e else 0)) =
            G.intraLineFlow g (col3Unpack y).2.2 e := by
          simp [i₀, hneq]
        rw [hself] at hnode
        have heq : G.intraLineFlow g (col3Unpack y).2.2 e =
            (lEffg i₀ - (col3Unpack y).2.1 i₀) -
              ∑ e' ∈ Finset.univ.erase e,
                ((if G.fromBus g e' = i₀ then G.intraLineFlow g (col3Unpack y).2.2 e' else 0) -
                 (if G.toBus g e' = i₀ then G.intraLineFlow g (col3Unpack y).2.2 e' else 0)) := by
          linarith
        have hsum_le :
            |∑ e' ∈ Finset.univ.erase e,
                ((if G.fromBus g e' = i₀ then G.intraLineFlow g (col3Unpack y).2.2 e' else 0) -
                 (if G.toBus g e' = i₀ then G.intraLineFlow g (col3Unpack y).2.2 e' else 0))| ≤
              ∑ e' ∈ Finset.univ.erase e, |G.intraFlowLimit g e'| := by
          calc |∑ e' ∈ Finset.univ.erase e,
                  ((if G.fromBus g e' = i₀ then G.intraLineFlow g (col3Unpack y).2.2 e' else 0) -
                   (if G.toBus g e' = i₀ then G.intraLineFlow g (col3Unpack y).2.2 e' else 0))|
              ≤ ∑ e' ∈ Finset.univ.erase e,
                  |(if G.fromBus g e' = i₀ then G.intraLineFlow g (col3Unpack y).2.2 e' else 0) -
                   (if G.toBus g e' = i₀ then G.intraLineFlow g (col3Unpack y).2.2 e' else 0)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ e' ∈ Finset.univ.erase e, |G.intraFlowLimit g e'| := by
                refine Finset.sum_le_sum fun e' he' ↦ ?_
                have hne : e' ≠ e := (Finset.mem_erase.mp he').1
                have hlim : |G.intraLineFlow g (col3Unpack y).2.2 e'| ≤ G.intraFlowLimit g e' :=
                  abs_le.mpr (hbox e' hne)
                have hlim_abs : |G.intraLineFlow g (col3Unpack y).2.2 e'| ≤
                    |G.intraFlowLimit g e'| :=
                  le_trans hlim (le_abs_self _)
                have hterm :
                    |(if G.fromBus g e' = i₀ then
                        G.intraLineFlow g (col3Unpack y).2.2 e' else 0) -
                      (if G.toBus g e' = i₀ then
                        G.intraLineFlow g (col3Unpack y).2.2 e' else 0)| ≤
                      |G.intraLineFlow g (col3Unpack y).2.2 e'| := by
                  split_ifs
                  · simp
                  · simp
                  · simp
                  · simp [abs_nonneg]
                exact le_trans hterm hlim_abs
        rw [heq]
        calc |(lEffg i₀ - (col3Unpack y).2.1 i₀) -
                ∑ e' ∈ Finset.univ.erase e,
                  ((if G.fromBus g e' = i₀ then G.intraLineFlow g (col3Unpack y).2.2 e' else 0) -
                   (if G.toBus g e' = i₀ then G.intraLineFlow g (col3Unpack y).2.2 e' else 0))|
            ≤ |lEffg i₀ - (col3Unpack y).2.1 i₀| +
                |∑ e' ∈ Finset.univ.erase e,
                  ((if G.fromBus g e' = i₀ then G.intraLineFlow g (col3Unpack y).2.2 e' else 0) -
                   (if G.toBus g e' = i₀ then G.intraLineFlow g (col3Unpack y).2.2 e' else 0))| :=
              abs_sub _ _
          _ ≤ (|lEffg i₀| + |(col3Unpack y).2.1 i₀|) +
                ∑ e' ∈ Finset.univ.erase e, |G.intraFlowLimit g e'| :=
              add_le_add (abs_sub _ _) hsum_le
          _ ≤ bound := add_le_add
              (add_le_add le_rfl
                (abs_unit_mul_le_max_area (hu i₀).1 (hu i₀).2 (hx i₀).1 (hx i₀).2))
              le_rfl
    dsimp only
    rw [G.areaScreeningObj_eq g e sgn y]
    have habs : |sgn * G.intraLineFlow g (col3Unpack y).2.2 e| ≤ |sgn| * bound := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hflow (abs_nonneg sgn)
    linarith [neg_le_abs (sgn * G.intraLineFlow g (col3Unpack y).2.2 e), habs]

/-- Piecewise affinity of Area `g`'s optimal screened intra-area line flows over any convex
effective load set `ΘEff` on which `G.areaScreeningSet g e lEffg` is nonempty. -/
theorem areaScreening_mplp_piecewiseAffine (g : Fin numAreas) (e : Fin (numIntraLines g))
    {ΘEff : Set (Fin (numBuses g) → ℝ)} (hΘ : Convex ℝ ΘEff)
    (hfeas : ∀ lEffg ∈ ΘEff, (G.areaScreeningSet g e lEffg).Nonempty) :
    PiecewiseAffineBounds (G.areaScreeningMplpCost g e 1) (G.areaScreeningMplpCost g e (-1))
      (G.areaScreeningMplpA g e) (G.areaScreeningMplpB g e) (areaScreeningMplpF g)
      ΘEff (G.areaScreeningMinFlow g e) (G.areaScreeningMaxFlow g e) := by
  refine piecewiseAffine_of_mplp (G.areaScreeningMplpCost g e 1)
    (G.areaScreeningMplpCost g e (-1)) (G.areaScreeningMplpA g e) (G.areaScreeningMplpB g e)
    (areaScreeningMplpF g) (G.areaScreeningMinFlow g e) (G.areaScreeningMaxFlow g e)
    (0 : (Fin (numBuses g) → ℝ) →ᵃ[ℝ] ℝ) (0 : (Fin (numBuses g) → ℝ) →ᵃ[ℝ] ℝ)
    hΘ
    (fun lEffg hl ↦ G.exists_mplpOptSet_nonempty_areaScreening g e 1 (hfeas lEffg hl))
    (fun lEffg hl ↦ G.exists_mplpOptSet_nonempty_areaScreening g e (-1) (hfeas lEffg hl))
    (fun lEffg hl ↦ ?_) (fun lEffg hl ↦ ?_)
  · exact sInf_eq_mplpOptVal_add (fun uxδ ↦ col3Pack uxδ.1 uxδ.2.1 uxδ.2.2) col3Unpack
      col3Unpack_pack (G.mem_mplpFeasible_areaScreening_iff g e lEffg)
      (fun y ↦ by simpa using G.areaScreeningObj_eq g e 1 y)
      (G.exists_mplpOptSet_nonempty_areaScreening g e 1 (hfeas lEffg hl))
  · exact sSup_eq_neg_mplpOptVal_add (fun uxδ ↦ col3Pack uxδ.1 uxδ.2.1 uxδ.2.2) col3Unpack
      col3Unpack_pack (G.mem_mplpFeasible_areaScreening_iff g e lEffg)
      (fun y ↦ by simpa using G.areaScreeningObj_eq g e (-1) y)
      (G.exists_mplpOptSet_nonempty_areaScreening g e (-1) (hfeas lEffg hl))

/-- Affine map `sg ↦ lHatg - sg` converting tie-line nodal schedules into effective area
loads. -/
def tieScheduleAffine {n : ℕ} (lHatg : Fin n → ℝ) :
    (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) where
  toFun sg := lHatg - sg
  linear := -LinearMap.id
  map_vadd' p v := by
    ext i
    simp [vadd_eq_add]
    ring

/-- Evaluation formula for `tieScheduleAffine`. -/
@[simp]
theorem tieScheduleAffine_apply {n : ℕ} (lHatg sg : Fin n → ℝ) :
    tieScheduleAffine lHatg sg = lHatg - sg := by rfl

private lemma continuous_tieScheduleAffine {n : ℕ} (lHatg : Fin n → ℝ) :
    Continuous (tieScheduleAffine lHatg) := by
  change Continuous fun sg : Fin n → ℝ ↦ lHatg - sg
  exact continuous_const.sub continuous_id

/-- **Tie-line schedule piecewise affinity (`arxiv_ver.tex` lines 399–403 and Eq. `(21)`)**:
for fixed nominal area load `lHatg` and a convex tie-line nodal schedule set `ΘTie_g`, whenever
`G.areaScreeningSet g e (lHatg - sg)` is nonempty for all `sg ∈ ΘTie_g`, the optimal screened
intra-area bounds `sg ↦ G.areaScreeningMinFlow g e (lHatg - sg)` and
`sg ↦ G.areaScreeningMaxFlow g e (lHatg - sg)` are convex/concave, affine on each critical region
of effective loads, finite suprema/infima of affine maps when `ΘTie_g.Nonempty`, and continuous on
`ΘTie_g`. -/
theorem areaScreening_tieSchedule_piecewiseAffine (g : Fin numAreas) (e : Fin (numIntraLines g))
    (lHatg : Fin (numBuses g) → ℝ) {ΘTie_g : Set (Fin (numBuses g) → ℝ)}
    (hΘ : Convex ℝ ΘTie_g)
    (hfeas : ∀ sg ∈ ΘTie_g, (G.areaScreeningSet g e (lHatg - sg)).Nonempty) :
    (ConvexOn ℝ ΘTie_g (fun sg ↦ G.areaScreeningMinFlow g e (lHatg - sg)) ∧
      (∀ s₀, ∃ φ : (Fin (numBuses g) → ℝ) →ᵃ[ℝ] ℝ,
        (∀ sg ∈ ΘTie_g, φ sg ≤ G.areaScreeningMinFlow g e (lHatg - sg)) ∧
        ∀ sg ∈ ΘTie_g, lHatg - sg ∈ Optimization.mplpCriticalRegion
          (G.areaScreeningMplpCost g e 1) (G.areaScreeningMplpA g e) (G.areaScreeningMplpB g e)
          (areaScreeningMplpF g) (tieScheduleAffine lHatg '' ΘTie_g) s₀ →
          G.areaScreeningMinFlow g e (lHatg - sg) = φ sg) ∧
      (ΘTie_g.Nonempty → ∃ (ℱ : Finset ((Fin (numBuses g) → ℝ) →ᵃ[ℝ] ℝ)) (hℱ : ℱ.Nonempty),
        ∀ sg ∈ ΘTie_g, G.areaScreeningMinFlow g e (lHatg - sg) = ℱ.sup' hℱ (fun φ ↦ φ sg)) ∧
      ContinuousOn (fun sg ↦ G.areaScreeningMinFlow g e (lHatg - sg)) ΘTie_g) ∧
    (ConcaveOn ℝ ΘTie_g (fun sg ↦ G.areaScreeningMaxFlow g e (lHatg - sg)) ∧
      (∀ s₀, ∃ φ : (Fin (numBuses g) → ℝ) →ᵃ[ℝ] ℝ,
        (∀ sg ∈ ΘTie_g, G.areaScreeningMaxFlow g e (lHatg - sg) ≤ φ sg) ∧
        ∀ sg ∈ ΘTie_g, lHatg - sg ∈ Optimization.mplpCriticalRegion
          (G.areaScreeningMplpCost g e (-1)) (G.areaScreeningMplpA g e) (G.areaScreeningMplpB g e)
          (areaScreeningMplpF g) (tieScheduleAffine lHatg '' ΘTie_g) s₀ →
          G.areaScreeningMaxFlow g e (lHatg - sg) = φ sg) ∧
      (ΘTie_g.Nonempty → ∃ (ℱ : Finset ((Fin (numBuses g) → ℝ) →ᵃ[ℝ] ℝ)) (hℱ : ℱ.Nonempty),
        ∀ sg ∈ ΘTie_g, G.areaScreeningMaxFlow g e (lHatg - sg) = ℱ.inf' hℱ (fun φ ↦ φ sg)) ∧
      ContinuousOn (fun sg ↦ G.areaScreeningMaxFlow g e (lHatg - sg)) ΘTie_g) := by
  classical
  let ΘEff : Set (Fin (numBuses g) → ℝ) := tieScheduleAffine lHatg '' ΘTie_g
  have hΘEff : Convex ℝ ΘEff := hΘ.affine_image (tieScheduleAffine lHatg)
  have hfeasEff : ∀ lEffg ∈ ΘEff, (G.areaScreeningSet g e lEffg).Nonempty := by
    rintro _ ⟨sg, hsg, rfl⟩
    exact hfeas sg hsg
  obtain ⟨⟨hConv, hAffMin, hSup, hContMin⟩, ⟨hConc, hAffMax, hInf, hContMax⟩⟩ :=
    G.areaScreening_mplp_piecewiseAffine g e hΘEff hfeasEff
  refine ⟨⟨?_, fun s₀ ↦ ?_, fun hne ↦ ?_, ?_⟩, ⟨?_, fun s₀ ↦ ?_, fun hne ↦ ?_, ?_⟩⟩
  · refine ⟨hΘ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : lHatg - x ∈ ΘEff := ⟨x, hx, rfl⟩
    have hy' : lHatg - y ∈ ΘEff := ⟨y, hy, rfl⟩
    have hpt : lHatg - (a • x + b • y) = a • (lHatg - x) + b • (lHatg - y) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc lHatg i - (a * x i + b * y i)
          = (a + b) * lHatg i - (a * x i + b * y i) := by rw [hab, one_mul]
        _ = a * (lHatg i - x i) + b * (lHatg i - y i) := by ring
    dsimp only
    rw [hpt]
    exact hConv.2 hx' hy' ha hb hab
  · obtain ⟨φ, hle, heq⟩ := hAffMin s₀
    exact ⟨φ.comp (tieScheduleAffine lHatg),
      fun sg hsg ↦ hle (lHatg - sg) ⟨sg, hsg, rfl⟩,
      fun sg _ hcr ↦ heq (lHatg - sg) hcr⟩
  · obtain ⟨ℱ, hℱ, hEq⟩ := hSup (hne.image _)
    refine ⟨ℱ.image (fun φ ↦ φ.comp (tieScheduleAffine lHatg)), hℱ.image _, fun sg hsg ↦ ?_⟩
    rw [hEq (lHatg - sg) ⟨sg, hsg, rfl⟩]
    refine le_antisymm ?_ ?_
    · obtain ⟨φ, hφ, hmax⟩ := Finset.exists_mem_eq_sup' hℱ
        (fun φ : (Fin (numBuses g) → ℝ) →ᵃ[ℝ] ℝ ↦ φ (lHatg - sg))
      rw [hmax]
      exact Finset.le_sup' (fun ψ : (Fin (numBuses g) → ℝ) →ᵃ[ℝ] ℝ ↦ ψ sg)
        (Finset.mem_image_of_mem (fun φ ↦ φ.comp (tieScheduleAffine lHatg)) hφ)
    · refine Finset.sup'_le (hℱ.image _) _ fun ψ hψ ↦ ?_
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hψ
      exact Finset.le_sup' (fun φ₀ : (Fin (numBuses g) → ℝ) →ᵃ[ℝ] ℝ ↦ φ₀ (lHatg - sg)) hφ
  · exact hContMin.comp (continuous_tieScheduleAffine lHatg).continuousOn
      (fun sg hsg ↦ ⟨sg, hsg, rfl⟩)
  · refine ⟨hΘ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : lHatg - x ∈ ΘEff := ⟨x, hx, rfl⟩
    have hy' : lHatg - y ∈ ΘEff := ⟨y, hy, rfl⟩
    have hpt : lHatg - (a • x + b • y) = a • (lHatg - x) + b • (lHatg - y) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc lHatg i - (a * x i + b * y i)
          = (a + b) * lHatg i - (a * x i + b * y i) := by rw [hab, one_mul]
        _ = a * (lHatg i - x i) + b * (lHatg i - y i) := by ring
    dsimp only
    rw [hpt]
    exact hConc.2 hx' hy' ha hb hab
  · obtain ⟨φ, hle, heq⟩ := hAffMax s₀
    exact ⟨φ.comp (tieScheduleAffine lHatg),
      fun sg hsg ↦ hle (lHatg - sg) ⟨sg, hsg, rfl⟩,
      fun sg _ hcr ↦ heq (lHatg - sg) hcr⟩
  · obtain ⟨ℱ, hℱ, hEq⟩ := hInf (hne.image _)
    refine ⟨ℱ.image (fun φ ↦ φ.comp (tieScheduleAffine lHatg)), hℱ.image _, fun sg hsg ↦ ?_⟩
    rw [hEq (lHatg - sg) ⟨sg, hsg, rfl⟩]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' (hℱ.image _) _ fun ψ hψ ↦ ?_
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hψ
      exact Finset.inf'_le (fun φ₀ : (Fin (numBuses g) → ℝ) →ᵃ[ℝ] ℝ ↦ φ₀ (lHatg - sg)) hφ
    · obtain ⟨φ, hφ, hmin⟩ := Finset.exists_mem_eq_inf' hℱ
        (fun φ : (Fin (numBuses g) → ℝ) →ᵃ[ℝ] ℝ ↦ φ (lHatg - sg))
      rw [hmin]
      exact Finset.inf'_le (fun ψ : (Fin (numBuses g) → ℝ) →ᵃ[ℝ] ℝ ↦ ψ sg)
        (Finset.mem_image_of_mem (fun φ ↦ φ.comp (tieScheduleAffine lHatg)) hφ)
  · exact hContMax.comp (continuous_tieScheduleAffine lHatg).continuousOn
      (fun sg hsg ↦ ⟨sg, hsg, rfl⟩)

end AreaScreeningMplp

end MultiAreaPowerGrid

/-! ### Non-Degenerate Two-Area Benchmark and MPLP Witnesses -/

section TwoAreaWitness

/-- Two-area bus-indexed vector builder. -/
def twoAreaBusVec {α : Type*} (f₀ f₁ : Fin 2 → α) : Fin 2 → Fin 2 → α := ![f₀, f₁]

/-- Two-area line-indexed vector builder. -/
def twoAreaLineVec {α : Type*} (f₀ f₁ : Fin 1 → α) : Fin 2 → Fin 1 → α := ![f₀, f₁]

/-- Non-degenerate two-area, four-bus DC power grid (`numAreas = 2`, `numBuses _ = 2`,
`numIntraLines _ = 1`, `numTieLines = 1`) with intra-area thermal limits `3` and `4` and
inter-area tie-line limit `2`. -/
noncomputable def twoAreaGrid : MultiAreaPowerGrid 2 (fun _ ↦ 2) (fun _ ↦ 1) 1 where
  cost := twoAreaBusVec ![5, 2] ![3, 4]
  genMin := twoAreaBusVec ![0, 0] ![0, 0]
  genMax := twoAreaBusVec ![8, 8] ![6, 6]
  fromBus := twoAreaLineVec ![0] ![0]
  toBus := twoAreaLineVec ![1] ![1]
  reactance := twoAreaLineVec ![1] ![1]
  intraFlowLimit := twoAreaLineVec ![3] ![4]
  tieFromArea := ![0]
  tieFromBus := ![1]
  tieToArea := ![1]
  tieToBus := ![0]
  tieReactance := ![1]
  tieFlowLimit := ![2]
  refArea := 0
  refBus := 0

/-- `twoAreaGrid` satisfies all physical `IsMultiAreaPowerGrid` invariants. -/
instance : IsMultiAreaPowerGrid twoAreaGrid where
  genMin_le_genMax g i := by fin_cases g <;> fin_cases i <;> simp [twoAreaGrid, twoAreaBusVec]
  reactance_pos g e := by fin_cases g <;> fin_cases e <;> simp [twoAreaGrid, twoAreaLineVec]
  intraFlowLimit_nonneg g e := by
    fin_cases g <;> fin_cases e <;> simp [twoAreaGrid, twoAreaLineVec]
  tieReactance_pos e := by fin_cases e; simp [twoAreaGrid]
  tieFlowLimit_nonneg e := by fin_cases e; simp [twoAreaGrid]

/-- Forecasted net demand `![5, 5]` in each area of `twoAreaGrid`. -/
def twoAreaForecast : ∀ _g : Fin 2, Fin 2 → ℝ := twoAreaBusVec ![5, 5] ![5, 5]

private lemma twoAreaGrid_fromBus0 : twoAreaGrid.fromBus 0 0 = 0 := rfl
private lemma twoAreaGrid_toBus0 : twoAreaGrid.toBus 0 0 = 1 := rfl
private lemma twoAreaGrid_reactance0 : twoAreaGrid.reactance 0 0 = 1 := rfl
private lemma twoAreaGrid_fromBus1 : twoAreaGrid.fromBus 1 0 = 0 := rfl
private lemma twoAreaGrid_toBus1 : twoAreaGrid.toBus 1 0 = 1 := rfl
private lemma twoAreaGrid_reactance1 : twoAreaGrid.reactance 1 0 = 1 := rfl
private lemma twoAreaGrid_tieFromArea : twoAreaGrid.tieFromArea 0 = 0 := rfl
private lemma twoAreaGrid_tieToArea : twoAreaGrid.tieToArea 0 = 1 := rfl
private lemma twoAreaGrid_tieReactance : twoAreaGrid.tieReactance 0 = 1 := rfl
private lemma twoAreaGrid_tieFromBus : twoAreaGrid.tieFromBus 0 = 1 := rfl
private lemma twoAreaGrid_tieToBus : twoAreaGrid.tieToBus 0 = 0 := rfl

private lemma twoAreaGrid_intraLineFlow0 (δ₀ : Fin 2 → ℝ) :
    twoAreaGrid.intraLineFlow 0 δ₀ 0 = δ₀ 0 - δ₀ 1 := by
  rw [MultiAreaPowerGrid.intraLineFlow_apply, twoAreaGrid_fromBus0, twoAreaGrid_toBus0,
    twoAreaGrid_reactance0, div_one]

private lemma twoAreaGrid_intraLineFlow1 (δ₁ : Fin 2 → ℝ) :
    twoAreaGrid.intraLineFlow 1 δ₁ 0 = δ₁ 0 - δ₁ 1 := by
  rw [MultiAreaPowerGrid.intraLineFlow_apply, twoAreaGrid_fromBus1, twoAreaGrid_toBus1,
    twoAreaGrid_reactance1, div_one]

private lemma twoAreaGrid_tieLineFlow (δ₀ δ₁ : Fin 2 → ℝ) :
    twoAreaGrid.tieLineFlow (twoAreaBusVec δ₀ δ₁) 0 = δ₀ 1 - δ₁ 0 := by
  rw [MultiAreaPowerGrid.tieLineFlow_apply, twoAreaGrid_tieFromArea, twoAreaGrid_tieToArea,
    twoAreaGrid_tieReactance, twoAreaGrid_tieFromBus, twoAreaGrid_tieToBus, div_one]
  rfl

private lemma twoAreaGrid_intraNodalOutflow0 (δ₀ : Fin 2 → ℝ) :
    twoAreaGrid.intraNodalOutflow 0 δ₀ 0 = δ₀ 0 - δ₀ 1 ∧
    twoAreaGrid.intraNodalOutflow 0 δ₀ 1 = -(δ₀ 0 - δ₀ 1) := by
  refine ⟨?_, ?_⟩
  · rw [MultiAreaPowerGrid.intraNodalOutflow_apply, Fin.sum_univ_one, twoAreaGrid_fromBus0,
      twoAreaGrid_toBus0, twoAreaGrid_intraLineFlow0]
    simp
  · rw [MultiAreaPowerGrid.intraNodalOutflow_apply, Fin.sum_univ_one, twoAreaGrid_fromBus0,
      twoAreaGrid_toBus0, twoAreaGrid_intraLineFlow0]
    simp

private lemma twoAreaGrid_intraNodalOutflow1 (δ₁ : Fin 2 → ℝ) :
    twoAreaGrid.intraNodalOutflow 1 δ₁ 0 = δ₁ 0 - δ₁ 1 ∧
    twoAreaGrid.intraNodalOutflow 1 δ₁ 1 = -(δ₁ 0 - δ₁ 1) := by
  refine ⟨?_, ?_⟩
  · rw [MultiAreaPowerGrid.intraNodalOutflow_apply, Fin.sum_univ_one, twoAreaGrid_fromBus1,
      twoAreaGrid_toBus1, twoAreaGrid_intraLineFlow1]
    simp
  · rw [MultiAreaPowerGrid.intraNodalOutflow_apply, Fin.sum_univ_one, twoAreaGrid_fromBus1,
      twoAreaGrid_toBus1, twoAreaGrid_intraLineFlow1]
    simp

private lemma twoAreaGrid_tieNodalOutflow0 (δ : ∀ _g : Fin 2, Fin 2 → ℝ) :
    twoAreaGrid.tieNodalOutflow δ 0 0 = 0 ∧
    twoAreaGrid.tieNodalOutflow δ 0 1 = twoAreaGrid.tieLineFlow δ 0 := by
  refine ⟨?_, ?_⟩
  · rw [MultiAreaPowerGrid.tieNodalOutflow_apply, Fin.sum_univ_one, twoAreaGrid_tieFromArea,
      twoAreaGrid_tieToArea, twoAreaGrid_tieFromBus, twoAreaGrid_tieToBus]
    split_ifs with h₁ h₂ h₃
    · exact absurd h₁ (by decide)
    · exact absurd h₁ (by decide)
    · exact absurd h₃ (by decide)
    · exact sub_self 0
  · rw [MultiAreaPowerGrid.tieNodalOutflow_apply, Fin.sum_univ_one, twoAreaGrid_tieFromArea,
      twoAreaGrid_tieToArea, twoAreaGrid_tieFromBus, twoAreaGrid_tieToBus]
    split_ifs with h₁ h₂ h₃
    · exact absurd h₂ (by decide)
    · exact sub_zero _
    · exact absurd rfl h₁
    · exact absurd rfl h₁

private lemma twoAreaGrid_tieNodalOutflow1 (δ : ∀ _g : Fin 2, Fin 2 → ℝ) :
    twoAreaGrid.tieNodalOutflow δ 1 0 = -twoAreaGrid.tieLineFlow δ 0 ∧
    twoAreaGrid.tieNodalOutflow δ 1 1 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [MultiAreaPowerGrid.tieNodalOutflow_apply, Fin.sum_univ_one, twoAreaGrid_tieFromArea,
      twoAreaGrid_tieToArea, twoAreaGrid_tieFromBus, twoAreaGrid_tieToBus]
    split_ifs with h₁ h₂ h₃
    · exact absurd h₁ (by decide)
    · exact absurd h₁ (by decide)
    · exact zero_sub _
    · exact absurd rfl h₃
  · rw [MultiAreaPowerGrid.tieNodalOutflow_apply, Fin.sum_univ_one, twoAreaGrid_tieFromArea,
      twoAreaGrid_tieToArea, twoAreaGrid_tieFromBus, twoAreaGrid_tieToBus]
    split_ifs with h₁ h₂ h₃
    · exact absurd h₁ (by decide)
    · exact absurd h₁ (by decide)
    · exact absurd h₃ (by decide)
    · exact sub_self 0

private lemma twoAreaGrid_mem_base (x₀ x₁ δ₀ δ₁ : Fin 2 → ℝ)
    (hx₀ : 0 ≤ x₀ 0 ∧ x₀ 0 ≤ 8 ∧ 0 ≤ x₀ 1 ∧ x₀ 1 ≤ 8)
    (hx₁ : 0 ≤ x₁ 0 ∧ x₁ 0 ≤ 6 ∧ 0 ≤ x₁ 1 ∧ x₁ 1 ≤ 6)
    (hb00 : (δ₀ 0 - δ₀ 1) + x₀ 0 = 5)
    (hb01 : -(δ₀ 0 - δ₀ 1) + (δ₀ 1 - δ₁ 0) + x₀ 1 = 5)
    (hb10 : (δ₁ 0 - δ₁ 1) - (δ₀ 1 - δ₁ 0) + x₁ 0 = 5)
    (hb11 : -(δ₁ 0 - δ₁ 1) + x₁ 1 = 5)
    (href : δ₀ 0 = 0)
    (htie : -2 ≤ δ₀ 1 - δ₁ 0 ∧ δ₀ 1 - δ₁ 0 ≤ 2) :
    (twoAreaBusVec ![1, 1] ![1, 1], twoAreaBusVec x₀ x₁, twoAreaBusVec δ₀ δ₁) ∈
      twoAreaGrid.wholeBaseFeasible twoAreaForecast := by
  rw [MultiAreaPowerGrid.mem_wholeBaseFeasible_iff]
  obtain ⟨hi00, hi01⟩ := twoAreaGrid_intraNodalOutflow0 δ₀
  obtain ⟨hi10, hi11⟩ := twoAreaGrid_intraNodalOutflow1 δ₁
  obtain ⟨ht00, ht01⟩ := twoAreaGrid_tieNodalOutflow0 (twoAreaBusVec δ₀ δ₁)
  obtain ⟨ht10, ht11⟩ := twoAreaGrid_tieNodalOutflow1 (twoAreaBusVec δ₀ δ₁)
  have htl := twoAreaGrid_tieLineFlow δ₀ δ₁
  refine ⟨fun g i ↦ by fin_cases g <;> fin_cases i <;> simp [twoAreaBusVec],
    ?_, fun g i ↦ ?_, ?_, fun e ↦ ?_⟩
  · rw [Fin.forall_fin_two]
    constructor <;>
    · rw [Fin.forall_fin_two]
      simp only [twoAreaGrid, twoAreaBusVec, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      first
      | exact ⟨⟨hx₀.1, hx₀.2.1⟩, ⟨hx₀.2.2.1, hx₀.2.2.2⟩⟩
      | exact ⟨⟨hx₁.1, hx₁.2.1⟩, ⟨hx₁.2.2.1, hx₁.2.2.2⟩⟩
  · fin_cases g <;> fin_cases i
    · change twoAreaGrid.intraNodalOutflow 0 δ₀ 0 +
        twoAreaGrid.tieNodalOutflow (twoAreaBusVec δ₀ δ₁) 0 0 + x₀ 0 = 5
      linarith
    · change twoAreaGrid.intraNodalOutflow 0 δ₀ 1 +
        twoAreaGrid.tieNodalOutflow (twoAreaBusVec δ₀ δ₁) 0 1 + x₀ 1 = 5
      linarith
    · change twoAreaGrid.intraNodalOutflow 1 δ₁ 0 +
        twoAreaGrid.tieNodalOutflow (twoAreaBusVec δ₀ δ₁) 1 0 + x₁ 0 = 5
      linarith
    · change twoAreaGrid.intraNodalOutflow 1 δ₁ 1 +
        twoAreaGrid.tieNodalOutflow (twoAreaBusVec δ₀ δ₁) 1 1 + x₁ 1 = 5
      linarith
  · simp [twoAreaGrid, twoAreaBusVec, href]
  · fin_cases e
    change -2 ≤ twoAreaGrid.tieLineFlow (twoAreaBusVec δ₀ δ₁) 0 ∧
      twoAreaGrid.tieLineFlow (twoAreaBusVec δ₀ δ₁) 0 ≤ 2
    exact ⟨by linarith [htie.1], by linarith [htie.2]⟩

/-- **Two-Area Benchmark Witness**: jointly inhabits `IsMultiAreaPowerGrid twoAreaGrid`,
whole-system feasibility of `(u*, x*, δ*)`, the screening inclusion chain
`wholeRealIntraActiveSet ⊆ wholeScreenedIntraActiveSet ⊆ areaScreenedActiveSet`, nontrivial
activity of Area `0`'s intra-area line (`0 ∈ wholeRealIntraActiveSet`), strict redundancy of
Area `1`'s intra-area line (`S 1 = ∅`), and exact feasibility and cost invariance when retaining
only the area-screened intra-area line sets. -/
theorem twoAreaWitness :
    let uStar : Fin 2 → Fin 2 → ℝ := twoAreaBusVec ![1, 1] ![1, 1]
    let xStar : Fin 2 → Fin 2 → ℝ := twoAreaBusVec ![3, 6] ![5, 6]
    let δStar : Fin 2 → Fin 2 → ℝ := twoAreaBusVec ![0, -2] ![-3, -4]
    let ΘTie : Fin 2 → Set (Fin 2 → ℝ) := fun g ↦
      if g = 0 then {s | -2 ≤ s 1 ∧ s 1 ≤ 2 ∧ s 0 = 0}
      else {s | -2 ≤ s 0 ∧ s 0 ≤ 2 ∧ s 1 = 0}
    let S : Fin 2 → Finset (Fin 1) :=
      fun g ↦ twoAreaGrid.areaScreenedActiveSet g (twoAreaForecast g) (ΘTie g)
    IsMultiAreaPowerGrid twoAreaGrid ∧
      (uStar, xStar, δStar) ∈ twoAreaGrid.wholeFeasible twoAreaForecast ∧
      (∀ g, twoAreaGrid.wholeRealIntraActiveSet twoAreaForecast g ⊆
        twoAreaGrid.wholeScreenedIntraActiveSet twoAreaForecast g) ∧
      (∀ g, twoAreaGrid.wholeScreenedIntraActiveSet twoAreaForecast g ⊆ S g) ∧
      (0 : Fin 1) ∈ twoAreaGrid.wholeRealIntraActiveSet twoAreaForecast 0 ∧
      S 1 = ∅ ∧
      twoAreaGrid.wholeReducedFeasible twoAreaForecast S =
        twoAreaGrid.wholeFeasible twoAreaForecast ∧
      sInf ((fun uxδ ↦ twoAreaGrid.wholeCost uxδ.2.1) ''
        twoAreaGrid.wholeReducedFeasible twoAreaForecast S) =
        twoAreaGrid.wholeOptVal twoAreaForecast := by
  intro uStar xStar δStar ΘTie S
  have hfeas : (uStar, xStar, δStar) ∈ twoAreaGrid.wholeFeasible twoAreaForecast := by
    rw [MultiAreaPowerGrid.mem_wholeFeasible_iff]
    refine ⟨twoAreaGrid_mem_base ![3, 6] ![5, 6] ![0, -2] ![-3, -4]
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl (by norm_num), fun g e ↦ ?_⟩
    fin_cases g <;> fin_cases e
    · change -3 ≤ twoAreaGrid.intraLineFlow 0 ![0, -2] 0 ∧
        twoAreaGrid.intraLineFlow 0 ![0, -2] 0 ≤ 3
      rw [twoAreaGrid_intraLineFlow0]
      norm_num
    · change -4 ≤ twoAreaGrid.intraLineFlow 1 ![-3, -4] 0 ∧
        twoAreaGrid.intraLineFlow 1 ![-3, -4] 0 ≤ 4
      rw [twoAreaGrid_intraLineFlow1]
      norm_num
  have hTie : ∀ g, ∀ uxδ ∈ twoAreaGrid.wholeScreeningDomain twoAreaForecast,
      twoAreaGrid.tieNodalOutflow uxδ.2.2 g ∈ ΘTie g := by
    intro g uxδ hdom
    rw [MultiAreaPowerGrid.mem_wholeScreeningDomain_iff] at hdom
    have htie0 : -2 ≤ twoAreaGrid.tieLineFlow uxδ.2.2 0 ∧
        twoAreaGrid.tieLineFlow uxδ.2.2 0 ≤ 2 := by
      simpa [twoAreaGrid] using hdom.2.2.2.2 0
    fin_cases g
    · obtain ⟨h0, h1⟩ := twoAreaGrid_tieNodalOutflow0 uxδ.2.2
      change -2 ≤ twoAreaGrid.tieNodalOutflow uxδ.2.2 0 1 ∧
        twoAreaGrid.tieNodalOutflow uxδ.2.2 0 1 ≤ 2 ∧
        twoAreaGrid.tieNodalOutflow uxδ.2.2 0 0 = 0
      exact ⟨by linarith, by linarith, h0⟩
    · obtain ⟨h0, h1⟩ := twoAreaGrid_tieNodalOutflow1 uxδ.2.2
      change -2 ≤ twoAreaGrid.tieNodalOutflow uxδ.2.2 1 0 ∧
        twoAreaGrid.tieNodalOutflow uxδ.2.2 1 0 ≤ 2 ∧
        twoAreaGrid.tieNodalOutflow uxδ.2.2 1 1 = 0
      exact ⟨by linarith, by linarith, h1⟩
  have hact0 : (0 : Fin 1) ∈ twoAreaGrid.wholeRealIntraActiveSet twoAreaForecast 0 := by
    rw [MultiAreaPowerGrid.mem_wholeRealIntraActiveSet_iff_exists]
    refine ⟨(uStar, twoAreaBusVec ![2, 8] ![5, 5], twoAreaBusVec ![0, -3] ![-3, -3]),
      twoAreaGrid_mem_base ![2, 8] ![5, 5] ![0, -3] ![-3, -3]
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        rfl (by norm_num),
      fun g' e' hne' ↦ ?_, Or.inr ?_⟩
    · fin_cases g' <;> fin_cases e'
      · exact absurd rfl hne'
      · change -4 ≤ twoAreaGrid.intraLineFlow 1 ![-3, -3] 0 ∧
          twoAreaGrid.intraLineFlow 1 ![-3, -3] 0 ≤ 4
        rw [twoAreaGrid_intraLineFlow1]
        norm_num
    · change 3 ≤ twoAreaGrid.intraLineFlow 0 ![0, -3] 0
      rw [twoAreaGrid_intraLineFlow0]
      norm_num
  have hS1 : S 1 = ∅ := by
    ext e
    obtain rfl : e = 0 := Subsingleton.elim e 0
    simp only [S, Finset.notMem_empty, iff_false]
    rw [MultiAreaPowerGrid.mem_areaScreenedActiveSet_iff_exists]
    rintro ⟨uxδs, hdom, _, hviol⟩
    rw [MultiAreaPowerGrid.mem_areaScreeningDomain_iff] at hdom
    have hu0 := hdom.1 0
    have hu1 := hdom.1 1
    have hg0 := hdom.2.1 0
    have hg1 := hdom.2.1 1
    have hb0 := hdom.2.2.1 0
    have hb1 := hdom.2.2.1 1
    have htie := hdom.2.2.2.1
    change -2 ≤ uxδs.2.2.2 0 ∧ uxδs.2.2.2 0 ≤ 2 ∧ uxδs.2.2.2 1 = 0 at htie
    have hs0_lo : -2 ≤ uxδs.2.2.2 0 := htie.1
    have hs0_hi : uxδs.2.2.2 0 ≤ 2 := htie.2.1
    have hs1 : uxδs.2.2.2 1 = 0 := htie.2.2
    have hmin0 : twoAreaGrid.genMin 1 0 = 0 := rfl
    have hmax0 : twoAreaGrid.genMax 1 0 = 6 := rfl
    have hmin1 : twoAreaGrid.genMin 1 1 = 0 := rfl
    have hmax1 : twoAreaGrid.genMax 1 1 = 6 := rfl
    have hl0 : twoAreaForecast 1 0 = 5 := rfl
    have hl1 : twoAreaForecast 1 1 = 5 := rfl
    have hlim : twoAreaGrid.intraFlowLimit 1 0 = 4 := rfl
    obtain ⟨hout0, hout1⟩ := twoAreaGrid_intraNodalOutflow1 uxδs.2.2.1
    rw [hout0, hl0] at hb0
    rw [hout1, hl1, hs1, add_zero] at hb1
    rw [hmin0, hmax0, mul_zero] at hg0
    rw [hmin1, hmax1, mul_zero] at hg1
    have hx0_hi : uxδs.2.1 0 ≤ 6 := by nlinarith [hu0.2]
    have hx1_hi : uxδs.2.1 1 ≤ 6 := by nlinarith [hu1.2]
    rw [hlim, twoAreaGrid_intraLineFlow1] at hviol
    rcases hviol with hlow | hhigh <;> linarith [hs0_lo, hs0_hi]
  have hinv := twoAreaGrid.multiArea_screening_invariance twoAreaForecast ΘTie S
    ⟨_, twoAreaGrid.mem_wholeScreeningBoxFeasible_of_mem_wholeFeasible hfeas⟩
    hTie (fun _ ↦ Subset.rfl)
  exact ⟨inferInstance, hfeas,
    fun g ↦ twoAreaGrid.wholeRealIntraActiveSet_subset_wholeScreened twoAreaForecast g,
    fun g ↦ twoAreaGrid.wholeScreenedIntraActiveSet_subset_areaScreened twoAreaForecast g
      (ΘTie g) (hTie g),
    hact0, hS1, hinv.1, hinv.2⟩

/-- **Two-Area Screening MPLP Witness**: over the tie-line nodal schedule box
`ΘTie₁ = {s : Fin 2 → ℝ | -2 ≤ s 0 ∧ s 0 ≤ 2 ∧ s 1 = 0}` in Area `1` of `twoAreaGrid`,
`twoAreaGrid.areaScreeningSet 1 0 (twoAreaForecast 1 - s)` is nonempty everywhere,
`areaScreening_tieSchedule_piecewiseAffine` certifies convexity/concavity, critical-region affinity,
finite max/min-affine representations, and continuity of the screened intra-area flow bounds, and
evaluates `areaScreeningMaxFlow = 1` at `![1, 0]` and non-constant `areaScreeningMinFlow` values
`-2` at `![1, 0]` and `-1` at `![0, 0]`. -/
theorem twoArea_screening_mplp_witness :
    let lHat₁ : Fin 2 → ℝ := twoAreaForecast 1
    let ΘTie₁ : Set (Fin 2 → ℝ) := {s | -2 ≤ s 0 ∧ s 0 ≤ 2 ∧ s 1 = 0}
    IsMultiAreaPowerGrid twoAreaGrid ∧
      Convex ℝ ΘTie₁ ∧
      ΘTie₁.Nonempty ∧
      (∀ sg ∈ ΘTie₁, (twoAreaGrid.areaScreeningSet 1 0 (lHat₁ - sg)).Nonempty) ∧
      (ConvexOn ℝ ΘTie₁ (fun sg ↦ twoAreaGrid.areaScreeningMinFlow 1 0 (lHat₁ - sg)) ∧
        ConcaveOn ℝ ΘTie₁ (fun sg ↦ twoAreaGrid.areaScreeningMaxFlow 1 0 (lHat₁ - sg)) ∧
        ContinuousOn (fun sg ↦ twoAreaGrid.areaScreeningMinFlow 1 0 (lHat₁ - sg)) ΘTie₁ ∧
        ContinuousOn (fun sg ↦ twoAreaGrid.areaScreeningMaxFlow 1 0 (lHat₁ - sg)) ΘTie₁) ∧
      twoAreaGrid.areaScreeningMaxFlow 1 0 (lHat₁ - ![1, 0]) = 1 ∧
      twoAreaGrid.areaScreeningMinFlow 1 0 (lHat₁ - ![1, 0]) = -2 ∧
      twoAreaGrid.areaScreeningMinFlow 1 0 (lHat₁ - ![0, 0]) = -1 := by
  intro lHat₁ ΘTie₁
  have hΘ : Convex ℝ ΘTie₁ := by
    rw [convex_iff_add_mem]
    intro s₁ hs₁ s₂ hs₂ a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · calc (-2 : ℝ) = a * (-2) + b * (-2) := by rw [← add_mul, hab, one_mul]
        _ ≤ a * s₁ 0 + b * s₂ 0 :=
          add_le_add (mul_le_mul_of_nonneg_left hs₁.1 ha) (mul_le_mul_of_nonneg_left hs₂.1 hb)
    · calc a * s₁ 0 + b * s₂ 0 ≤ a * 2 + b * 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hs₁.2.1 ha) (mul_le_mul_of_nonneg_left hs₂.2.1 hb)
        _ = 2 := by rw [← add_mul, hab, one_mul]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs₁.2.2, hs₂.2.2, mul_zero, add_zero]
  have hne : ΘTie₁.Nonempty := ⟨![1, 0], by dsimp [ΘTie₁]; norm_num⟩
  have hfeas : ∀ sg ∈ ΘTie₁, (twoAreaGrid.areaScreeningSet 1 0 (lHat₁ - sg)).Nonempty := by
    intro sg hsg
    let x₀ : Fin 2 → ℝ := ![5 - sg 0 / 2, 5 - sg 0 / 2]
    let δ₀ : Fin 2 → ℝ := ![-sg 0 / 2, 0]
    refine ⟨(![1, 1], x₀, δ₀), (twoAreaGrid.mem_areaScreeningSet_iff 1 0 _ _).mpr ?_⟩
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_, ?_,
      fun h ↦ absurd h (by decide), fun e' he' ↦ absurd (Subsingleton.elim e' 0) he'⟩
    · have hg0 : twoAreaGrid.genMin 1 0 = 0 := rfl
      have hG0 : twoAreaGrid.genMax 1 0 = 6 := rfl
      have hg1 : twoAreaGrid.genMin 1 1 = 0 := rfl
      have hG1 : twoAreaGrid.genMax 1 1 = 6 := rfl
      rw [Fin.forall_fin_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, x₀, hg0, hG0, hg1, hG1]
      exact ⟨⟨by linarith [hsg.1, hsg.2.1], by linarith [hsg.1, hsg.2.1]⟩,
        ⟨by linarith [hsg.1, hsg.2.1], by linarith [hsg.1, hsg.2.1]⟩⟩
    · obtain ⟨ho0, ho1⟩ := twoAreaGrid_intraNodalOutflow1 δ₀
      have hl0 : lHat₁ 0 = 5 := rfl
      have hl1 : lHat₁ 1 = 5 := rfl
      rw [Fin.forall_fin_two]
      rw [ho0, ho1]
      simp only [Pi.sub_apply, x₀, δ₀, hl0, hl1, Matrix.cons_val_zero, Matrix.cons_val_one,
        hsg.2.2]
      exact ⟨by ring, by ring⟩
  have hpwa := twoAreaGrid.areaScreening_tieSchedule_piecewiseAffine 1 0 lHat₁ hΘ hfeas
  have hmax1 : twoAreaGrid.areaScreeningMaxFlow 1 0 (lHat₁ - ![1, 0]) = 1 := by
    have hmem : (![1, 1], ![3, 6], ![1, 0]) ∈
        twoAreaGrid.areaScreeningSet 1 0 (lHat₁ - ![1, 0]) := by
      rw [MultiAreaPowerGrid.mem_areaScreeningSet_iff]
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_, ?_,
        fun h ↦ absurd h (by decide), fun e' he' ↦ absurd (Subsingleton.elim e' 0) he'⟩
      · rw [Fin.forall_fin_two]
        simp only [twoAreaGrid, twoAreaBusVec, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
        norm_num
      · rw [Fin.forall_fin_two]
        obtain ⟨ho0, ho1⟩ := twoAreaGrid_intraNodalOutflow1 ![1, 0]
        rw [ho0, ho1]
        simp only [lHat₁, twoAreaForecast, twoAreaBusVec, Pi.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num
    have hflow : twoAreaGrid.intraLineFlow 1 ![1, 0] 0 = 1 := by
      rw [twoAreaGrid_intraLineFlow1]
      norm_num
    have hgreat : IsGreatest
        ((fun uxδ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          twoAreaGrid.intraLineFlow 1 uxδ.2.2 0) ''
          twoAreaGrid.areaScreeningSet 1 0 (lHat₁ - ![1, 0])) 1 := by
      refine ⟨⟨(![1, 1], ![3, 6], ![1, 0]), hmem, hflow⟩, ?_⟩
      rintro _ ⟨uxδ, huxδ, rfl⟩
      rw [MultiAreaPowerGrid.mem_areaScreeningSet_iff] at huxδ
      obtain ⟨hu, hx, hbal, _, _⟩ := huxδ
      have hu1 := (hu 1).2
      have hx1 := (hx 1).2
      have hb1 := hbal 1
      obtain ⟨_, ho1⟩ := twoAreaGrid_intraNodalOutflow1 uxδ.2.2
      have hmax1' : twoAreaGrid.genMax 1 1 = 6 := rfl
      have hl1 : lHat₁ 1 = 5 := rfl
      rw [ho1] at hb1
      simp only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, hl1] at hb1
      rw [hmax1'] at hx1
      have hx1_le : uxδ.2.1 1 ≤ 6 := by nlinarith
      dsimp only
      rw [twoAreaGrid_intraLineFlow1]
      linarith
    exact hgreat.csSup_eq
  have hmin1 : twoAreaGrid.areaScreeningMinFlow 1 0 (lHat₁ - ![1, 0]) = -2 := by
    have hmem : (![1, 1], ![6, 3], ![-2, 0]) ∈
        twoAreaGrid.areaScreeningSet 1 0 (lHat₁ - ![1, 0]) := by
      rw [MultiAreaPowerGrid.mem_areaScreeningSet_iff]
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_, ?_,
        fun h ↦ absurd h (by decide), fun e' he' ↦ absurd (Subsingleton.elim e' 0) he'⟩
      · rw [Fin.forall_fin_two]
        simp only [twoAreaGrid, twoAreaBusVec, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
        norm_num
      · rw [Fin.forall_fin_two]
        obtain ⟨ho0, ho1⟩ := twoAreaGrid_intraNodalOutflow1 ![-2, 0]
        rw [ho0, ho1]
        simp only [lHat₁, twoAreaForecast, twoAreaBusVec, Pi.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num
    have hflow : twoAreaGrid.intraLineFlow 1 ![-2, 0] 0 = -2 := by
      rw [twoAreaGrid_intraLineFlow1]
      norm_num
    have hleast : IsLeast
        ((fun uxδ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          twoAreaGrid.intraLineFlow 1 uxδ.2.2 0) ''
          twoAreaGrid.areaScreeningSet 1 0 (lHat₁ - ![1, 0])) (-2) := by
      refine ⟨⟨(![1, 1], ![6, 3], ![-2, 0]), hmem, hflow⟩, ?_⟩
      rintro _ ⟨uxδ, huxδ, rfl⟩
      rw [MultiAreaPowerGrid.mem_areaScreeningSet_iff] at huxδ
      obtain ⟨hu, hx, hbal, _, _⟩ := huxδ
      have hu0 := (hu 0).2
      have hx0 := (hx 0).2
      have hb0 := hbal 0
      obtain ⟨ho0, _⟩ := twoAreaGrid_intraNodalOutflow1 uxδ.2.2
      have hmax0' : twoAreaGrid.genMax 1 0 = 6 := rfl
      have hl0 : lHat₁ 0 = 5 := rfl
      rw [ho0] at hb0
      simp only [Pi.sub_apply, Matrix.cons_val_zero, hl0] at hb0
      rw [hmax0'] at hx0
      have hx0_le : uxδ.2.1 0 ≤ 6 := by nlinarith
      dsimp only
      rw [twoAreaGrid_intraLineFlow1]
      linarith
    exact hleast.csInf_eq
  have hmin0 : twoAreaGrid.areaScreeningMinFlow 1 0 (lHat₁ - ![0, 0]) = -1 := by
    have hmem : (![1, 1], ![6, 4], ![-1, 0]) ∈
        twoAreaGrid.areaScreeningSet 1 0 (lHat₁ - ![0, 0]) := by
      rw [MultiAreaPowerGrid.mem_areaScreeningSet_iff]
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_, ?_,
        fun h ↦ absurd h (by decide), fun e' he' ↦ absurd (Subsingleton.elim e' 0) he'⟩
      · rw [Fin.forall_fin_two]
        simp only [twoAreaGrid, twoAreaBusVec, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
        norm_num
      · rw [Fin.forall_fin_two]
        obtain ⟨ho0, ho1⟩ := twoAreaGrid_intraNodalOutflow1 ![-1, 0]
        rw [ho0, ho1]
        simp only [lHat₁, twoAreaForecast, twoAreaBusVec, Pi.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num
    have hflow : twoAreaGrid.intraLineFlow 1 ![-1, 0] 0 = -1 := by
      rw [twoAreaGrid_intraLineFlow1]
      norm_num
    have hleast : IsLeast
        ((fun uxδ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          twoAreaGrid.intraLineFlow 1 uxδ.2.2 0) ''
          twoAreaGrid.areaScreeningSet 1 0 (lHat₁ - ![0, 0])) (-1) := by
      refine ⟨⟨(![1, 1], ![6, 4], ![-1, 0]), hmem, hflow⟩, ?_⟩
      rintro _ ⟨uxδ, huxδ, rfl⟩
      rw [MultiAreaPowerGrid.mem_areaScreeningSet_iff] at huxδ
      obtain ⟨hu, hx, hbal, _, _⟩ := huxδ
      have hu0 := (hu 0).2
      have hx0 := (hx 0).2
      have hb0 := hbal 0
      obtain ⟨ho0, _⟩ := twoAreaGrid_intraNodalOutflow1 uxδ.2.2
      have hmax0' : twoAreaGrid.genMax 1 0 = 6 := rfl
      have hl0 : lHat₁ 0 = 5 := rfl
      rw [ho0] at hb0
      simp only [Pi.sub_apply, Matrix.cons_val_zero, sub_zero, hl0] at hb0
      rw [hmax0'] at hx0
      have hx0_le : uxδ.2.1 0 ≤ 6 := by nlinarith
      dsimp only
      rw [twoAreaGrid_intraLineFlow1]
      linarith
    exact hleast.csInf_eq
  exact ⟨inferInstance, hΘ, hne, hfeas, ⟨hpwa.1.1, hpwa.2.1, hpwa.1.2.2.2, hpwa.2.2.2.2⟩,
    hmax1, hmin1, hmin0⟩

/-- **Fractional LP-Relaxation `hne` Discharge Witness (Lemma 4)**: demonstrates direct external
discharge of the relaxed-screening nonemptiness hypothesis `hne` of
`MultiAreaPowerGrid.multiArea_screening_invariance` from a strictly fractional commitment
`u = 1/2` (outside `wholeFeasible`) using `MultiAreaPowerGrid.wholeIntraLineFlowAffine_apply`. -/
theorem twoArea_fractional_hne_witness :
    let lHat : ∀ _g : Fin 2, Fin 2 → ℝ := twoAreaBusVec ![2, 2] ![2, 2]
    let uFrac : ∀ _g : Fin 2, Fin 2 → ℝ := twoAreaBusVec ![1 / 2, 1 / 2] ![1 / 2, 1 / 2]
    let xFrac : ∀ _g : Fin 2, Fin 2 → ℝ := twoAreaBusVec ![2, 2] ![2, 2]
    let δFrac : ∀ _g : Fin 2, Fin 2 → ℝ := twoAreaBusVec ![0, 0] ![0, 0]
    let ΘTie : Fin 2 → Set (Fin 2 → ℝ) := fun g ↦
      if g = 0 then {s | -2 ≤ s 1 ∧ s 1 ≤ 2 ∧ s 0 = 0}
      else {s | -2 ≤ s 0 ∧ s 0 ≤ 2 ∧ s 1 = 0}
    let S : Fin 2 → Finset (Fin 1) :=
      fun g ↦ twoAreaGrid.areaScreenedActiveSet g (lHat g) (ΘTie g)
    (uFrac, xFrac, δFrac) ∈ Optimization.symmBoxFeasible (twoAreaGrid.wholeScreeningDomain lHat)
        twoAreaGrid.wholeIntraLineFlowAffine (fun p ↦ twoAreaGrid.intraFlowLimit p.1 p.2)
        Finset.univ ∧
      (uFrac, xFrac, δFrac) ∉ twoAreaGrid.wholeFeasible lHat ∧
      twoAreaGrid.wholeReducedFeasible lHat S = twoAreaGrid.wholeFeasible lHat ∧
      sInf ((fun uxδ ↦ twoAreaGrid.wholeCost uxδ.2.1) ''
        twoAreaGrid.wholeReducedFeasible lHat S) = twoAreaGrid.wholeOptVal lHat := by
  intro lHat uFrac xFrac δFrac ΘTie S
  have hbox : (uFrac, xFrac, δFrac) ∈
      Optimization.symmBoxFeasible (twoAreaGrid.wholeScreeningDomain lHat)
        twoAreaGrid.wholeIntraLineFlowAffine (fun p ↦ twoAreaGrid.intraFlowLimit p.1 p.2)
        Finset.univ := by
    rw [Optimization.mem_symmBoxFeasible_iff, MultiAreaPowerGrid.mem_wholeScreeningDomain_iff]
    refine ⟨⟨fun g i ↦ ?_, fun g i ↦ ?_, fun g i ↦ ?_, rfl, fun e ↦ ?_⟩, fun p _ ↦ ?_⟩
    · fin_cases g <;> fin_cases i <;> dsimp <;>
        simp [uFrac, twoAreaBusVec] <;> norm_num
    · fin_cases g <;> fin_cases i <;> dsimp <;>
        simp [uFrac, xFrac, twoAreaBusVec, twoAreaGrid] <;> norm_num
    · fin_cases g <;> fin_cases i <;> dsimp
      · rw [(twoAreaGrid_intraNodalOutflow0 (δFrac 0)).1, (twoAreaGrid_tieNodalOutflow0 δFrac).1]
        norm_num [δFrac, xFrac, lHat, twoAreaBusVec, twoAreaGrid_tieLineFlow]
      · rw [(twoAreaGrid_intraNodalOutflow0 (δFrac 0)).2, (twoAreaGrid_tieNodalOutflow0 δFrac).2,
          show δFrac = twoAreaBusVec ![0, 0] ![0, 0] from rfl, twoAreaGrid_tieLineFlow]
        norm_num [xFrac, lHat, twoAreaBusVec]
      · rw [(twoAreaGrid_intraNodalOutflow1 (δFrac 1)).1, (twoAreaGrid_tieNodalOutflow1 δFrac).1,
          show δFrac = twoAreaBusVec ![0, 0] ![0, 0] from rfl, twoAreaGrid_tieLineFlow]
        norm_num [xFrac, lHat, twoAreaBusVec]
      · rw [(twoAreaGrid_intraNodalOutflow1 (δFrac 1)).2, (twoAreaGrid_tieNodalOutflow1 δFrac).2]
        norm_num [δFrac, xFrac, lHat, twoAreaBusVec, twoAreaGrid_tieLineFlow]
    · fin_cases e
      dsimp
      rw [show δFrac = twoAreaBusVec ![0, 0] ![0, 0] from rfl, twoAreaGrid_tieLineFlow]
      norm_num [twoAreaGrid]
    · rw [MultiAreaPowerGrid.wholeIntraLineFlowAffine_apply]
      rcases p with ⟨g, e⟩
      fin_cases g <;> fin_cases e <;> dsimp
      · rw [twoAreaGrid_intraLineFlow0]
        norm_num [δFrac, twoAreaGrid, twoAreaBusVec, twoAreaLineVec]
      · rw [twoAreaGrid_intraLineFlow1]
        norm_num [δFrac, twoAreaGrid, twoAreaBusVec, twoAreaLineVec]
  have hnot_int : (uFrac, xFrac, δFrac) ∉ twoAreaGrid.wholeFeasible lHat := by
    rw [MultiAreaPowerGrid.mem_wholeFeasible_iff, MultiAreaPowerGrid.mem_wholeBaseFeasible_iff]
    intro h
    have h00 := h.1.1 0 0
    simp only [uFrac, twoAreaBusVec, Matrix.cons_val_zero] at h00
    norm_num at h00
  have hTie : ∀ g, ∀ uxδ ∈ twoAreaGrid.wholeScreeningDomain lHat,
      twoAreaGrid.tieNodalOutflow uxδ.2.2 g ∈ ΘTie g := by
    intro g uxδ hdom
    rw [MultiAreaPowerGrid.mem_wholeScreeningDomain_iff] at hdom
    have htie0 : -2 ≤ twoAreaGrid.tieLineFlow uxδ.2.2 0 ∧
        twoAreaGrid.tieLineFlow uxδ.2.2 0 ≤ 2 := by
      simpa [twoAreaGrid] using hdom.2.2.2.2 0
    fin_cases g
    · obtain ⟨h0, h1⟩ := twoAreaGrid_tieNodalOutflow0 uxδ.2.2
      exact ⟨by change -2 ≤ twoAreaGrid.tieNodalOutflow uxδ.2.2 0 1; linarith,
        by change twoAreaGrid.tieNodalOutflow uxδ.2.2 0 1 ≤ 2; linarith, h0⟩
    · obtain ⟨h0, h1⟩ := twoAreaGrid_tieNodalOutflow1 uxδ.2.2
      exact ⟨by change -2 ≤ twoAreaGrid.tieNodalOutflow uxδ.2.2 1 0; linarith,
        by change twoAreaGrid.tieNodalOutflow uxδ.2.2 1 0 ≤ 2; linarith, h1⟩
  have hinv := twoAreaGrid.multiArea_screening_invariance lHat ΘTie S ⟨_, hbox⟩ hTie
    (fun _ ↦ Subset.rfl)
  exact ⟨hbox, hnot_int, hinv.1, hinv.2⟩

end TwoAreaWitness

end Papers.arxiv_2408_05185
