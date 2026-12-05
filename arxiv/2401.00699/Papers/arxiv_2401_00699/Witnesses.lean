module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Euijun Song, "Quantum walk on simplicial
   complexes for simplicial community detection", arXiv:2401.00699 (v1),
   https://arxiv.org/abs/2401.00699v1, DOI: https://doi.org/10.1007/s11128-024-04415-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00699.TransitionAsymptotics

import Mathlib.Tactic

/-!
# Concrete Non-Vacuity and Sanity Witnesses

Concrete finite simplicial complexes witnessing non-vacuity and sanity properties for the Hodge
Laplacian, simplicial modularity, up/down community duality, and Fourier quantum walk
formalizations of Euijun Song (arXiv:2401.00699v1), under standard Lean axioms:

* `pathThreeComplex` (`P_3` on `Fin 3`): non-degenerate eigenbasis `(Φ, θ)` (`0`, `π`) and
  transition probabilities `1`, `0`, `1 / 2`.
* `standardSuccSimplexBoundary 1` vs `(⊤ : AbstractSimplicialComplex (Fin 3))`: hollow vs filled
  triangle (`m_1 = 6`, `Q_1 = 0`, `L_1(e_{01}, e_{12}) = 0`, `ζ` support `Set.univ`).
* `disjointPathsComplex` (`P_3 ⊔ P_3` on `Fin 6`): `m_1 = 4`, `Q_1 = 1 / 2 > 0`, vanishing cross-
  component limit, intra-component criterion, and joint non-vacuity theorems
  `joint_nonvacuity_nondegenerate_walk` and `joint_nonvacuity_community_detection`.

## Source correspondence

Concrete non-vacuity benchmarks for Sections 2–4 and Appendices A–B of `Manuscript_QW.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_00699

open AbstractSimplicialComplex Finset
open scoped InnerProductSpace Matrix

section ShiftWalkHelpers

private theorem walkMatrix_eq_walkMatrixOf {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (n : ℕ) [Finite (TauCeti.SetLike.Face K)] :
    walkMatrix K n = walkMatrixOf K n (canonicalLowerNeighborEquiv K n) := by
  let _ := Fintype.ofFinite (TransState K n)
  rw [walkMatrix_def, coinMatrix_def, ← walkMatrixOf_def]

private theorem walkMatrixOf_eq_shiftMatrix_of_card_eq_one {ι : Type*}
    (K : AbstractSimplicialComplex ι) (n : ℕ) [Finite (TauCeti.SetLike.Face K)]
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (hcard : ∀ σ : K.RealizationCell n, (lowerNeighborhood K n σ).card = 1) :
    let _ := Fintype.ofFinite (TransState K n)
    walkMatrixOf K n enum = shiftMatrix K n := by
  classical
  intro _
  suffices hcoin : coinMatrixOf K n enum = 1 by rw [walkMatrixOf_def, hcoin, Matrix.mul_one]
  ext e₁ e₂; rw [Matrix.one_apply]
  by_cases hbase : e₁.1.1 = e₂.1.1
  · have hnb := hcard e₁.1.1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hnb
    have he2_eq : e₁.1.2 = e₂.1.2 := by
      have hm1 := (mem_lowerNeighborhood_iff _ _ _ _).mpr e₁.2
      have hm2 := (mem_lowerNeighborhood_iff _ _ _ _).mpr (hbase ▸ e₂.2)
      rw [hx, mem_singleton] at hm1 hm2; exact hm1.trans hm2.symm
    have hz (a : LowerNeighbor K n e₁.1.1) : (((enum e₁.1.1).symm a : Fin _).1) = 0 := by
      have := ((enum e₁.1.1).symm a).isLt; omega
    rw [ite_eq_left_iff.mpr (fun hc ↦ (hc (Subtype.ext (Prod.ext hbase he2_eq))).elim),
      coinMatrixOf_apply_same K n enum rfl hbase.symm, fourierCoinBlock_apply,
      hz ⟨e₁.1.2, e₁.2⟩, hz ⟨e₂.1.2, hbase ▸ e₂.2⟩, hnb]; simp
  · rw [ite_eq_right_iff.mpr (fun hc ↦ (hbase (congrArg (fun x ↦ x.1.1) hc)).elim)]
    exact coinMatrixOf_apply_of_ne K n enum hbase

private theorem walkOp_pow_ket_of_walkMatrix_eq_shift {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (n : ℕ) [Finite (TauCeti.SetLike.Face K)]
    [Fintype (TransState K n)] [DecidableEq (TransState K n)]
    (hwalk : walkMatrix K n = shiftMatrix K n)
    (σ τ : K.RealizationCell n) (h : LowerAdj K σ τ) (t : ℕ) :
    (walkOp K n ^ t) (ket K n σ τ h) =
      if Even t then ket K n σ τ h else ket K n τ σ (lowerAdj_symm h) := by
  have hstep (a b : K.RealizationCell n) (hab : LowerAdj K a b) :
      walkOp K n (ket K n a b hab) = ket K n b a (lowerAdj_symm hab) := by
    rw [walkOp_apply, ← Matrix.toEuclideanCLM_apply (𝕜 := ℂ), hwalk]
    exact shiftMatrix_toEuclideanCLM_ket K n a b hab
  induction t with
  | zero => simp
  | succ t ih =>
    have hpow : (walkOp K n ^ (t + 1)) (ket K n σ τ h) =
        walkOp K n ((walkOp K n ^ t) (ket K n σ τ h)) := by rw [pow_succ']; rfl
    rw [hpow, ih]; by_cases ht : Even t
    · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc ht).elim),
        ite_eq_right_iff.mpr (fun hc ↦ (Nat.even_add_one.mp hc ht).elim), hstep]
    · rw [ite_eq_right_iff.mpr (fun hc ↦ (ht hc).elim),
        ite_eq_left_iff.mpr (fun hc ↦ (hc (Nat.even_add_one.mpr ht)).elim), hstep]

private theorem transitionProbOf_of_lowerNeighborhood_singleton {ι : Type*}
    (K : AbstractSimplicialComplex ι) (n : ℕ) [Finite (TauCeti.SetLike.Face K)]
    [Fintype (TransState K n)] [DecidableEq (TransState K n)]
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    {σ_x σ_y τ_x τ_y : K.RealizationCell n}
    (hx : lowerNeighborhood K n σ_x = {τ_x}) (hy : lowerNeighborhood K n σ_y = {τ_y})
    (hx' : LowerAdj K σ_x τ_x) (hy' : LowerAdj K σ_y τ_y) (t : ℕ) :
    transitionProbOf K n enum σ_x σ_y t =
      ‖⟪ket K n σ_y τ_y hy', (walkOpOf K n enum ^ t) (ket K n σ_x τ_x hx')⟫_ℂ‖ ^ 2 := by
  rw [transitionProbOf_def, show (lowerNeighborhood K n σ_x).card = 1 by rw [hx, card_singleton],
    show (lowerNeighborhood K n σ_y).card = 1 by rw [hy, card_singleton]]
  simp only [Nat.cast_one, mul_one, inv_one, one_mul]
  rw [Finset.sum_eq_single ⟨τ_y, hy ▸ mem_singleton_self τ_y⟩
      (fun b _ hb ↦ (hb (Subtype.ext (mem_singleton.mp (hy ▸ b.2)))).elim)
      (fun hm ↦ (hm (mem_attach _ _)).elim),
    Finset.sum_eq_single ⟨τ_x, hx ▸ mem_singleton_self τ_x⟩
      (fun b _ hb ↦ (hb (Subtype.ext (mem_singleton.mp (hx ▸ b.2)))).elim)
      (fun hm ↦ (hm (mem_attach _ _)).elim)]

private theorem longTimeAvg_of_even_odd {ι : Type*} [LinearOrder ι] [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (n : ℕ) [Finite (TauCeti.SetLike.Face K)]
    (σ τ : K.RealizationCell n) (a b : ℝ) (hab : (a + b) / 2 = 1 / 2)
    (hstep : let _ := Fintype.ofFinite (TransState K n)
      ∀ t : ℕ, transitionProb K n σ τ t = if Even t then a else b) :
    let _ := Fintype.ofFinite (TransState K n)
    longTimeAvgTransitionProb K n σ τ = 1 / 2 := by
  intro _
  have hone : Filter.Tendsto (fun T : ℕ ↦ (T : ℂ)⁻¹ * ∑ _t ∈ Finset.Icc 1 T, (1 : ℂ))
      Filter.atTop (nhds 1) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ by
      simp only [sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul, mul_one]
      exact (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))).symm⟩)
  have halt : Filter.Tendsto (fun T : ℕ ↦ (T : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (-1 : ℂ) ^ t)
      Filter.atTop (nhds 0) := by
    have h := tendsto_cesaroExpAvg ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
      ⟨le_rfl, by linarith [Real.pi_pos]⟩
    rw [ite_eq_right_iff.mpr (fun hc ↦ (Real.pi_ne_zero hc).elim)] at h
    refine h.congr fun T ↦ congrArg ((T : ℂ)⁻¹ * ·) (sum_congr rfl fun t _ ↦ ?_)
    rw [Complex.ofReal_zero, sub_zero, show Complex.I * (Real.pi : ℂ) * t =
      (t : ℕ) * (Real.pi * Complex.I) by ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have htend : Filter.Tendsto
      (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (if Even t then a else b))
      Filter.atTop (nhds (1 / 2)) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp
      ((hone.const_mul (((a + b) / 2 : ℝ) : ℂ)).add (halt.const_mul (((a - b) / 2 : ℝ) : ℂ)))
    rw [show ((((a + b) / 2 : ℝ) : ℂ) * 1 + (((a - b) / 2 : ℝ) : ℂ) * 0).re = (a + b) / 2
      by simp] at hre
    rw [← hab]; refine hre.congr fun T ↦ ?_; dsimp only [Function.comp_def]
    rw [← Complex.ofReal_re ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, if Even t then a else b)]
    refine congrArg Complex.re ?_; push_cast
    rw [mul_left_comm _ (T : ℂ)⁻¹, mul_left_comm _ (T : ℂ)⁻¹, ← mul_add, mul_sum, mul_sum,
      ← sum_add_distrib]
    refine congrArg ((T : ℂ)⁻¹ * ·) (sum_congr rfl fun t _ ↦ ?_)
    split_ifs with ht <;>
      [rw [ht.neg_one_pow]; rw [(Nat.not_even_iff_odd.mp ht).neg_one_pow]] <;> ring
  rw [longTimeAvgTransitionProb_def, longTimeAvgTransitionProbOf_def,
    show finiteTimeAvgTransitionProbOf K n (canonicalLowerNeighborEquiv K n) σ τ =
      fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (if Even t then a else b) from by
      ext T; rw [finiteTimeAvgTransitionProbOf_def]; congr 1
      exact sum_congr rfl fun t _ ↦ by rw [← transitionProb_def, hstep t]]
  exact htend.limUnder_eq

end ShiftWalkHelpers

section PathThreeComplex

/-- The `3`-vertex path simplicial complex `P_3` on `Fin 3` with edges `{0, 1}` and
`{1, 2}`. -/
def pathThreeComplex : AbstractSimplicialComplex (Fin 3) where
  faces := {σ : Finset (Fin 3) | σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {1, 2})}
  isRelLowerSet_faces := fun _ ⟨hne, hsub⟩ ↦ ⟨hne, fun _ hτσ hτ ↦
    ⟨hτ, hsub.elim (fun h ↦ Or.inl (hτσ.trans h)) (fun h ↦ Or.inr (hτσ.trans h))⟩⟩
  singleton_mem v := by fin_cases v <;> simp

/-- Membership characterization for `pathThreeComplex`. -/
@[simp] theorem mem_pathThreeComplex_iff {σ : Finset (Fin 3)} :
    σ ∈ pathThreeComplex ↔ σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {1, 2}) := by rfl

/-- The `1`-simplex `{0, 1}` of `pathThreeComplex`. -/
def p3Edge01 : pathThreeComplex.RealizationCell 1 :=
  ⟨⟨{0, 1}, mem_pathThreeComplex_iff.mpr ⟨⟨0, by simp⟩, Or.inl Subset.rfl⟩⟩,
    card_pair (by decide)⟩

/-- The `1`-simplex `{1, 2}` of `pathThreeComplex`. -/
def p3Edge12 : pathThreeComplex.RealizationCell 1 :=
  ⟨⟨{1, 2}, mem_pathThreeComplex_iff.mpr ⟨⟨1, by simp⟩, Or.inr Subset.rfl⟩⟩,
    card_pair (by decide)⟩

/-- Underlying vertex set of `p3Edge01`. -/
@[simp] theorem p3Edge01_val : p3Edge01.1.1 = {0, 1} := by rfl

/-- Underlying vertex set of `p3Edge12`. -/
@[simp] theorem p3Edge12_val : p3Edge12.1.1 = {1, 2} := by rfl

/-- The two edges `p3Edge01` and `p3Edge12` of `P_3` are distinct. -/
theorem p3Edge01_ne_p3Edge12 : p3Edge01 ≠ p3Edge12 := fun h ↦ by
  have hm : (0 : Fin 3) ∈ p3Edge12.1.1 := by rw [← h, p3Edge01_val]; simp
  simp at hm

/-- Every `1`-cell of `pathThreeComplex` equals either `p3Edge01` or `p3Edge12`. -/
theorem pathThreeComplex_cell_one_eq (σ : pathThreeComplex.RealizationCell 1) :
    σ = p3Edge01 ∨ σ = p3Edge12 := by
  obtain ⟨_, hsub⟩ := mem_pathThreeComplex_iff.mp σ.1.2
  rcases hsub with h | h <;> [left; right] <;>
    exact RealizationCell.ext (eq_of_subset_of_card_le h (by rw [σ.2]; decide))

/-- Explicit equivalence identifying `pathThreeComplex.RealizationCell 1` with `Fin 2`. -/
def p3CellOneEquiv : pathThreeComplex.RealizationCell 1 ≃ Fin 2 where
  toFun σ := let _ := Classical.propDecidable; if σ = p3Edge01 then 0 else 1
  invFun i := if i = 0 then p3Edge01 else p3Edge12
  left_inv σ := by
    classical
    rcases pathThreeComplex_cell_one_eq σ with rfl | rfl <;> simp [p3Edge01_ne_p3Edge12.symm]
  right_inv i := by
    classical
    fin_cases i <;> simp [p3Edge01_ne_p3Edge12.symm]

/-- `pathThreeComplex` has no `2`-cells. -/
theorem isEmpty_pathThreeComplex_cell_two : IsEmpty (pathThreeComplex.RealizationCell 2) :=
  ⟨fun γ ↦ by
    obtain ⟨_, hsub⟩ := mem_pathThreeComplex_iff.mp γ.1.2; have hc := γ.2
    rcases hsub with h | h <;>
      exact absurd ((card_le_card h).trans (card_pair (by decide)).le) (by omega)⟩

/-- The edges `p3Edge01` and `p3Edge12` are lower adjacent in `pathThreeComplex`. -/
theorem lowerAdj_p3Edge01_p3Edge12 : LowerAdj pathThreeComplex p3Edge01 p3Edge12 :=
  lowerAdj_succ.mpr ⟨p3Edge01_ne_p3Edge12, RealizationCell.vertex pathThreeComplex 1,
    by simp, by simp⟩

/-- The edges `p3Edge01` and `p3Edge12` are not upper adjacent in `pathThreeComplex`. -/
theorem not_upperAdj_p3Edge01_p3Edge12 : ¬ UpperAdj pathThreeComplex 1 p3Edge01 p3Edge12 :=
  fun ⟨_, γ, _⟩ ↦ isEmpty_pathThreeComplex_cell_two.false γ

/-- The off-diagonal `1`-Hodge Laplacian entry between `p3Edge01` and `p3Edge12` is nonzero. -/
theorem hodgeMatrix_p3Edge01_p3Edge12_ne_zero :
    hodgeMatrix pathThreeComplex 1 p3Edge01 p3Edge12 ≠ 0 :=
  (hodgeMatrix_offDiag_ne_zero_iff pathThreeComplex 0 p3Edge01_ne_p3Edge12).mpr
    ⟨not_upperAdj_p3Edge01_p3Edge12, lowerAdj_p3Edge01_p3Edge12⟩

/-- The lower neighborhood of `p3Edge01` in `pathThreeComplex` is `{p3Edge12}`. -/
theorem lowerNeighborhood_p3Edge01 :
    lowerNeighborhood pathThreeComplex 1 p3Edge01 = {p3Edge12} := by
  ext σ; rw [mem_lowerNeighborhood_iff, mem_singleton]
  exact ⟨fun h ↦ (pathThreeComplex_cell_one_eq σ).resolve_left
    (fun he ↦ lowerAdj_irrefl _ 1 p3Edge01 (he ▸ h)), fun h ↦ h ▸ lowerAdj_p3Edge01_p3Edge12⟩

/-- The lower neighborhood of `p3Edge12` in `pathThreeComplex` is `{p3Edge01}`. -/
theorem lowerNeighborhood_p3Edge12 :
    lowerNeighborhood pathThreeComplex 1 p3Edge12 = {p3Edge01} := by
  ext σ; rw [mem_lowerNeighborhood_iff, mem_singleton]; exact ⟨fun h ↦
    (pathThreeComplex_cell_one_eq σ).resolve_right
      (fun he ↦ lowerAdj_irrefl _ 1 p3Edge12 (he ▸ h)),
    fun h ↦ h ▸ lowerAdj_symm lowerAdj_p3Edge01_p3Edge12⟩

/-- The lower neighborhood of `p3Edge01` has cardinality `1`. -/
theorem card_lowerNeighborhood_p3Edge01 :
    (lowerNeighborhood pathThreeComplex 1 p3Edge01).card = 1 := by
  rw [lowerNeighborhood_p3Edge01, card_singleton]

/-- The lower neighborhood of `p3Edge12` has cardinality `1`. -/
theorem card_lowerNeighborhood_p3Edge12 :
    (lowerNeighborhood pathThreeComplex 1 p3Edge12).card = 1 := by
  rw [lowerNeighborhood_p3Edge12, card_singleton]

/-- Every `1`-cell of `pathThreeComplex` has lower-neighborhood cardinality `1`. -/
theorem card_lowerNeighborhood_pathThreeComplex (σ : pathThreeComplex.RealizationCell 1) :
    (lowerNeighborhood pathThreeComplex 1 σ).card = 1 := by
  rcases pathThreeComplex_cell_one_eq σ with rfl | rfl
  exacts [card_lowerNeighborhood_p3Edge01, card_lowerNeighborhood_p3Edge12]

/-- The total `1`-lower degree of `pathThreeComplex` equals `2`. -/
theorem totalLowerDegree_pathThreeComplex_one : totalLowerDegree pathThreeComplex 1 = 2 := by
  classical
  let _ := Fintype.ofFinite (pathThreeComplex.RealizationCell 1)
  rw [totalLowerDegree_def, Fintype.sum_equiv p3CellOneEquiv _ (fun _ ↦ 1)
    (fun σ ↦ by simp [card_lowerNeighborhood_pathThreeComplex σ])]; simp

/-- The directed translation state `|e₀₁ → e₁₂⟩` in `P_3`. -/
def p3State01 : TransState pathThreeComplex 1 :=
  ⟨(p3Edge01, p3Edge12), lowerAdj_p3Edge01_p3Edge12⟩

/-- The directed translation state `|e₁₂ → e₀₁⟩` in `P_3`. -/
def p3State10 : TransState pathThreeComplex 1 :=
  ⟨(p3Edge12, p3Edge01), lowerAdj_symm lowerAdj_p3Edge01_p3Edge12⟩

/-- Underlying pair of `p3State01`. -/
@[simp] theorem p3State01_val : p3State01.1 = (p3Edge01, p3Edge12) := by rfl

/-- Underlying pair of `p3State10`. -/
@[simp] theorem p3State10_val : p3State10.1 = (p3Edge12, p3Edge01) := by rfl

/-- The two translation states `p3State01` and `p3State10` of `P_3` are distinct. -/
theorem p3State01_ne_p3State10 : p3State01 ≠ p3State10 := fun h ↦
  p3Edge01_ne_p3Edge12 (congrArg (fun e : TransState pathThreeComplex 1 ↦ e.1.1) h)

/-- Every `1`-translation state of `pathThreeComplex` equals `p3State01` or `p3State10`. -/
theorem p3TransState_eq (e : TransState pathThreeComplex 1) : e = p3State01 ∨ e = p3State10 := by
  have hadj := e.2
  rcases pathThreeComplex_cell_one_eq e.1.1 with h1 | h1 <;>
    rcases pathThreeComplex_cell_one_eq e.1.2 with h2 | h2 <;> rw [h1, h2] at hadj
  exacts [absurd hadj (lowerAdj_irrefl _ 1 _), Or.inl (Subtype.ext (Prod.ext h1 h2)),
    Or.inr (Subtype.ext (Prod.ext h1 h2)), absurd hadj (lowerAdj_irrefl _ 1 _)]

/-- On `pathThreeComplex` in dimension `1`, `walkMatrix` equals `shiftMatrix`. -/
theorem walkMatrix_pathThreeComplex_one :
    let _ := Fintype.ofFinite (TransState pathThreeComplex 1)
    walkMatrix pathThreeComplex 1 = shiftMatrix pathThreeComplex 1 := by
  intro _; rw [walkMatrix_eq_walkMatrixOf]
  exact walkMatrixOf_eq_shiftMatrix_of_card_eq_one pathThreeComplex 1
    (canonicalLowerNeighborEquiv pathThreeComplex 1) card_lowerNeighborhood_pathThreeComplex

/-- Explicit non-degenerate eigenbasis `(Φ, θ)` of `walkMatrix pathThreeComplex 1` with
eigenphases `θ p3State01 = 0` and `θ p3State10 = π`. -/
theorem exists_nondegenerate_eigenbasis_pathThreeComplex :
    let _ := Fintype.ofFinite (TransState pathThreeComplex 1)
    ∃ (V : Matrix (TransState pathThreeComplex 1) (TransState pathThreeComplex 1) ℂ)
      (_ : V ∈ Matrix.unitaryGroup (TransState pathThreeComplex 1) ℂ)
      (Φ : OrthonormalBasis (TransState pathThreeComplex 1) ℂ
        (WalkHilbertSpace pathThreeComplex 1))
      (θ : TransState pathThreeComplex 1 → ℝ),
      θ p3State01 = 0 ∧ θ p3State10 = Real.pi ∧ Function.Injective θ ∧
      (∀ k, θ k ∈ Set.Ico 0 (2 * Real.pi)) ∧
      walkMatrix pathThreeComplex 1 =
        V * Matrix.diagonal (fun k ↦ Complex.exp (Complex.I * θ k)) * star V ∧
      (∀ k, Matrix.toEuclideanCLM (𝕜 := ℂ) (walkMatrix pathThreeComplex 1) (Φ k) =
        Complex.exp (Complex.I * θ k) • Φ k) := by
  classical
  intro _
  let c : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let V : Matrix (TransState pathThreeComplex 1) (TransState pathThreeComplex 1) ℂ :=
    Matrix.of fun e₁ e₂ ↦ if e₁ = p3State10 ∧ e₂ = p3State10 then -c else c
  have hc2 : c * c = (2 : ℂ)⁻¹ := by
    dsimp [c]; rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have huniv :
      (Finset.univ : Finset (TransState pathThreeComplex 1)) = {p3State01, p3State10} := by
    ext e; simp only [mem_univ, mem_insert, mem_singleton, true_iff]; exact p3TransState_eq e
  have hV_star : star V = V := by
    ext e₁ e₂; simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      RCLike.star_def, V, Matrix.of_apply]
    by_cases h1 : e₁ = p3State10 <;> by_cases h2 : e₂ = p3State10 <;> simp [c, h1, h2]
  have hV : V ∈ Matrix.unitaryGroup (TransState pathThreeComplex 1) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', hV_star]; ext e₁ e₂
    rw [Matrix.mul_apply, Matrix.one_apply, huniv, sum_pair p3State01_ne_p3State10]
    simp only [V, Matrix.of_apply]
    rcases p3TransState_eq e₁ with rfl | rfl <;> rcases p3TransState_eq e₂ with rfl | rfl <;>
      simp [p3State01_ne_p3State10, p3State01_ne_p3State10.symm, hc2] <;> norm_num
  let b := EuclideanSpace.basisFun (TransState pathThreeComplex 1) ℂ
  let Φ : OrthonormalBasis (TransState pathThreeComplex 1) ℂ
      (WalkHilbertSpace pathThreeComplex 1) :=
    b.map (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨V, hV⟩)
  let θ : TransState pathThreeComplex 1 → ℝ := fun e ↦ if e = p3State01 then 0 else Real.pi
  have hθ0 : θ p3State01 = 0 := by simp [θ]
  have hθ1 : θ p3State10 = Real.pi := by simp [θ, p3State01_ne_p3State10.symm]
  have hθ_inj : Function.Injective θ := fun a b hab ↦ by
    rcases p3TransState_eq a with rfl | rfl <;> rcases p3TransState_eq b with rfl | rfl <;>
      simp [θ, p3State01_ne_p3State10.symm, Real.pi_ne_zero, Real.pi_ne_zero.symm] at hab ⊢
  have hθ_mem : ∀ k, θ k ∈ Set.Ico 0 (2 * Real.pi) := fun k ↦ by
    rcases p3TransState_eq k with rfl | rfl <;>
      simp only [hθ0, hθ1, Set.mem_Ico] <;> constructor <;> linarith [Real.pi_pos]
  have hdiag1 : Complex.exp (Complex.I * Real.pi) = -1 := by rw [mul_comm, Complex.exp_pi_mul_I]
  have hU_eq : walkMatrix pathThreeComplex 1 =
      V * Matrix.diagonal (fun k ↦ Complex.exp (Complex.I * θ k)) * star V := by
    rw [walkMatrix_pathThreeComplex_one, hV_star]; ext e₁ e₂
    rw [Matrix.mul_apply, huniv, sum_pair p3State01_ne_p3State10]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, huniv,
      sum_pair p3State01_ne_p3State10, V, Matrix.of_apply]
    rcases p3TransState_eq e₁ with rfl | rfl <;> rcases p3TransState_eq e₂ with rfl | rfl <;>
      first
      | (rw [shiftMatrix_apply_of_ne _ _ (by simp [p3Edge01_ne_p3Edge12,
          p3Edge01_ne_p3Edge12.symm])]
         simp [θ, p3State01_ne_p3State10, p3State01_ne_p3State10.symm, hdiag1]; done)
      | (rw [shiftMatrix_apply_swap _ _ rfl rfl]
         simp [θ, p3State01_ne_p3State10, p3State01_ne_p3State10.symm, hdiag1, hc2]; norm_num)
  have heig (k : TransState pathThreeComplex 1) :
      Matrix.toEuclideanCLM (𝕜 := ℂ) (walkMatrix pathThreeComplex 1) (Φ k) =
        Complex.exp (Complex.I * θ k) • Φ k := by
    have hΦk : Φ k = Matrix.toEuclideanCLM (𝕜 := ℂ) V (b k) := by
      change Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨V, hV⟩ _ = _
      rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanCLM_apply]; rfl
    have hdiag : Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.diagonal (fun j ↦ Complex.exp (Complex.I * θ j))) (b k) =
        Complex.exp (Complex.I * θ k) • b k := by
      ext j; simp only [Matrix.toEuclideanCLM_apply_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, b, EuclideanSpace.basisFun_apply, Matrix.diagonal_apply, PiLp.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      by_cases hkj : j = k <;> simp [hkj]
    rw [hU_eq, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      show Matrix.toEuclideanCLM (𝕜 := ℂ) (star V) (Φ k) = b k by
        rw [hΦk, ← mul_apply_eq_comp, ← map_mul,
          Matrix.mem_unitaryGroup_iff'.mp hV, map_one, one_apply_eq_self],
      hdiag, map_smul, hΦk]
  exact ⟨V, hV, Φ, θ, hθ0, hθ1, hθ_inj, hθ_mem, hU_eq, heig⟩

private theorem p3_transitionProb_eq (t : ℕ) :
    let _ := Fintype.ofFinite (TransState pathThreeComplex 1)
    transitionProb pathThreeComplex 1 p3Edge01 p3Edge12 t = if Even t then 0 else 1 := by
  classical
  intro _
  rw [transitionProb_def, transitionProbOf_of_lowerNeighborhood_singleton pathThreeComplex 1 _
    lowerNeighborhood_p3Edge01 lowerNeighborhood_p3Edge12
    lowerAdj_p3Edge01_p3Edge12 (lowerAdj_symm lowerAdj_p3Edge01_p3Edge12), ← walkOp_def,
    walkOp_pow_ket_of_walkMatrix_eq_shift pathThreeComplex 1 walkMatrix_pathThreeComplex_one]
  split_ifs <;> rw [ket_orthonormal] <;> simp [p3Edge01_ne_p3Edge12]

/-- At step `t = 1`, the quantum walk on `P_3` transfers all probability from `e₀₁` to `e₁₂`. -/
theorem transitionProb_pathThreeComplex_one_step_one :
    let _ := Fintype.ofFinite (TransState pathThreeComplex 1)
    transitionProb pathThreeComplex 1 p3Edge01 p3Edge12 1 = 1 := by
  intro _; rw [p3_transitionProb_eq]; simp

/-- At step `t = 2`, the quantum walk on `P_3` returns to `e₀₁`, so the transition probability to
`e₁₂` is `0`. -/
theorem transitionProb_pathThreeComplex_one_step_two :
    let _ := Fintype.ofFinite (TransState pathThreeComplex 1)
    transitionProb pathThreeComplex 1 p3Edge01 p3Edge12 2 = 0 := by
  intro _; rw [p3_transitionProb_eq]; simp

/-- On `P_3`, the long-time average transition probability from `p3Edge01` to `p3Edge12` equals
`1 / 2`. -/
theorem longTimeAvgTransitionProb_pathThreeComplex_one :
    let _ := Fintype.ofFinite (TransState pathThreeComplex 1)
    longTimeAvgTransitionProb pathThreeComplex 1 p3Edge01 p3Edge12 = 1 / 2 :=
  longTimeAvg_of_even_odd pathThreeComplex 1 p3Edge01 p3Edge12 0 1
    (by norm_num) p3_transitionProb_eq

/-- Joint non-vacuity theorem for the non-degenerate spectral decomposition of the quantum walk
on `pathThreeComplex`. -/
theorem joint_nonvacuity_nondegenerate_walk :
    ∃ (ι : Type) (_ : LinearOrder ι) (K : AbstractSimplicialComplex ι)
      (_ : Finite (TauCeti.SetLike.Face K))
      (_ : Fintype (TransState K 1)) (_ : DecidableEq (TransState K 1))
      (σ_x σ_y : K.RealizationCell 1),
      0 < totalLowerDegree K 1 ∧
      (lowerNeighborhood K 1 σ_x).Nonempty ∧
      (lowerNeighborhood K 1 σ_y).Nonempty ∧
      hodgeMatrix K 1 σ_x σ_y ≠ 0 ∧
      ∃ (V : Matrix (TransState K 1) (TransState K 1) ℂ)
        (_ : V ∈ Matrix.unitaryGroup (TransState K 1) ℂ)
        (Φ : OrthonormalBasis (TransState K 1) ℂ (WalkHilbertSpace K 1))
        (θ : TransState K 1 → ℝ),
        (∀ k, θ k ∈ Set.Ico 0 (2 * Real.pi)) ∧ Function.Injective θ ∧
        walkMatrix K 1 = V * Matrix.diagonal (fun k ↦ Complex.exp (Complex.I * θ k)) * star V ∧
        (∀ k, Matrix.toEuclideanCLM (𝕜 := ℂ) (walkMatrix K 1) (Φ k) =
          Complex.exp (Complex.I * θ k) • Φ k) ∧
        longTimeAvgTransitionProb K 1 σ_x σ_y = spectralTransitionProbOf K 1 σ_x σ_y Φ θ := by
  let hF := Fintype.ofFinite (TransState pathThreeComplex 1)
  obtain ⟨V, hV, Φ, θ, _, _, hθ_inj, hθ_mem, hU_eq, heig⟩ :=
    exists_nondegenerate_eigenbasis_pathThreeComplex
  refine ⟨Fin 3, inferInstance, pathThreeComplex, inferInstance, hF, inferInstance,
    p3Edge01, p3Edge12, by rw [totalLowerDegree_pathThreeComplex_one]; omega,
    by rw [lowerNeighborhood_p3Edge01]; exact singleton_nonempty _,
    by rw [lowerNeighborhood_p3Edge12]; exact singleton_nonempty _,
    hodgeMatrix_p3Edge01_p3Edge12_ne_zero, V, hV, Φ, θ, hθ_mem, hθ_inj, hU_eq, heig, ?_⟩
  rw [longTimeAvgTransitionProb_def]
  exact longTimeAvgTransitionProbOf_eq_spectral pathThreeComplex 1
    (canonicalLowerNeighborEquiv pathThreeComplex 1) p3Edge01 p3Edge12 Φ θ hθ_mem fun k ↦ by
      rw [← walkMatrix_eq_walkMatrixOf]; exact heig k

end PathThreeComplex

section CircleAndFilledTriangle

/-- Any two distinct `1`-cells of `standardSuccSimplexBoundary 1` are lower adjacent. -/
theorem lowerAdj_standardSuccSimplexBoundary_one_iff
    {σ σ' : (standardSuccSimplexBoundary 1).RealizationCell 1} :
    LowerAdj (standardSuccSimplexBoundary 1) σ σ' ↔ σ ≠ σ' := by
  refine ⟨fun h heq ↦ lowerAdj_irrefl _ 1 σ' (heq ▸ h), fun hne ↦ ?_⟩
  have hinter : 1 ≤ (σ.1.1 ∩ σ'.1.1).card := by
    have := (card_le_univ (σ.1.1 ∪ σ'.1.1)).trans_eq (card_fin 3)
    have := card_union_add_card_inter σ.1.1 σ'.1.1
    have := σ.2; have := σ'.2; omega
  obtain ⟨v, hv⟩ := card_pos.mp hinter; rw [mem_inter] at hv
  exact lowerAdj_succ.mpr ⟨hne, RealizationCell.vertex (standardSuccSimplexBoundary 1) v,
    by simpa using hv.1, by simpa using hv.2⟩

/-- Total `1`-lower degree of the hollow triangle `S^1_3 = standardSuccSimplexBoundary 1` is
`6`. -/
theorem totalLowerDegree_standardSuccSimplexBoundary_one :
    totalLowerDegree (standardSuccSimplexBoundary 1) 1 = 6 := by
  classical
  let _ := Fintype.ofFinite ((standardSuccSimplexBoundary 1).RealizationCell 1)
  let e : (standardSuccSimplexBoundary 1).RealizationCell 1 ≃
      (Finset.univ : Finset (Fin 3)).powersetCard 2 :=
    { toFun := fun σ ↦ ⟨σ.1.1, mem_powersetCard.mpr ⟨subset_univ _, σ.2⟩⟩
      invFun := fun s ↦ let hs := mem_powersetCard.mp s.2
        ⟨⟨s.1, mem_standardSuccSimplexBoundary_iff.mpr ⟨card_pos.mp (by rw [hs.2]; omega),
          Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun heq ↦ by
            have hc := congrArg card heq; rw [hs.2, card_fin] at hc; omega⟩⟩⟩, hs.2⟩
      left_inv := fun _ ↦ RealizationCell.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hcard : Fintype.card ((standardSuccSimplexBoundary 1).RealizationCell 1) = 3 := by
    rw [Fintype.card_congr e, Fintype.card_coe, card_powersetCard, card_fin]; decide
  have hnb (σ : (standardSuccSimplexBoundary 1).RealizationCell 1) :
      (lowerNeighborhood (standardSuccSimplexBoundary 1) 1 σ).card = 2 := by
    rw [show lowerNeighborhood (standardSuccSimplexBoundary 1) 1 σ = univ.erase σ from by
      ext σ'; rw [mem_lowerNeighborhood_iff, mem_erase,
        lowerAdj_standardSuccSimplexBoundary_one_iff, and_iff_left (mem_univ _), ne_comm],
      card_erase_of_mem (mem_univ σ), card_univ, hcard]
  rw [totalLowerDegree_def]; simp_rw [hnb]; rw [sum_const, card_univ, hcard, smul_eq_mul]

/-- The simplicial modularity of `S^1_3 = standardSuccSimplexBoundary 1` with respect to its
`1`-down community partition vanishes. -/
theorem simplicialModularity_standardSuccSimplexBoundary_one :
    let _ := Fintype.ofFinite ((standardSuccSimplexBoundary 1).RealizationCell 1)
    simplicialModularity (standardSuccSimplexBoundary 1) 1
      (downCommunityFinpartition (standardSuccSimplexBoundary 1) 1) = 0 := by
  intro _
  let σ₀ : (standardSuccSimplexBoundary 1).RealizationCell 1 :=
    ⟨⟨{0, 1}, mem_standardSuccSimplexBoundary_iff.mpr ⟨⟨0, by simp⟩,
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,
        fun h ↦ by have := congrArg card h; simp at this⟩⟩⟩, card_pair (by decide)⟩
  have hne : (Finset.univ : Finset ((standardSuccSimplexBoundary 1).RealizationCell 1)) ≠ ∅ :=
    Nonempty.ne_empty ⟨σ₀, mem_univ σ₀⟩
  have hconn (σ σ' : (standardSuccSimplexBoundary 1).RealizationCell 1) :
      (lowerAdjGraph (standardSuccSimplexBoundary 1) 1).Reachable σ σ' := by
    by_cases h : σ = σ'
    · subst h; rfl
    · exact SimpleGraph.Adj.reachable ((lowerAdjGraph_adj _ 1 σ σ').mpr
        (lowerAdj_standardSuccSimplexBoundary_one_iff.mpr h))
  rw [show downCommunityFinpartition (standardSuccSimplexBoundary 1) 1 =
      Finpartition.indiscrete hne from by
    apply Finpartition.ext; ext s
    rw [mem_parts_downCommunityFinpartition_iff, Finpartition.indiscrete_parts, mem_singleton]
    refine ⟨fun ⟨π, hπ⟩ ↦ Finset.coe_injective (by
      rw [hπ, coe_univ]; ext σ; simp only [Set.mem_univ, iff_true]
      obtain ⟨σ₁, hσ₁⟩ := π.nonempty_supp
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hσ₁ ⊢
      exact (SimpleGraph.ConnectedComponent.sound (hconn σ σ₁)).trans hσ₁),
      fun h ↦ h ▸ ⟨(lowerAdjGraph (standardSuccSimplexBoundary 1) 1).connectedComponentMk σ₀, by
        ext σ; simp only [coe_univ, Set.mem_univ, SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.eq, true_iff]; exact hconn σ σ₀⟩⟩]
  exact simplicialModularity_indiscrete (standardSuccSimplexBoundary 1) 1 hne
    (by rw [totalLowerDegree_standardSuccSimplexBoundary_one]; omega)

/-- The `1`-simplex `{0, 1}` of the filled triangle `Δ^2 = ⊤` on `Fin 3`. -/
def triEdge01 : (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell 1 :=
  ⟨⟨{0, 1}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr ⟨0, by simp⟩⟩,
    card_pair (by decide)⟩

/-- The `1`-simplex `{1, 2}` of the filled triangle `Δ^2 = ⊤` on `Fin 3`. -/
def triEdge12 : (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell 1 :=
  ⟨⟨{1, 2}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr ⟨1, by simp⟩⟩,
    card_pair (by decide)⟩

/-- Underlying vertex set of `triEdge01`. -/
@[simp] theorem triEdge01_val : triEdge01.1.1 = {0, 1} := by rfl

/-- Underlying vertex set of `triEdge12`. -/
@[simp] theorem triEdge12_val : triEdge12.1.1 = {1, 2} := by rfl

/-- The two `1`-cells `triEdge01` and `triEdge12` of `⊤` on `Fin 3` are distinct. -/
theorem triEdge01_ne_triEdge12 : triEdge01 ≠ triEdge12 := fun h ↦ by
  have hm : (0 : Fin 3) ∈ triEdge12.1.1 := by rw [← h, triEdge01_val]; simp
  simp at hm

/-- In the filled triangle `Δ^2 = ⊤`, `triEdge01` and `triEdge12` are upper adjacent. -/
theorem upperAdj_triEdge01_triEdge12 :
    UpperAdj (⊤ : AbstractSimplicialComplex (Fin 3)) 1 triEdge01 triEdge12 :=
  ⟨triEdge01_ne_triEdge12,
    ⟨⟨univ, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr univ_nonempty⟩, by simp⟩,
    subset_univ _, subset_univ _⟩

/-- In the filled triangle `Δ^2 = ⊤`, `triEdge01` and `triEdge12` are lower adjacent. -/
theorem lowerAdj_triEdge01_triEdge12 :
    LowerAdj (⊤ : AbstractSimplicialComplex (Fin 3)) triEdge01 triEdge12 :=
  upperAdj_imp_lowerAdj upperAdj_triEdge01_triEdge12

/-- In the filled triangle `Δ^2 = ⊤`, the off-diagonal `1`-Hodge Laplacian entry between
`triEdge01` and `triEdge12` vanishes. -/
theorem hodgeMatrix_triEdge01_triEdge12_eq_zero :
    hodgeMatrix (⊤ : AbstractSimplicialComplex (Fin 3)) 1 triEdge01 triEdge12 = 0 := by
  by_contra hne
  exact ((hodgeMatrix_offDiag_ne_zero_iff (⊤ : AbstractSimplicialComplex (Fin 3)) 0
    triEdge01_ne_triEdge12).mp hne).1 upperAdj_triEdge01_triEdge12

/-- Under up/down community duality `ζ = upDownCommunityEquiv`, the `1`-down community of
`triEdge01` in `Δ^2 = ⊤` maps to the unique `0`-up community supported on all vertices
`Set.univ`. -/
theorem upDownCommunityEquiv_top_fin_three_supp :
    ((upDownCommunityEquiv (⊤ : AbstractSimplicialComplex (Fin 3)) 0
      ((lowerAdjGraph (⊤ : AbstractSimplicialComplex (Fin 3)) 1).connectedComponentMk
        triEdge01)).1).supp = Set.univ := by
  rw [upDownCommunityEquiv_supp]; ext τ; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rw [show τ.1.1 = {τ.vertexEmbedding 0} by
    conv_lhs => rw [τ.eq_vertex, RealizationCell.vertex_val]]
  generalize τ.vertexEmbedding 0 = v; fin_cases v
  exacts [⟨triEdge01, rfl, by simp⟩, ⟨triEdge01, rfl, by simp⟩, ⟨triEdge12,
    (by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      exact SimpleGraph.Adj.reachable ((lowerAdjGraph_adj _ 1 _ _).mpr
        (lowerAdj_symm lowerAdj_triEdge01_triEdge12))), by simp⟩]

end CircleAndFilledTriangle

section DisjointPathsComplex

/-- Disconnected two-path complex `P_3 ⊔ P_3` on `Fin 6` with edges `{0, 1}`, `{1, 2}`, `{3, 4}`,
and `{4, 5}`. -/
def disjointPathsComplex : AbstractSimplicialComplex (Fin 6) where
  faces := {σ : Finset (Fin 6) | σ.Nonempty ∧
    (σ ⊆ {0, 1} ∨ σ ⊆ {1, 2} ∨ σ ⊆ {3, 4} ∨ σ ⊆ {4, 5})}
  isRelLowerSet_faces := fun _ ⟨hne, hsub⟩ ↦ ⟨hne, fun _ hτσ hτ ↦ ⟨hτ, by
    rcases hsub with h | h | h | h
    exacts [Or.inl (hτσ.trans h), Or.inr (Or.inl (hτσ.trans h)),
      Or.inr (Or.inr (Or.inl (hτσ.trans h))), Or.inr (Or.inr (Or.inr (hτσ.trans h)))]⟩⟩
  singleton_mem v := by fin_cases v <;> simp

/-- A nonempty finite subset of `Fin 6` is a face of `disjointPathsComplex` iff it lies in one
of the four edges `{0, 1}`, `{1, 2}`, `{3, 4}`, `{4, 5}`. -/
@[simp] theorem mem_disjointPathsComplex_iff {σ : Finset (Fin 6)} :
    σ ∈ disjointPathsComplex ↔
      σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {1, 2} ∨ σ ⊆ {3, 4} ∨ σ ⊆ {4, 5}) := by rfl

/-- Edge `{0, 1}` of `disjointPathsComplex`. -/
def dpEdge01 : disjointPathsComplex.RealizationCell 1 :=
  ⟨⟨{0, 1}, mem_disjointPathsComplex_iff.mpr ⟨⟨0, by simp⟩, Or.inl Subset.rfl⟩⟩,
    card_pair (by decide)⟩

/-- Edge `{1, 2}` of `disjointPathsComplex`. -/
def dpEdge12 : disjointPathsComplex.RealizationCell 1 :=
  ⟨⟨{1, 2}, mem_disjointPathsComplex_iff.mpr ⟨⟨1, by simp⟩, Or.inr (Or.inl Subset.rfl)⟩⟩,
    card_pair (by decide)⟩

/-- Edge `{3, 4}` of `disjointPathsComplex`. -/
def dpEdge34 : disjointPathsComplex.RealizationCell 1 :=
  ⟨⟨{3, 4}, mem_disjointPathsComplex_iff.mpr ⟨⟨3, by simp⟩,
    Or.inr (Or.inr (Or.inl Subset.rfl))⟩⟩, card_pair (by decide)⟩

/-- Edge `{4, 5}` of `disjointPathsComplex`. -/
def dpEdge45 : disjointPathsComplex.RealizationCell 1 :=
  ⟨⟨{4, 5}, mem_disjointPathsComplex_iff.mpr ⟨⟨4, by simp⟩,
    Or.inr (Or.inr (Or.inr Subset.rfl))⟩⟩, card_pair (by decide)⟩

/-- Underlying vertex set of `dpEdge01`. -/
@[simp] theorem dpEdge01_val : dpEdge01.1.1 = {0, 1} := by rfl

/-- Underlying vertex set of `dpEdge12`. -/
@[simp] theorem dpEdge12_val : dpEdge12.1.1 = {1, 2} := by rfl

/-- Underlying vertex set of `dpEdge34`. -/
@[simp] theorem dpEdge34_val : dpEdge34.1.1 = {3, 4} := by rfl

/-- Underlying vertex set of `dpEdge45`. -/
@[simp] theorem dpEdge45_val : dpEdge45.1.1 = {4, 5} := by rfl

/-- The four `1`-cells of `disjointPathsComplex` are `dpEdge01`, `dpEdge12`, `dpEdge34`, and
`dpEdge45`. -/
theorem disjointPathsComplex_cell_one_eq (σ : disjointPathsComplex.RealizationCell 1) :
    σ = dpEdge01 ∨ σ = dpEdge12 ∨ σ = dpEdge34 ∨ σ = dpEdge45 := by
  obtain ⟨_, hsub⟩ := mem_disjointPathsComplex_iff.mp σ.1.2
  have hc {a b : Fin 6} (h : σ.1.1 ⊆ {a, b}) : σ.1.1 = {a, b} :=
    eq_of_subset_of_card_le h (by rw [σ.2]; exact (card_insert_le _ _).trans (by simp))
  rcases hsub with h | h | h | h
  exacts [Or.inl (RealizationCell.ext (hc h)), Or.inr (Or.inl (RealizationCell.ext (hc h))),
    Or.inr (Or.inr (Or.inl (RealizationCell.ext (hc h)))),
    Or.inr (Or.inr (Or.inr (RealizationCell.ext (hc h))))]

/-- Explicit equivalence identifying `disjointPathsComplex.RealizationCell 1` with `Fin 4`. -/
def dpCellOneEquiv : disjointPathsComplex.RealizationCell 1 ≃ Fin 4 where
  toFun σ := let _ := Classical.propDecidable
    if (0 : Fin 6) ∈ σ.1.1 then 0 else if (2 : Fin 6) ∈ σ.1.1 then 1
    else if (3 : Fin 6) ∈ σ.1.1 then 2 else 3
  invFun | 0 => dpEdge01 | 1 => dpEdge12 | 2 => dpEdge34 | 3 => dpEdge45
  left_inv σ := by
    classical
    rcases disjointPathsComplex_cell_one_eq σ with rfl | rfl | rfl | rfl <;> simp
  right_inv i := by
    classical
    fin_cases i <;> simp

private theorem dpEdge_ne {a b : disjointPathsComplex.RealizationCell 1}
    (h : dpCellOneEquiv a ≠ dpCellOneEquiv b) : a ≠ b :=
  fun he ↦ h (congrArg dpCellOneEquiv he)

/-- The edges `dpEdge01` and `dpEdge12` are lower adjacent in `disjointPathsComplex`. -/
theorem lowerAdj_dpEdge01_dpEdge12 : LowerAdj disjointPathsComplex dpEdge01 dpEdge12 :=
  lowerAdj_succ.mpr ⟨dpEdge_ne (by simp [dpCellOneEquiv]),
    RealizationCell.vertex disjointPathsComplex 1, by simp, by simp⟩

/-- The edges `dpEdge34` and `dpEdge45` are lower adjacent in `disjointPathsComplex`. -/
theorem lowerAdj_dpEdge34_dpEdge45 : LowerAdj disjointPathsComplex dpEdge34 dpEdge45 :=
  lowerAdj_succ.mpr ⟨dpEdge_ne (by simp [dpCellOneEquiv]),
    RealizationCell.vertex disjointPathsComplex 4, by simp, by simp⟩

private theorem lowerNeighborhood_dpEdge_eq {a b : disjointPathsComplex.RealizationCell 1}
    (hab : LowerAdj disjointPathsComplex a b)
    (hdisj : ∀ τ, τ ≠ a → τ ≠ b → Disjoint a.1.1 τ.1.1) :
    lowerNeighborhood disjointPathsComplex 1 a = {b} := by
  ext τ; rw [mem_lowerNeighborhood_iff, mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hab⟩
  rcases lowerAdj_succ.mp h with ⟨hne, γ, h1, h2⟩; by_contra hnb
  have hv : γ.vertexEmbedding 0 ∈ a.1.1 ∩ τ.1.1 :=
    mem_inter.mpr ⟨h1 (by rw [γ.eq_vertex, RealizationCell.vertex_val]; simp),
      h2 (by rw [γ.eq_vertex, RealizationCell.vertex_val]; simp)⟩
  exact notMem_empty _ (Finset.disjoint_iff_inter_eq_empty.mp (hdisj τ hne.symm hnb) ▸ hv)

/-- The lower neighborhood of `dpEdge01` is `{dpEdge12}`. -/
theorem lowerNeighborhood_dpEdge01 :
    lowerNeighborhood disjointPathsComplex 1 dpEdge01 = {dpEdge12} :=
  lowerNeighborhood_dpEdge_eq lowerAdj_dpEdge01_dpEdge12 fun τ h1 h2 ↦ by
    rcases disjointPathsComplex_cell_one_eq τ with rfl | rfl | rfl | rfl <;>
      first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact disjoint_left.mpr (by simp)

/-- The lower neighborhood of `dpEdge12` is `{dpEdge01}`. -/
theorem lowerNeighborhood_dpEdge12 :
    lowerNeighborhood disjointPathsComplex 1 dpEdge12 = {dpEdge01} :=
  lowerNeighborhood_dpEdge_eq (lowerAdj_symm lowerAdj_dpEdge01_dpEdge12) fun τ h1 h2 ↦ by
    rcases disjointPathsComplex_cell_one_eq τ with rfl | rfl | rfl | rfl <;>
      first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact disjoint_left.mpr (by simp)

/-- The lower neighborhood of `dpEdge34` is `{dpEdge45}`. -/
theorem lowerNeighborhood_dpEdge34 :
    lowerNeighborhood disjointPathsComplex 1 dpEdge34 = {dpEdge45} :=
  lowerNeighborhood_dpEdge_eq lowerAdj_dpEdge34_dpEdge45 fun τ h1 h2 ↦ by
    rcases disjointPathsComplex_cell_one_eq τ with rfl | rfl | rfl | rfl <;>
      first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact disjoint_left.mpr (by simp)

/-- The lower neighborhood of `dpEdge45` is `{dpEdge34}`. -/
theorem lowerNeighborhood_dpEdge45 :
    lowerNeighborhood disjointPathsComplex 1 dpEdge45 = {dpEdge34} :=
  lowerNeighborhood_dpEdge_eq (lowerAdj_symm lowerAdj_dpEdge34_dpEdge45) fun τ h1 h2 ↦ by
    rcases disjointPathsComplex_cell_one_eq τ with rfl | rfl | rfl | rfl <;>
      first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact disjoint_left.mpr (by simp)

/-- Every `1`-cell of `disjointPathsComplex` has lower-neighborhood cardinality `1`. -/
theorem card_lowerNeighborhood_disjointPathsComplex (σ : disjointPathsComplex.RealizationCell 1) :
    (lowerNeighborhood disjointPathsComplex 1 σ).card = 1 := by
  rcases disjointPathsComplex_cell_one_eq σ with rfl | rfl | rfl | rfl <;>
    first | rw [lowerNeighborhood_dpEdge01, card_singleton] |
      rw [lowerNeighborhood_dpEdge12, card_singleton] |
      rw [lowerNeighborhood_dpEdge34, card_singleton] |
      rw [lowerNeighborhood_dpEdge45, card_singleton]

/-- Total `1`-lower degree of `disjointPathsComplex` equals `4`. -/
theorem totalLowerDegree_disjointPathsComplex_one :
    totalLowerDegree disjointPathsComplex 1 = 4 := by
  classical
  let _ := Fintype.ofFinite (disjointPathsComplex.RealizationCell 1)
  rw [totalLowerDegree_def, Fintype.sum_equiv dpCellOneEquiv _ (fun _ ↦ 1)
    (fun σ ↦ by simp [card_lowerNeighborhood_disjointPathsComplex σ])]; simp

private theorem lowerConnected_pair_iff {a b : disjointPathsComplex.RealizationCell 1}
    (hadj : LowerAdj disjointPathsComplex a b)
    (ha : lowerNeighborhood disjointPathsComplex 1 a = {b})
    (hb : lowerNeighborhood disjointPathsComplex 1 b = {a})
    {σ τ : disjointPathsComplex.RealizationCell 1} (hσ : σ = a ∨ σ = b) :
    LowerConnected disjointPathsComplex 1 σ τ ↔ τ = a ∨ τ = b := by
  rw [lowerConnected_iff]
  constructor
  · intro ⟨w⟩
    induction w with
    | nil => exact hσ
    | @cons x y z hxy _ ih =>
      have hy := (mem_lowerNeighborhood_iff _ 1 x y).mpr ((lowerAdjGraph_adj _ 1 x y).mp hxy)
      rcases hσ with rfl | rfl
      · rw [ha, mem_singleton] at hy; exact ih (Or.inr hy)
      · rw [hb, mem_singleton] at hy; exact ih (Or.inl hy)
  · intro hτ
    have hab := SimpleGraph.Adj.reachable ((lowerAdjGraph_adj _ 1 a b).mpr hadj)
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
      first | exact SimpleGraph.Reachable.refl _ | exact hab | exact hab.symm

/-- The `1`-simplices `dpEdge01` and `dpEdge34` lie in distinct `1`-lower communities of
`disjointPathsComplex`. -/
theorem not_lowerConnected_dpEdge01_dpEdge34 :
    ¬ LowerConnected disjointPathsComplex 1 dpEdge01 dpEdge34 := by
  rw [lowerConnected_pair_iff lowerAdj_dpEdge01_dpEdge12 lowerNeighborhood_dpEdge01
    lowerNeighborhood_dpEdge12 (Or.inl rfl)]
  rintro (h | h) <;> exact dpEdge_ne (by simp [dpCellOneEquiv]) h.symm

/-- The `1`-simplicial modularity of `disjointPathsComplex` with respect to its `1`-down
community partition equals `1 / 2`. -/
theorem simplicialModularity_disjointPathsComplex_one :
    let _ := Fintype.ofFinite (disjointPathsComplex.RealizationCell 1)
    simplicialModularity disjointPathsComplex 1
      (downCommunityFinpartition disjointPathsComplex 1) = 1 / 2 := by
  classical
  intro _
  let P := downCommunityFinpartition disjointPathsComplex 1
  let πL : Finset (disjointPathsComplex.RealizationCell 1) := {dpEdge01, dpEdge12}
  let πR : Finset (disjointPathsComplex.RealizationCell 1) := {dpEdge34, dpEdge45}
  have hπ_ne : πL ≠ πR := fun h ↦ by
    have hmem : dpEdge01 ∈ πR := h ▸ mem_insert_self _ _
    simp only [πR, mem_insert, mem_singleton] at hmem
    exact hmem.elim (dpEdge_ne (by simp [dpCellOneEquiv])) (dpEdge_ne (by simp [dpCellOneEquiv]))
  have hpartL : P.part dpEdge01 = πL := by
    ext τ; rw [mem_part_downCommunityFinpartition_iff,
      lowerConnected_pair_iff lowerAdj_dpEdge01_dpEdge12 lowerNeighborhood_dpEdge01
        lowerNeighborhood_dpEdge12 (Or.inl rfl)]; simp [πL]
  have hpartR : P.part dpEdge34 = πR := by
    ext τ; rw [mem_part_downCommunityFinpartition_iff,
      lowerConnected_pair_iff lowerAdj_dpEdge34_dpEdge45 lowerNeighborhood_dpEdge34
        lowerNeighborhood_dpEdge45 (Or.inl rfl)]; simp [πR]
  have hparts : P.parts = {πL, πR} := by
    ext s; simp only [mem_insert, mem_singleton]; constructor
    · intro hs; obtain ⟨σ, hσ⟩ := P.nonempty_of_mem_parts hs; rw [← P.part_eq_of_mem hs hσ]
      rcases disjointPathsComplex_cell_one_eq σ with rfl | rfl | rfl | rfl
      exacts [Or.inl hpartL,
        Or.inl (P.part_eq_of_mem (hpartL ▸ P.part_mem.mpr (mem_univ _)) (by simp [πL])),
        Or.inr hpartR,
        Or.inr (P.part_eq_of_mem (hpartR ▸ P.part_mem.mpr (mem_univ _)) (by simp [πR]))]
    · rintro (rfl | rfl)
      exacts [hpartL ▸ P.part_mem.mpr (mem_univ _), hpartR ▸ P.part_mem.mpr (mem_univ _)]
  have hsum_pair {a b : disjointPathsComplex.RealizationCell 1}
      (hab : LowerAdj disjointPathsComplex a b) :
      ∑ σ ∈ ({a, b} : Finset _), ∑ σ' ∈ ({a, b} : Finset _),
        modularityMatrix disjointPathsComplex 1 σ σ' = 1 := by
    have hne : a ≠ b := fun he ↦ lowerAdj_irrefl disjointPathsComplex 1 a (he ▸ hab)
    rw [sum_pair hne]; simp_rw [sum_pair hne, modularityMatrix_apply_ite,
      card_lowerNeighborhood_disjointPathsComplex, totalLowerDegree_disjointPathsComplex_one]
    rw [ite_eq_right_iff.mpr (fun h ↦ (lowerAdj_irrefl _ 1 a h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hab).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h (lowerAdj_symm hab)).elim),
      ite_eq_right_iff.mpr (fun h ↦ (lowerAdj_irrefl _ 1 b h).elim)]; norm_num
  rw [simplicialModularity_eq_sum, totalLowerDegree_disjointPathsComplex_one, hparts, sum_pair
    hπ_ne, hsum_pair lowerAdj_dpEdge01_dpEdge12, hsum_pair lowerAdj_dpEdge34_dpEdge45]; norm_num

/-- Positivity of `1`-simplicial modularity on `disjointPathsComplex`. -/
theorem simplicialModularity_disjointPathsComplex_one_pos :
    let _ := Fintype.ofFinite (disjointPathsComplex.RealizationCell 1)
    0 < simplicialModularity disjointPathsComplex 1
      (downCommunityFinpartition disjointPathsComplex 1) := by
  intro _; rw [simplicialModularity_disjointPathsComplex_one]; norm_num

/-- The long-time average transition probability between `dpEdge01` and `dpEdge34` in `P_3 ⊔ P_3`
vanishes. -/
theorem longTimeAvgTransitionProb_disjointPathsComplex_cross :
    let _ := Fintype.ofFinite (TransState disjointPathsComplex 1)
    longTimeAvgTransitionProb disjointPathsComplex 1 dpEdge01 dpEdge34 = 0 := by
  intro _; rw [longTimeAvgTransitionProb_def]
  exact longTimeAvgTransitionProbOf_eq_zero_of_not_lowerConnected disjointPathsComplex 1
    (canonicalLowerNeighborEquiv disjointPathsComplex 1) not_lowerConnected_dpEdge01_dpEdge34

/-- The quantum walk community criterion rejects `dpEdge34` from the community of `dpEdge01`. -/
theorem not_inQuantumWalkCommunity_disjointPathsComplex_cross :
    let _ := Fintype.ofFinite (TransState disjointPathsComplex 1)
    ¬ inQuantumWalkCommunity disjointPathsComplex 1 dpEdge01 dpEdge34 := by
  intro _; rw [inQuantumWalkCommunity_def]
  exact not_inQuantumWalkCommunity_of_not_lowerConnected disjointPathsComplex 1
    (canonicalLowerNeighborEquiv disjointPathsComplex 1)
    (by rw [totalLowerDegree_disjointPathsComplex_one]; omega)
    not_lowerConnected_dpEdge01_dpEdge34

/-- The long-time average return probability at `dpEdge01` in `P_3 ⊔ P_3` equals `1 / 2`. -/
theorem longTimeAvgTransitionProb_disjointPathsComplex_self :
    let _ := Fintype.ofFinite (TransState disjointPathsComplex 1)
    longTimeAvgTransitionProb disjointPathsComplex 1 dpEdge01 dpEdge01 = 1 / 2 := by
  refine longTimeAvg_of_even_odd disjointPathsComplex 1 dpEdge01 dpEdge01 1 0 (by norm_num) ?_
  classical
  intro _ t
  rw [transitionProb_def, transitionProbOf_of_lowerNeighborhood_singleton
    disjointPathsComplex 1 _ lowerNeighborhood_dpEdge01 lowerNeighborhood_dpEdge01
    lowerAdj_dpEdge01_dpEdge12 lowerAdj_dpEdge01_dpEdge12, ← walkOp_def,
    walkOp_pow_ket_of_walkMatrix_eq_shift disjointPathsComplex 1 (by
      rw [walkMatrix_eq_walkMatrixOf]
      exact walkMatrixOf_eq_shiftMatrix_of_card_eq_one disjointPathsComplex 1
        (canonicalLowerNeighborEquiv disjointPathsComplex 1)
        card_lowerNeighborhood_disjointPathsComplex)]
  split_ifs <;> rw [ket_orthonormal] <;>
    simp [dpEdge_ne (by simp [dpCellOneEquiv] :
      dpCellOneEquiv dpEdge01 ≠ dpCellOneEquiv dpEdge12)]

/-- The quantum walk community criterion places `dpEdge01` inside its own community (`1 / 2 >
1 / 4`). -/
theorem inQuantumWalkCommunity_disjointPathsComplex_self :
    let _ := Fintype.ofFinite (TransState disjointPathsComplex 1)
    inQuantumWalkCommunity disjointPathsComplex 1 dpEdge01 dpEdge01 := by
  intro _; rw [inQuantumWalkCommunity_def, inQuantumWalkCommunityOf_def,
    ← longTimeAvgTransitionProb_def, longTimeAvgTransitionProb_disjointPathsComplex_self,
    totalLowerDegree_disjointPathsComplex_one]; norm_num

/-- Joint non-vacuity theorem for simplicial modularity and quantum walk community detection on
`disjointPathsComplex`. -/
theorem joint_nonvacuity_community_detection :
    ∃ (ι : Type) (_ : LinearOrder ι) (K : AbstractSimplicialComplex ι)
      (_ : Finite (TauCeti.SetLike.Face K))
      (_ : Fintype (K.RealizationCell 1)) (_ : DecidableEq (K.RealizationCell 1))
      (_ : Fintype (TransState K 1)) (_ : DecidableEq (TransState K 1))
      (σ_x σ_y : K.RealizationCell 1),
      0 < totalLowerDegree K 1 ∧
      0 < simplicialModularity K 1 (downCommunityFinpartition K 1) ∧
      ¬ LowerConnected K 1 σ_x σ_y ∧
      inQuantumWalkCommunity K 1 σ_x σ_x ∧
      ¬ inQuantumWalkCommunity K 1 σ_x σ_y :=
  ⟨Fin 6, inferInstance, disjointPathsComplex, inferInstance,
    Fintype.ofFinite (disjointPathsComplex.RealizationCell 1), inferInstance,
    Fintype.ofFinite (TransState disjointPathsComplex 1), inferInstance, dpEdge01, dpEdge34,
    by rw [totalLowerDegree_disjointPathsComplex_one]; omega,
    simplicialModularity_disjointPathsComplex_one_pos, not_lowerConnected_dpEdge01_dpEdge34,
    inQuantumWalkCommunity_disjointPathsComplex_self,
    not_inQuantumWalkCommunity_disjointPathsComplex_cross⟩

end DisjointPathsComplex

end Papers.arxiv_2401_00699
