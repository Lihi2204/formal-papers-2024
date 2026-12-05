module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Tyburec, Michal Kočvara, Marouan
   Handa, Jan Zeman, "Global weight optimization of frame structures under free-vibration
   eigenvalue constraints", arXiv:2405.08894, https://arxiv.org/abs/2405.08894, DOI:
   https://doi.org/10.1137/24M1713934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08894.Formulation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# Nonmixed-Term Basis, Disconnected Feasible Set, and Euler–Bernoulli Beam Elements

This module formalizes the implementation remarks on the nonmixed-term (NMT) polynomial basis
(Section 3.3), the disconnectedness of the free-vibration feasible set
(Section 4.1), and Appendix A of
Marek Tyburec, Michal Kočvara, Marouan Handa, and Jan Zeman, *Global weight optimization of frame
structures under free-vibration eigenvalue constraints* (`arXiv:2405.08894`).

## Main declarations

- Nonmixed-term (NMT) polynomial basis:
  `IsNmtExponent`, `nmtIndexEquiv`, `card_nmtIndex_eq`, `IsNmtSOS`,
  `IsNmtSOS.isBoundedDegreeSOS`.
- Disconnected free-vibration feasible set witness (Section 4.1):
  `disconnectedSampleFrame`, `disconnectedSampleFrame_feasible_iff`,
  `not_isPreconnected_disconnectedSampleFrame_feasible`.
- Euler–Bernoulli beam element stiffness and consistent mass:
  `integralGramMatrix`, `posSemidef_integralGramMatrix`,
  `eulerBernoulliCongruence`, `posSemidef_eulerBernoulliCongruence`,
  `eulerBernoulliStiffness`, `posSemidef_eulerBernoulliStiffness`,
  `consistentMassMatrix`, `posSemidef_consistentMassMatrix`.
- Cross-section scaling laws for second moment of area `I_e = ∫_A z^2 dA`:
  `crossSectionArea`, `secondMomentOfArea`, `crossSectionScaleMap`,
  `secondMomentOfArea_scale_y` (degree 1), `secondMomentOfArea_scale_z` (degree 3),
  `secondMomentOfArea_scale_yz` (degree 2), and `eulerBernoulliStiffness_poly_match`.
-/

public section

open MeasureTheory MvPolynomial Optimization.SumOfSquares Set Topology
open scoped Matrix

namespace Papers.arxiv_2405_08894

/-! ### Nonmixed-Term (NMT) Polynomial Basis -/

section NmtBasis

variable {σ : Type*}

/-- An exponent multi-index belongs to the nonmixed-term (NMT) basis iff at most one coordinate
is nonzero (no cross-variable monomials). -/
@[expose] def IsNmtExponent (α : σ →₀ ℕ) : Prop :=
  ∀ i j : σ, α i ≠ 0 → α j ≠ 0 → i = j

/-- Definitional formula for `IsNmtExponent`. -/
theorem isNmtExponent_def (α : σ →₀ ℕ) :
    IsNmtExponent α = (∀ i j : σ, α i ≠ 0 → α j ≠ 0 → i = j) := rfl

theorem isNmtExponent_zero : IsNmtExponent (0 : σ →₀ ℕ) := by
  intro i _ hi; simp at hi

theorem isNmtExponent_single (i : σ) (k : ℕ) : IsNmtExponent (Finsupp.single i k) := by
  classical
  intro a b ha hb
  have ha' : a = i := by
    by_contra h
    exact ha (Finsupp.single_eq_of_ne h)
  have hb' : b = i := by
    by_contra h
    exact hb (Finsupp.single_eq_of_ne h)
  exact ha'.trans hb'.symm

/-- Characterization of NMT exponents as `0` or pure single-variable powers `x_i^k` (`1 ≤ k`). -/
theorem isNmtExponent_iff (α : σ →₀ ℕ) :
    IsNmtExponent α ↔ α = 0 ∨ ∃ (i : σ) (k : ℕ), 1 ≤ k ∧ α = Finsupp.single i k := by
  classical
  constructor
  · intro h
    by_cases h0 : α = 0
    · exact Or.inl h0
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr h0
      have hi_ne : α i ≠ 0 := Finsupp.mem_support_iff.mp hi
      refine Or.inr ⟨i, α i, Nat.pos_of_ne_zero hi_ne, ?_⟩
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · rw [Finsupp.single_apply]
        split_ifs with hj
        · exact absurd hj.symm hji
        · by_contra hj0
          exact hji (h j i hj0 hi_ne)
  · rintro (rfl | ⟨i, k, _, rfl⟩)
    · exact isNmtExponent_zero
    · exact isNmtExponent_single i k

/-- Explicit equivalence between `Unit ⊕ (σ × Fin r)` and NMT exponents of degree `≤ r`,
corresponding to `\mathbf{b}_{\mathrm{NMT},r}(\mathbf{x}) = (1, x_1, …, x_n^r)`. -/
noncomputable def nmtIndexEquiv (σ : Type*) (r : ℕ) :
    Unit ⊕ (σ × Fin r) ≃ {α : BoundedDegreeIndex σ r // IsNmtExponent α.1} where
  toFun
    | Sum.inl () => ⟨⟨0, by simp⟩, isNmtExponent_zero⟩
    | Sum.inr ⟨i, k⟩ =>
        ⟨⟨Finsupp.single i (k.1 + 1), by
          rw [Finsupp.degree_single]; omega⟩, isNmtExponent_single i (k.1 + 1)⟩
  invFun α := by
    classical
    exact if h0 : α.1.1 = 0 then Sum.inl () else
      let i : σ := Classical.choose (Finsupp.support_nonempty_iff.mpr h0)
      have hi : α.1.1 i ≠ 0 :=
        Finsupp.mem_support_iff.mp (Classical.choose_spec (Finsupp.support_nonempty_iff.mpr h0))
      have hle : α.1.1 i ≤ r := by
        have h1 : α.1.1 i ≤ α.1.1.degree := by
          change α.1.1 i ≤ ∑ x ∈ α.1.1.support, α.1.1 x
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
        exact h1.trans α.1.2
      Sum.inr ⟨i, ⟨α.1.1 i - 1, by omega⟩⟩
  left_inv x := by
    classical
    rcases x with ⟨⟩ | ⟨i, k⟩
    · simp
    · have hne : (Finsupp.single i (k.1 + 1) : σ →₀ ℕ) ≠ 0 := by
        intro h
        have := congrArg (fun f : σ →₀ ℕ ↦ f i) h
        simp at this
      dsimp only
      split_ifs with h
      · exact absurd h hne
      · have hspec := Finsupp.mem_support_iff.mp
          (Classical.choose_spec (Finsupp.support_nonempty_iff.mpr h))
        have heq : Classical.choose (Finsupp.support_nonempty_iff.mpr h) = i := by
          by_contra hne_i
          exact hspec (Finsupp.single_eq_of_ne hne_i)
        refine congrArg Sum.inr (Prod.ext heq (Fin.ext ?_))
        dsimp only
        rw [heq, Finsupp.single_eq_same]
        omega
  right_inv α := by
    classical
    dsimp only
    split_ifs with h0
    · ext1; ext1; exact h0.symm
    · ext1; ext1; ext j
      have hc : α.1.1 (Classical.choose (Finsupp.support_nonempty_iff.mpr h0)) ≠ 0 :=
        Finsupp.mem_support_iff.mp (Classical.choose_spec (Finsupp.support_nonempty_iff.mpr h0))
      dsimp only
      rw [Finsupp.single_apply]
      split_ifs with hj
      · rw [← hj]
        exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hc)
      · symm
        by_contra hj0
        exact hj (α.2 j _ hj0 hc).symm

/-- Exact length `1 + n * r` of the NMT basis `\mathbf{b}_{\mathrm{NMT}, r}` of degree `r`
in `n` variables. -/
theorem card_nmtIndex_eq (σ : Type*) [Fintype σ] (r : ℕ) :
    Nat.card {α : BoundedDegreeIndex σ r // IsNmtExponent α.1} = 1 + Fintype.card σ * r := by
  rw [← Nat.card_congr (nmtIndexEquiv σ r), Nat.card_sum, Nat.card_unique, Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Sum of squares built solely from the nonmixed-term (NMT) polynomial basis of degree `≤ r`. -/
@[expose] def IsNmtSOS (r : ℕ) (p : MvPolynomial σ ℝ) : Prop :=
  ∃ (k : ℕ) (h : Fin k → MvPolynomial σ ℝ),
    (∀ j, h j ∈ Submodule.span ℝ
      {q : MvPolynomial σ ℝ | ∃ α : BoundedDegreeIndex σ r,
        IsNmtExponent α.1 ∧ q = monomial α.1 1}) ∧
    p = ∑ j, h j ^ 2

/-- Definitional formula for `IsNmtSOS`. -/
theorem isNmtSOS_def (r : ℕ) (p : MvPolynomial σ ℝ) :
    IsNmtSOS r p =
      (∃ (k : ℕ) (h : Fin k → MvPolynomial σ ℝ),
        (∀ j, h j ∈ Submodule.span ℝ
          {q : MvPolynomial σ ℝ | ∃ α : BoundedDegreeIndex σ r,
            IsNmtExponent α.1 ∧ q = monomial α.1 1}) ∧
        p = ∑ j, h j ^ 2) := rfl

/-- Every NMT sum of squares of degree `r` is a valid bounded-degree SOS polynomial of
degree `r`. -/
theorem IsNmtSOS.isBoundedDegreeSOS {r : ℕ} {p : MvPolynomial σ ℝ} (hp : IsNmtSOS r p) :
    IsBoundedDegreeSOS r p := by
  obtain ⟨k, h, hh_span, rfl⟩ := hp
  refine isBoundedDegreeSOS_iff.mpr ⟨k, h, fun j ↦ ?_, rfl⟩
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ ?_) (fun c _ _ ha ↦ ?_)
    (hh_span j)
  · rintro _ ⟨α, _, rfl⟩
    exact (totalDegree_monomial_le α.1 1).trans α.2
  · exact (totalDegree_add _ _).trans (max_le ha hb)
  · exact (totalDegree_smul_le c _).trans ha

end NmtBasis

/-! ### Disconnected Feasible Set Witness (Section 4.1) -/

section DisconnectedFeasibleSet

private lemma posSemidef_one_fin1 : (!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
  have h1 : (!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [h1]
  exact Matrix.PosSemidef.one

/-- A 1-element bending-vs-mass frame modeling the thin-element local-vibration disconnection
discussed in Section 4.1: `K(a) = a²`, `M(a) = a`, `λ = 1`. -/
noncomputable def disconnectedSampleFrame :
    FrameProblem (Fin 1) (Fin 0) (Fin 1) (fun _ ↦ Fin 0) (fun _ ↦ Fin 1) where
  len := ![1]
  lenPos _ := by norm_num
  density := ![1]
  densityPos _ := by norm_num
  cBar := Fin.elim0
  cBarPos j := Fin.elim0 j
  force j := Fin.elim0 j
  staticK1 j := Fin.elim0 j
  staticK1PSD j := Fin.elim0 j
  staticK2 j := Fin.elim0 j
  staticK2PSD j := Fin.elim0 j
  staticK3 j := Fin.elim0 j
  staticK3PSD j := Fin.elim0 j
  lambdaBar := ![1]
  lambdaBarPos _ := by norm_num
  vibK1 _ _ := 0
  vibK1PSD _ _ := Matrix.PosSemidef.zero
  vibK2 _ _ := !![1]
  vibK2PSD _ _ := posSemidef_one_fin1
  vibK3 _ _ := 0
  vibK3PSD _ _ := Matrix.PosSemidef.zero
  mass0 _ := 0
  mass0PSD _ := Matrix.PosSemidef.zero
  mass1 _ _ := !![1]
  mass1PSD _ _ := posSemidef_one_fin1

theorem disconnectedSampleFrame_feasible_iff (a : Fin 1 → ℝ) :
    disconnectedSampleFrame.IsSdpFeasible a ↔ a 0 = 0 ∨ 1 ≤ a 0 := by
  rw [FrameProblem.isSdpFeasible_def]
  constructor
  · rintro ⟨ha, hfv, _⟩
    have hq := (hfv 0).dotProduct_mulVec_nonneg ![1]
    rw [star_trivial] at hq
    have heval : dotProduct ![1]
        ((disconnectedSampleFrame.vibK 0 a -
          disconnectedSampleFrame.lambdaBar 0 • disconnectedSampleFrame.vibM 0 a).mulVec ![1]) =
        a 0 ^ 2 - a 0 := by
      simp [FrameProblem.vibK_def, FrameProblem.vibM_def, polyStiffness_def, affineMass_def,
        disconnectedSampleFrame, dotProduct, Matrix.mulVec]
    rw [heval] at hq
    rcases eq_or_lt_of_le (ha 0) with h0 | hpos
    · exact Or.inl h0.symm
    · right; nlinarith
  · intro ha0
    refine ⟨fun e ↦ by rw [Fin.eq_zero e]; rcases ha0 with h0 | h1 <;> linarith, fun j ↦ ?_,
        fun j ↦ Fin.elim0 j⟩
    rw [Fin.eq_zero j]
    have hmat : disconnectedSampleFrame.vibK 0 a -
        disconnectedSampleFrame.lambdaBar 0 • disconnectedSampleFrame.vibM 0 a =
        Matrix.diagonal ![a 0 ^ 2 - a 0] := by
      ext p q; fin_cases p; fin_cases q
      simp [FrameProblem.vibK_def, FrameProblem.vibM_def, polyStiffness_def, affineMass_def,
        disconnectedSampleFrame]
    rw [hmat]
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    rw [Fin.eq_zero i]
    simp only [Pi.zero_apply, Matrix.cons_val_fin_one]
    rcases ha0 with h0 | h1
    · simp [h0]
    · nlinarith

/-- The feasible set `{a | disconnectedSampleFrame.IsSdpFeasible a}` contains both `0` and `![1]`,
omits `![1 / 2]`, and is not preconnected (`¬ IsPreconnected`). -/
theorem not_isPreconnected_disconnectedSampleFrame_feasible :
    disconnectedSampleFrame.IsSdpFeasible ![0] ∧
      disconnectedSampleFrame.IsSdpFeasible ![1] ∧
      ¬ disconnectedSampleFrame.IsSdpFeasible ![1 / 2] ∧
      ¬ IsPreconnected {a : Fin 1 → ℝ | disconnectedSampleFrame.IsSdpFeasible a} := by
  have h0 : disconnectedSampleFrame.IsSdpFeasible ![0] :=
    (disconnectedSampleFrame_feasible_iff ![0]).mpr (Or.inl rfl)
  have h1 : disconnectedSampleFrame.IsSdpFeasible ![1] :=
    (disconnectedSampleFrame_feasible_iff ![1]).mpr (Or.inr le_rfl)
  have hhalf : ¬ disconnectedSampleFrame.IsSdpFeasible ![1 / 2] := by
    rw [disconnectedSampleFrame_feasible_iff]
    norm_num
  refine ⟨h0, h1, hhalf, fun hconn ↦ ?_⟩
  let U : Set (Fin 1 → ℝ) := {a | a 0 < 1 / 2}
  let V : Set (Fin 1 → ℝ) := {a | 1 / 2 < a 0}
  have hU : IsOpen U := isOpen_lt (continuous_apply 0) continuous_const
  have hV : IsOpen V := isOpen_lt continuous_const (continuous_apply 0)
  have hsub : {a : Fin 1 → ℝ | disconnectedSampleFrame.IsSdpFeasible a} ⊆ U ∪ V := fun a ha ↦ by
    rw [Set.mem_ofPred_eq, disconnectedSampleFrame_feasible_iff] at ha
    rcases ha with ha0 | ha1
    · exact Or.inl (by change a 0 < 1 / 2; rw [ha0]; norm_num)
    · exact Or.inr (by change 1 / 2 < a 0; linarith)
  have hdisj : ({a : Fin 1 → ℝ | disconnectedSampleFrame.IsSdpFeasible a} ∩ (U ∩ V)).Nonempty :=
    hconn U V hU hV hsub
      ⟨![0], h0, by change (![0] : Fin 1 → ℝ) 0 < 1 / 2; norm_num⟩
      ⟨![1], h1, by change 1 / 2 < (![1] : Fin 1 → ℝ) 0; norm_num⟩
  rcases hdisj with ⟨a, _, haU, haV⟩
  have hU' : a 0 < 1 / 2 := haU
  have hV' : 1 / 2 < a 0 := haV
  linarith

end DisconnectedFeasibleSet

/-! ### Appendix A: Euler–Bernoulli Beam Stiffness, Mass, and Scaling -/

section EulerBernoulliAppendix

section GramAndCongruence

variable {m k n : Type*} [Fintype m] [Fintype k]

/-- Congruence assembly `Lᵀ Tᵀ (Km + Kb) T L` for an Euler–Bernoulli element. -/
@[expose] def eulerBernoulliCongruence (L : Matrix k n ℝ) (T : Matrix k k ℝ)
    (Km Kb : Matrix k k ℝ) : Matrix n n ℝ :=
  Lᵀ * Tᵀ * (Km + Kb) * T * L

/-- Definitional formula for `eulerBernoulliCongruence`. -/
theorem eulerBernoulliCongruence_def (L : Matrix k n ℝ) (T : Matrix k k ℝ)
    (Km Kb : Matrix k k ℝ) :
    eulerBernoulliCongruence L T Km Kb = Lᵀ * Tᵀ * (Km + Kb) * T * L := rfl

/-- Symmetry-preserving congruence preserves positive semidefiniteness. -/
theorem posSemidef_congruence [Finite n] {A : Matrix k k ℝ} (hA : A.PosSemidef)
    (P : Matrix k n ℝ) :
    (Pᵀ * A * P).PosSemidef := by
  let _ := Fintype.ofFinite n
  have hHerm : (Pᵀ * A * P).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    change (Pᵀ * A * P)ᵀ = Pᵀ * A * P
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.isHermitian_iff_isSymm.mp hA.isHermitian, Matrix.mul_assoc]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (P.mulVec v)

/-- Positive semidefiniteness of `eulerBernoulliCongruence` whenever `Km ⪰ 0` and `Kb ⪰ 0`. -/
theorem posSemidef_eulerBernoulliCongruence [Finite n] (L : Matrix k n ℝ) (T : Matrix k k ℝ)
    {Km Kb : Matrix k k ℝ} (hKm : Km.PosSemidef) (hKb : Kb.PosSemidef) :
    (eulerBernoulliCongruence L T Km Kb).PosSemidef := by
  have hEq : eulerBernoulliCongruence L T Km Kb = (T * L)ᵀ * (Km + Kb) * (T * L) := by
    rw [eulerBernoulliCongruence_def, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
  rw [hEq]
  exact posSemidef_congruence (hKm.add hKb) (T * L)

/-- Elementwise integral Gram matrix `∫ x in 0..l, (B x)ᵀ * (B x)` appearing in
Euler–Bernoulli membrane stiffness, bending stiffness, and consistent mass integrals. -/
@[expose] noncomputable def integralGramMatrix (l : ℝ) (B : ℝ → Matrix m n ℝ) :
    Matrix n n ℝ :=
  Matrix.of fun i j ↦ ∫ x in (0 : ℝ)..l, ((B x)ᵀ * B x) i j

/-- Definitional formula for `integralGramMatrix`. -/
theorem integralGramMatrix_def (l : ℝ) (B : ℝ → Matrix m n ℝ) :
    integralGramMatrix l B = Matrix.of fun i j ↦ ∫ x in (0 : ℝ)..l, ((B x)ᵀ * B x) i j := rfl

private lemma continuous_gramEntry (B : ℝ → Matrix m n ℝ) (hB : Continuous B) (i j : n) :
    Continuous (fun x : ℝ ↦ ((B x)ᵀ * B x) i j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact continuous_finsetSum _ fun r _ ↦
    (((continuous_apply i).comp (continuous_apply r)).comp hB).mul
      (((continuous_apply j).comp (continuous_apply r)).comp hB)

/-- Positive semidefiniteness of `integralGramMatrix l B` for continuous strain/shape
matrices `B` on `[0, l]` with `0 ≤ l`. -/
theorem posSemidef_integralGramMatrix [Finite n] {l : ℝ} (hl : 0 ≤ l) {B : ℝ → Matrix m n ℝ}
    (hB : Continuous B) : (integralGramMatrix l B).PosSemidef := by
  let _ := Fintype.ofFinite n
  have hint : ∀ i j : n, IntervalIntegrable (fun x ↦ ((B x)ᵀ * B x) i j) volume 0 l :=
    fun i j ↦ (continuous_gramEntry B hB i j).intervalIntegrable 0 l
  have hHerm : (integralGramMatrix l B).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply, integralGramMatrix_def, Matrix.of_apply]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hsym : (((B x)ᵀ * B x)ᵀ) i j = ((B x)ᵀ * B x) i j := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simpa [Matrix.transpose_apply] using hsym
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  rw [star_trivial]
  have hrew : dotProduct v ((integralGramMatrix l B).mulVec v) =
      ∫ x in (0 : ℝ)..l, dotProduct ((B x).mulVec v) ((B x).mulVec v) := by
    simp only [dotProduct, Matrix.mulVec, integralGramMatrix_def, Matrix.of_apply]
    have h_inner : ∀ i : n, (∑ j : n, (∫ x in (0 : ℝ)..l, ((B x)ᵀ * B x) i j) * v j) =
        ∫ x in (0 : ℝ)..l, ∑ j : n, ((B x)ᵀ * B x) i j * v j := fun i ↦ by
      rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hint i j).mul_const (v j)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [intervalIntegral.integral_mul_const]
    have h_outer : (∑ i : n, v i * ∫ x in (0 : ℝ)..l, ∑ j : n, ((B x)ᵀ * B x) i j * v j) =
        ∫ x in (0 : ℝ)..l, ∑ i : n, v i * ∑ j : n, ((B x)ᵀ * B x) i j * v j := by
      rw [intervalIntegral.integral_finsetSum]
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [intervalIntegral.integral_const_mul]
      · intro i _
        have hsum_int : IntervalIntegrable (fun x ↦ ∑ j : n, ((B x)ᵀ * B x) i j * v j)
            volume 0 l := by
          convert IntervalIntegrable.sum Finset.univ
            fun j _ ↦ (hint i j).mul_const (v j)
          simp only [Finset.sum_apply]
        exact hsum_int.const_mul _
    simp_rw [h_inner, h_outer]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    change dotProduct v (((B x)ᵀ * B x).mulVec v) = _
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Matrix.mulVec]
  rw [hrew]
  refine intervalIntegral.integral_nonneg hl fun x _ ↦ ?_
  exact Finset.sum_nonneg fun r _ ↦ mul_self_nonneg _

/-- Euler–Bernoulli local-to-global element stiffness matrix
`K_e = Lᵀ Tᵀ (E a ∫ Bmᵀ Bm + E I_e ∫ Bbᵀ Bb) T L`. -/
@[expose] noncomputable def eulerBernoulliStiffness (L : Matrix k n ℝ) (T : Matrix k k ℝ)
    (E l a I_e : ℝ) (Bm Bb : ℝ → Matrix m k ℝ) : Matrix n n ℝ :=
  eulerBernoulliCongruence L T
    ((E * a) • integralGramMatrix l Bm) ((E * I_e) • integralGramMatrix l Bb)

/-- Definitional formula for `eulerBernoulliStiffness`. -/
theorem eulerBernoulliStiffness_def (L : Matrix k n ℝ) (T : Matrix k k ℝ)
    (E l a I_e : ℝ) (Bm Bb : ℝ → Matrix m k ℝ) :
    eulerBernoulliStiffness L T E l a I_e Bm Bb =
      eulerBernoulliCongruence L T
        ((E * a) • integralGramMatrix l Bm) ((E * I_e) • integralGramMatrix l Bb) := rfl

theorem posSemidef_eulerBernoulliStiffness [Finite n] (L : Matrix k n ℝ) (T : Matrix k k ℝ)
    {E l a I_e : ℝ} (hE : 0 ≤ E) (hl : 0 ≤ l) (ha : 0 ≤ a) (hI : 0 ≤ I_e)
    {Bm Bb : ℝ → Matrix m k ℝ} (hBm : Continuous Bm) (hBb : Continuous Bb) :
    (eulerBernoulliStiffness L T E l a I_e Bm Bb).PosSemidef := by
  rw [eulerBernoulliStiffness_def]
  exact posSemidef_eulerBernoulliCongruence L T
    ((posSemidef_integralGramMatrix hl hBm).smul (mul_nonneg hE ha))
    ((posSemidef_integralGramMatrix hl hBb).smul (mul_nonneg hE hI))

/-- Euler–Bernoulli stiffness-consistent mass matrix
`M_e(a) = a ρ Lᵀ Tᵀ (∫ Nᵀ N) T L`. -/
@[expose] noncomputable def consistentMassMatrix (L : Matrix k n ℝ) (T : Matrix k k ℝ)
    (l rho a : ℝ) (N : ℝ → Matrix m k ℝ) : Matrix n n ℝ :=
  (a * rho) • ((T * L)ᵀ * integralGramMatrix l N * (T * L))

/-- Definitional formula for `consistentMassMatrix`. -/
theorem consistentMassMatrix_def (L : Matrix k n ℝ) (T : Matrix k k ℝ)
    (l rho a : ℝ) (N : ℝ → Matrix m k ℝ) :
    consistentMassMatrix L T l rho a N =
      (a * rho) • ((T * L)ᵀ * integralGramMatrix l N * (T * L)) := rfl

/-- Linearity of `consistentMassMatrix` in cross-sectional area `a`, giving `a M^{(1)}`. -/
theorem consistentMassMatrix_eq_smul (L : Matrix k n ℝ) (T : Matrix k k ℝ)
    (l rho a : ℝ) (N : ℝ → Matrix m k ℝ) :
    consistentMassMatrix L T l rho a N =
      a • consistentMassMatrix L T l rho 1 N := by
  rw [consistentMassMatrix_def, consistentMassMatrix_def, one_mul, smul_smul]

theorem posSemidef_consistentMassMatrix [Finite n] (L : Matrix k n ℝ) (T : Matrix k k ℝ)
    {l rho a : ℝ} (hl : 0 ≤ l) (hrho : 0 ≤ rho) (ha : 0 ≤ a)
    {N : ℝ → Matrix m k ℝ} (hN : Continuous N) :
    (consistentMassMatrix L T l rho a N).PosSemidef := by
  rw [consistentMassMatrix_def]
  exact (posSemidef_congruence (posSemidef_integralGramMatrix hl hN) (T * L)).smul
    (mul_nonneg ha hrho)

end GramAndCongruence

section CrossSectionScaling

/-- Cross-section area `a = ∫_A 1 dA` in `(y, z) ∈ ℝ × ℝ`. -/
@[expose] noncomputable def crossSectionArea (A : Set (ℝ × ℝ)) : ℝ :=
  ∫ _ in A, (1 : ℝ)

/-- Second moment of area `I = ∫_A z² dA` in `(y, z) ∈ ℝ × ℝ`. -/
@[expose] noncomputable def secondMomentOfArea (A : Set (ℝ × ℝ)) : ℝ :=
  ∫ p in A, p.2 ^ 2

/-- Linear coordinate scaling `(y, z) ↦ (c₁ y, c₂ z)` on cross-section plane `ℝ × ℝ`. -/
@[expose] noncomputable def crossSectionScaleMap (c₁ c₂ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem crossSectionScaleMap_apply (c₁ c₂ y z : ℝ) :
    crossSectionScaleMap c₁ c₂ (y, z) = (c₁ * y, c₂ * z) := rfl

private lemma det_crossSectionScaleMap (c₁ c₂ : ℝ) :
    LinearMap.det ((crossSectionScaleMap c₁ c₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
      (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = c₁ * c₂ := by
  rw [LinearMap.det_finTwoProd]
  simp [crossSectionScaleMap]

private lemma injective_crossSectionScaleMap {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    Function.Injective (crossSectionScaleMap c₁ c₂) := fun ⟨y₁, z₁⟩ ⟨y₂, z₂⟩ h ↦ by
  simp only [crossSectionScaleMap_apply, Prod.mk.injEq] at h
  exact Prod.ext (mul_left_cancel₀ hc₁ h.1) (mul_left_cancel₀ hc₂ h.2)

private lemma setIntegral_crossSectionScaleMap {A₀ : Set (ℝ × ℝ)} (hA₀ : MeasurableSet A₀)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (g : (ℝ × ℝ) → ℝ) :
    ∫ p in crossSectionScaleMap c₁ c₂ '' A₀, g p =
      (c₁ * c₂) * ∫ p in A₀, g (crossSectionScaleMap c₁ c₂ p) := by
  let _ : Measure.IsAddHaarMeasure volume (G := ℝ × ℝ) :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hA₀
    (fun x _ ↦ (crossSectionScaleMap c₁ c₂).hasFDerivAt.hasFDerivWithinAt)
    (injective_crossSectionScaleMap hc₁.ne' hc₂.ne').injOn g]
  change ∫ x in A₀, |LinearMap.det ((crossSectionScaleMap c₁ c₂ :
      (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| *
    g (crossSectionScaleMap c₁ c₂ x) = _
  rw [det_crossSectionScaleMap, abs_of_pos (mul_pos hc₁ hc₂), integral_const_mul]

/-- Area scaling under `(y, z) ↦ (c₁ y, c₂ z)` with `c₁, c₂ > 0`: `a = c₁ c₂ a₀`. -/
theorem crossSectionArea_scale {A₀ : Set (ℝ × ℝ)} (hA₀ : MeasurableSet A₀)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    crossSectionArea (crossSectionScaleMap c₁ c₂ '' A₀) =
      (c₁ * c₂) * crossSectionArea A₀ := by
  simpa only [crossSectionArea] using setIntegral_crossSectionScaleMap hA₀ hc₁ hc₂ (fun _ ↦ 1)

/-- Second-moment scaling under `(y, z) ↦ (c₁ y, c₂ z)`: `I = c₁ c₂³ I₀` (holds
unconditionally for the Bochner set integral, and gives finite moments under
`IntegrableOn (fun p ↦ p.2 ^ 2) A₀`). -/
theorem secondMomentOfArea_scale {A₀ : Set (ℝ × ℝ)} (hA₀ : MeasurableSet A₀)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    secondMomentOfArea (crossSectionScaleMap c₁ c₂ '' A₀) =
      (c₁ * c₂ ^ 3) * secondMomentOfArea A₀ := by
  rw [secondMomentOfArea, setIntegral_crossSectionScaleMap hA₀ hc₁ hc₂ (fun p ↦ p.2 ^ 2)]
  have h2 : ∀ p : ℝ × ℝ, (crossSectionScaleMap c₁ c₂ p).2 ^ 2 = c₂ ^ 2 * p.2 ^ 2 := fun ⟨y, z⟩ ↦ by
    rw [crossSectionScaleMap_apply]; ring
  simp_rw [h2, integral_const_mul, secondMomentOfArea]
  ring

/-- `θ`-scaling in the `y`-direction `(y, z) ↦ (θ y, z)`: `a_e = θ a₀` and
`I_e = (a_e / a₀) I₀` (linear dependence in `a_e`). -/
theorem secondMomentOfArea_scale_y {A₀ : Set (ℝ × ℝ)} (hA₀ : MeasurableSet A₀)
    (ha₀ : crossSectionArea A₀ ≠ 0) {θ : ℝ} (hθ : 0 < θ) :
    let A_e := crossSectionScaleMap θ 1 '' A₀
    crossSectionArea A_e = θ * crossSectionArea A₀ ∧
      secondMomentOfArea A_e = (crossSectionArea A_e / crossSectionArea A₀) *
        secondMomentOfArea A₀ := by
  intro A_e
  have ha := crossSectionArea_scale hA₀ hθ zero_lt_one
  have hI := secondMomentOfArea_scale hA₀ hθ zero_lt_one
  rw [mul_one] at ha
  rw [one_pow, mul_one] at hI
  refine ⟨ha, ?_⟩
  rw [ha, mul_div_cancel_right₀ _ ha₀, hI]

/-- `θ`-scaling in the `z`-direction `(y, z) ↦ (y, θ z)`: `a_e = θ a₀` and
`I_e = (a_e / a₀)³ I₀` (cubic dependence in `a_e`). -/
theorem secondMomentOfArea_scale_z {A₀ : Set (ℝ × ℝ)} (hA₀ : MeasurableSet A₀)
    (ha₀ : crossSectionArea A₀ ≠ 0) {θ : ℝ} (hθ : 0 < θ) :
    let A_e := crossSectionScaleMap 1 θ '' A₀
    crossSectionArea A_e = θ * crossSectionArea A₀ ∧
      secondMomentOfArea A_e = (crossSectionArea A_e / crossSectionArea A₀) ^ 3 *
        secondMomentOfArea A₀ := by
  intro A_e
  have ha := crossSectionArea_scale hA₀ zero_lt_one hθ
  have hI := secondMomentOfArea_scale hA₀ zero_lt_one hθ
  rw [one_mul] at ha hI
  refine ⟨ha, ?_⟩
  rw [ha, mul_div_cancel_right₀ _ ha₀, hI]

/-- Concurrent `θ`-scaling in both directions `(y, z) ↦ (θ y, θ z)`: `a_e = θ² a₀` and
`I_e = (a_e / a₀)² I₀` (quadratic dependence in `a_e`). -/
theorem secondMomentOfArea_scale_yz {A₀ : Set (ℝ × ℝ)} (hA₀ : MeasurableSet A₀)
    (ha₀ : crossSectionArea A₀ ≠ 0) {θ : ℝ} (hθ : 0 < θ) :
    let A_e := crossSectionScaleMap θ θ '' A₀
    crossSectionArea A_e = θ ^ 2 * crossSectionArea A₀ ∧
      secondMomentOfArea A_e = (crossSectionArea A_e / crossSectionArea A₀) ^ 2 *
        secondMomentOfArea A₀ := by
  intro A_e
  have ha := crossSectionArea_scale hA₀ hθ hθ
  have hI := secondMomentOfArea_scale hA₀ hθ hθ
  refine ⟨by rw [ha, sq], ?_⟩
  rw [ha, mul_div_cancel_right₀ _ ha₀, hI]
  ring

/-- Polynomial degree correspondence for `eulerBernoulliStiffness`:
the `y`-, `(y, z)`-, and `z`-scaled element stiffness matrices match `a_e K^{(1)}`,
`a_e K^{(1)} + a_e² K^{(2)}`, and `a_e K^{(1)} + a_e³ K^{(3)}` in `\label{eq:stiffness}`. -/
theorem eulerBernoulliStiffness_poly_match {m k n : Type*} [Fintype m] [Fintype k]
    (L : Matrix k n ℝ) (T : Matrix k k ℝ) (E l a₀ I₀ : ℝ) (Bm Bb : ℝ → Matrix m k ℝ)
    (a_e : ℝ) (ha₀ : a₀ ≠ 0) :
    let Km1 : Matrix n n ℝ := eulerBernoulliCongruence L T (E • integralGramMatrix l Bm) 0
    let Kb0 : Matrix n n ℝ := eulerBernoulliCongruence L T 0 (E • integralGramMatrix l Bb)
    eulerBernoulliStiffness L T E l a_e ((a_e / a₀) * I₀) Bm Bb =
        a_e • (Km1 + (I₀ / a₀) • Kb0) ∧
      eulerBernoulliStiffness L T E l a_e ((a_e / a₀) ^ 2 * I₀) Bm Bb =
        a_e • Km1 + a_e ^ 2 • ((I₀ / a₀ ^ 2) • Kb0) ∧
      eulerBernoulliStiffness L T E l a_e ((a_e / a₀) ^ 3 * I₀) Bm Bb =
        a_e • Km1 + a_e ^ 3 • ((I₀ / a₀ ^ 3) • Kb0) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    simp only [eulerBernoulliStiffness_def, eulerBernoulliCongruence_def, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      zero_add, add_zero, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul,
      Finset.sum_add_distrib]
    congr 1 <;>
      · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        field_simp [ha₀]

end CrossSectionScaling

end EulerBernoulliAppendix

end Papers.arxiv_2405_08894
