module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esme Bajo, Matthias Beck, Andrés R.
   Vindas-Meléndez, "$q$-Chromatic polynomials", arXiv:2403.19573,
   https://arxiv.org/abs/2403.19573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.OrderPolytope.Ehrhart
public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2403_19573.ChromaticSymmAndDeletion
public import Papers.arxiv_2403_19573.Defs
public import Papers.arxiv_2403_19573.QEhrhartIntegrality
public import Papers.arxiv_2403_19573.QEhrhartOrderPolytope
public import Papers.arxiv_2403_19573.QEhrhartPolynomial

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_19573.MobiusAndUniqueness
import Papers.arxiv_2403_19573.QBinomialAndChromaticNumber

/-!
# Structure, Integrality, $(1 - q)^{-1}$ Evaluation, and Reciprocity for $q$-Chromatic Polynomials

This module proves the remaining polynomial-level structural results of Sections 2–3 of
Bajo–Beck–Vindas-Meléndez:

1. Polynomial integrality of $[\Lambda]_q! \, \widetilde{\chi}_G^\lambda(q, x)$ via the open
   order-polytope $q$-Ehrhart decomposition over acyclic orientations (Section 2 Corollary).
2. The evaluation $\widetilde{\chi}_G^\lambda(q, (1 - q)^{-1})$ as the generating function of
   weighted proper $\mathbb{Z}_{>0}$-colorings and the stable principal evaluation
   $X_G(q, q^2, q^3, \dots)$ in `PowerSeries ℚ` and `LaurentSeries ℚ` (`thm:oneoveroneminusq`),
   together with Chapoton's $(1 - q)^{-1}$ formula for `openQOrderEhrPoly` and the $P_2$ example.
3. Polynomial-level weighted deletion–contraction (`thm:deletion-contraction`) and reduction to
   unweighted graphs (`thm:repeated_application`).
4. Stanley–Chapoton $q$-chromatic reciprocity (`thm:qchromrec`) and the $P_2$ reciprocity example.

## Source correspondence

- `qchromatic.tex` (`arXiv:2403.19573v3`):
  - Section 2 Corollary (lines 400–403), `thm:oneoveroneminusq` (lines 408–447), $P_2$
    $(1 - q)^{-1}$ example (lines 421–430).
  - Section 3 `thm:deletion-contraction` (lines 576–592), `thm:repeated_application`
    (lines 609–614), `thm:qchromrec` (lines 622–675), and $P_2$ reciprocity example (lines
    632–650).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2403_19573

section PolyIntegrality

/-- Decomposition of $\widetilde{\chi}_G^\lambda(q, x)$ as a sum of shifted open order-polytope
$q$-Ehrhart polynomials over all acyclic orientations of $G$. -/
theorem qChromaticPoly_eq_sum_openQOrderEhrPoly_comp {V : Type*} [Fintype V]
    (G : SimpleGraph V) {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) :
    qChromaticPoly G lam =
      ∑ ρ : G.AcyclicOrientation,
        (openQOrderEhrPoly ρ.InducedPoset (fun x ↦ lam x.toVertex)).comp
          (Polynomial.C ratFuncQ * Polynomial.X + 1) := by
  refine eq_of_eval_ratFuncQInt_eq_nat fun n ↦ ?_
  rw [qChromaticPoly_eval_ratFuncQInt G hlam n,
    qChromaticCount_eq_sum_acyclicOrientation_openEhr G lam ratFuncQ n,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, add_comm (ratFuncQ * ratFuncQInt n) 1,
    ratFuncQInt_def, ← QAnalogue.qInt_succ', ← ratFuncQInt_def]
  exact (openQOrderEhrPoly_eval_ratFuncQInt ρ.InducedPoset (fun x ↦ hlam x.toVertex)
    (Nat.succ_pos n)).symm

/-- Polynomial-level $[\Lambda]_q!$-integrality of $\widetilde{\chi}_G^\lambda(q, x)$:
$[\Lambda]_q! \, \widetilde{\chi}_G^\lambda(q, x) \in \mathbb{Z}[q][x]$ whenever $\lambda > 0$
(Section 2 Corollary). -/
theorem qChromaticPoly_mul_qFactorial_eq_map_intPoly {V : Type*} [Fintype V]
    (G : SimpleGraph V) {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) :
    ∃ F : Polynomial ℤ[X],
      Polynomial.C (ratFuncQFactorial (∑ v : V, lam v)) * qChromaticPoly G lam =
        F.map intPolyToRatFunc := by
  classical
  have hex : ∀ ρ : G.AcyclicOrientation, ∃ Fρ : Polynomial ℤ[X],
      Polynomial.C (ratFuncQFactorial (∑ v : V, lam v)) *
          openQOrderEhrPoly ρ.InducedPoset (fun x ↦ lam x.toVertex) =
        Fρ.map intPolyToRatFunc := by
    intro ρ
    have hsum : ∑ x : ρ.InducedPoset, lam x.toVertex = ∑ v : V, lam v :=
      Fintype.sum_equiv (SimpleGraph.AcyclicOrientation.InducedPoset.equivVertex ρ) _ _
        fun _ ↦ rfl
    simpa [hsum] using
      openQOrderEhrPoly_mul_qFactorial_eq_map_intPoly ρ.InducedPoset (fun x ↦ hlam x.toVertex)
  choose Fρ hFρ using hex
  let Q₀ : Polynomial ℤ[X] := Polynomial.C Polynomial.X * Polynomial.X + 1
  have hQ₀ : Q₀.map intPolyToRatFunc = Polynomial.C ratFuncQ * Polynomial.X + 1 := by
    simp [Q₀]
  refine ⟨∑ ρ : G.AcyclicOrientation, (Fρ ρ).comp Q₀, ?_⟩
  rw [qChromaticPoly_eq_sum_openQOrderEhrPoly_comp G hlam, Finset.mul_sum, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Polynomial.map_comp, hQ₀, ← hFρ ρ, Polynomial.mul_comp, Polynomial.C_comp]

/-- Coefficient-wise $[\Lambda]_q!$-integrality of $\widetilde{\chi}_G^\lambda(q, x)$: for all
$m \in \mathbb{N}$ and $\lambda > 0$, $[\Lambda]_q! \, [x^m] \widetilde{\chi}_G^\lambda(q, x)
\in \mathbb{Z}[q]$ (Section 2 Corollary). -/
theorem qChromaticPoly_coeff_mul_qFactorial_mem_intPoly {V : Type*} [Fintype V]
    (G : SimpleGraph V) {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) (m : ℕ) :
    ∃ g : ℤ[X],
      ratFuncQFactorial (∑ v : V, lam v) * (qChromaticPoly G lam).coeff m =
        intPolyToRatFunc g := by
  obtain ⟨F, hF⟩ := qChromaticPoly_mul_qFactorial_eq_map_intPoly G hlam
  refine ⟨F.coeff m, ?_⟩
  rw [← Polynomial.coeff_C_mul, hF, Polynomial.coeff_map]

end PolyIntegrality

section OneOverOneMinusQ

/-- Formal power series generating weighted proper $\mathbb{Z}_{>0}$-colorings of $G$:
$\sum_{k \ge 0} |\{c : V \to [k] \text{ proper} \mid \sum_{v \in V} \lambda_v (c(v) + 1) = k\}|
\, q^k \in R[[q]]$. -/
noncomputable def weightedProperColoringSeries {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : V → ℕ) (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk fun k ↦
    (Fintype.card {c : G.Coloring (Fin k) // ∑ v : V, lam v * ((c v : ℕ) + 1) = k} : R)

/-- Definitional unfolding of `weightedProperColoringSeries`. -/
theorem weightedProperColoringSeries_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : V → ℕ) (R : Type*) [CommRing R] :
    weightedProperColoringSeries G lam R =
      PowerSeries.mk fun k ↦
        (Fintype.card {c : G.Coloring (Fin k) // ∑ v : V, lam v * ((c v : ℕ) + 1) = k} : R) := by
  unfold weightedProperColoringSeries; rfl

private def coloringNatWeightedEquivColoringFin {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) {k n : ℕ} (hkn : k ≤ n) :
    {c : G.Coloring ℕ // ∑ v : V, lam v * (c v + 1) = k} ≃
      {c : G.Coloring (Fin n) // ∑ v : V, lam v * ((c v : ℕ) + 1) = k} where
  toFun c :=
    ⟨SimpleGraph.Coloring.mk (fun v ↦ ⟨c.1 v, by
        have hv1 : c.1 v + 1 ≤ lam v * (c.1 v + 1) := Nat.le_mul_of_pos_left _ (hlam v)
        have hv2 : lam v * (c.1 v + 1) ≤ ∑ w : V, lam w * (c.1 w + 1) :=
          Finset.single_le_sum (f := fun w : V ↦ lam w * (c.1 w + 1))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
        omega⟩) fun hadj h ↦ c.1.valid hadj (congrArg Fin.val h),
      c.2⟩
  invFun c :=
    ⟨SimpleGraph.Coloring.mk (fun v ↦ (c.1 v : ℕ)) fun hadj ↦ Fin.val_injective.ne (c.1.valid hadj),
      c.2⟩
  left_inv c := by ext v; rfl
  right_inv c := by ext v; rfl

private theorem coloringNatWeightedEquivColoringFin_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) {k n : ℕ} (hkn : k ≤ n) :
    coloringNatWeightedEquivColoringFin G hlam hkn =
      { toFun := fun c ↦
          ⟨SimpleGraph.Coloring.mk (fun v ↦ ⟨c.1 v, by
              have hv1 : c.1 v + 1 ≤ lam v * (c.1 v + 1) := Nat.le_mul_of_pos_left _ (hlam v)
              have hv2 : lam v * (c.1 v + 1) ≤ ∑ w : V, lam w * (c.1 w + 1) :=
                Finset.single_le_sum (f := fun w : V ↦ lam w * (c.1 w + 1))
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
              omega⟩) fun hadj h ↦ c.1.valid hadj (congrArg Fin.val h),
            c.2⟩
        invFun := fun c ↦
          ⟨SimpleGraph.Coloring.mk (fun v ↦ (c.1 v : ℕ))
            fun hadj ↦ Fin.val_injective.ne (c.1.valid hadj), c.2⟩
        left_inv := (coloringNatWeightedEquivColoringFin G hlam hkn).left_inv
        right_inv := (coloringNatWeightedEquivColoringFin G hlam hkn).right_inv } := by
  unfold coloringNatWeightedEquivColoringFin; rfl

/-- When $\lambda > 0$, the $k$-th coefficient of `weightedProperColoringSeries G lam R` counts
proper $\mathbb{N}$-colorings $c : V \to \mathbb{N}$ of weight
$\sum_{v \in V} \lambda_v (c(v) + 1) = k$. -/
theorem coeff_weightedProperColoringSeries {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.coeff k (weightedProperColoringSeries G lam R) =
      (Nat.card {c : G.Coloring ℕ // ∑ v : V, lam v * (c v + 1) = k} : R) := by
  rw [weightedProperColoringSeries_def, PowerSeries.coeff_mk,
    Nat.card_congr (coloringNatWeightedEquivColoringFin G hlam le_rfl),
    Nat.card_eq_fintype_card]

/-- For unit weights $\lambda = \mathbf{1}$, `weightedProperColoringSeries` equals
`stablePrincipalEval`. -/
theorem weightedProperColoringSeries_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (R : Type*) [CommRing R] :
    weightedProperColoringSeries G (fun _ ↦ 1) R = stablePrincipalEval G R := by
  ext k
  rw [weightedProperColoringSeries_def, stablePrincipalEval_def, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]
  simp only [one_mul]

private lemma coeff_weightedProperColoringSeries_eq_coeff_qChromaticCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) (R : Type*) [CommRing R]
    {k n : ℕ} (hkn : k ≤ n) :
    PowerSeries.coeff k (weightedProperColoringSeries G lam R) =
      PowerSeries.coeff k (qChromaticCount G lam (PowerSeries.X : PowerSeries R) n) := by
  classical
  let e : {c : G.Coloring (Fin k) // ∑ v : V, lam v * ((c v : ℕ) + 1) = k} ≃
      {c : G.Coloring (Fin n) // ∑ v : V, lam v * ((c v : ℕ) + 1) = k} :=
    (coloringNatWeightedEquivColoringFin G hlam le_rfl).symm.trans
      (coloringNatWeightedEquivColoringFin G hlam hkn)
  rw [weightedProperColoringSeries_def, PowerSeries.coeff_mk, Fintype.card_congr e,
    qChromaticCount_def, map_sum]
  simp only [PowerSeries.coeff_X_pow]
  have hsum :
      (∑ c : G.Coloring (Fin n),
          if k = ∑ v : V, lam v * ((c v : ℕ) + 1) then (1 : R) else 0) =
        ((Finset.univ.filter fun c : G.Coloring (Fin n) ↦
            ∑ v : V, lam v * ((c v : ℕ) + 1) = k).card : R) := by
    rw [Finset.sum_boole]
    congr 2
    ext c
    simp [eq_comm]
  rw [hsum, Fintype.card_subtype]

/-- Chapoton's $(1 - q)^{-1}$ evaluation formula for `openQOrderEhrPoly` on a nonempty finite
poset $P$ with positive weights (`thm:oneoveroneminusq`, Chapoton §4.1). -/
theorem openQOrderEhrPoly_eval_inv_one_sub (P : Type*) [PartialOrder P] [Fintype P]
    [Nonempty P] {lam : P → ℕ} (hlam : ∀ p : P, 0 < lam p) :
    (openQOrderEhrPoly P lam).eval (1 - ratFuncQ)⁻¹ =
      let ω := Order.naturalLabeling P
      ∑ σ ∈ Order.jordanHolderSet P ω,
        ratFuncQ ^ (∑ p : P, lam p + weightedCoasc ω lam σ) *
          ∏ j : Fin (Fintype.card P), (1 - ratFuncQ ^ permWeightTail ω lam σ (j : ℕ))⁻¹ := by
  let d := Fintype.card P
  let ω := Order.naturalLabeling P
  have hd1 : (1 : RatFunc ℚ) - ratFuncQ ≠ 0 := by
    simpa using one_sub_ratFuncQ_pow_ne_zero (k := 1) Nat.one_pos
  have hzero : 1 + (ratFuncQ - 1) * (1 - ratFuncQ)⁻¹ = 0 := by
    rw [show ratFuncQ - 1 = -(1 - ratFuncQ) by ring, neg_mul, mul_inv_cancel₀ hd1, add_neg_cancel]
  rw [openQOrderEhrPoly_eq_sum_jordanHolder P lam, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  congr 1
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X, hzero]
  rw [Finset.sum_eq_single (Fin.last d)]
  · have htail : permWeightTail ω lam σ ((Fin.last d : Fin (d + 1)) : ℕ) = 0 := by
      rw [Fin.val_last, permWeightTail_self]
    rw [htail, Nat.cast_zero, mul_zero, neg_zero, zpow_zero, pow_zero, mul_one, mul_one,
      partialFracCoeff_def]
    symm
    refine Finset.prod_bij (fun j _ ↦ j.castSucc) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, Finset.mem_univ _⟩
    · intro _ _ _ _ h
      exact Fin.castSucc_injective _ h
    · intro k hk
      obtain ⟨hne, _⟩ := Finset.mem_erase.mp hk
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      exact ⟨j, Finset.mem_univ _, rfl⟩
    · intro j _
      rw [htail, Nat.cast_zero, sub_zero, zpow_natCast, Fin.val_castSucc]
  · intro k _ hne
    have hk_lt : (k : ℕ) < d := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) fun h ↦
      hne (Fin.ext h)
    have hpos : 0 < permWeightTail ω lam σ (k : ℕ) := by
      simpa [permWeightTail_self] using
        permWeightTail_strictAnti ω hlam σ (Nat.le_of_lt_succ k.isLt) (Set.mem_Iic.mpr le_rfl)
          hk_lt
    rw [zero_pow hpos.ne', mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ (Fin.last d)) hmem

/-- Flat Möbius expansion of $\widetilde{\chi}_G^\lambda(q, (1 - q)^{-1})$ for positive vertex
weights $\lambda > 0$. -/
theorem qChromaticPoly_eval_inv_one_sub_eq_mobius {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) :
    (qChromaticPoly G lam).eval (1 - ratFuncQ)⁻¹ =
      ratFuncQ ^ (∑ v : V, lam v) *
        ∑ F : GraphFlat G,
          (IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F : RatFunc ℚ) *
            ∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
              (1 - ratFuncQ ^ subsetWeight lam (componentVertexFinset G F.edges C))⁻¹ := by
  have hd1 : (1 : RatFunc ℚ) - ratFuncQ ≠ 0 := by
    simpa using one_sub_ratFuncQ_pow_ne_zero (k := 1) Nat.one_pos
  have hzero : 1 + (ratFuncQ - 1) * (1 - ratFuncQ)⁻¹ = 0 := by
    rw [show ratFuncQ - 1 = -(1 - ratFuncQ) by ring, neg_mul, mul_inv_cancel₀ hd1, add_neg_cancel]
  rw [qChromaticPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  have hw : 0 < subsetWeight lam (componentVertexFinset G F.edges C) :=
    subsetWeight_pos hlam (componentVertexFinset_nonempty G F.edges C)
  rw [mobiusFactor_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, hzero, zero_pow hw.ne',
    sub_zero, mul_one]

/-- Common denominator polynomial $\prod_F \prod_C (1 - X^{\Lambda_C}) \in \mathbb{Q}[X]$ clearing
all $(1 - q^{\Lambda_C})^{-1}$ factors in the flat Möbius expansion of
$\widetilde{\chi}_G^\lambda(q, (1 - q)^{-1})$. -/
noncomputable def flatsCommonDenom {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : V → ℕ) : ℚ[X] :=
  ∏ F : GraphFlat G,
    ∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
      (1 - Polynomial.X ^ subsetWeight lam (componentVertexFinset G F.edges C))

/-- Definitional unfolding of `flatsCommonDenom`. -/
theorem flatsCommonDenom_def {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : V → ℕ) :
    flatsCommonDenom G lam =
      ∏ F : GraphFlat G,
        ∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
          (1 - Polynomial.X ^ subsetWeight lam (componentVertexFinset G F.edges C)) := by
  unfold flatsCommonDenom; rfl

/-- Cleared numerator polynomial in $\mathbb{Q}[X]$ corresponding to
`flatsCommonDenom G lam * \widetilde{\chi}_G^\lambda(q, (1 - q)^{-1})`. -/
noncomputable def flatsNumeratorPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : V → ℕ) : ℚ[X] :=
  Polynomial.X ^ (∑ v : V, lam v) *
    ∑ F : GraphFlat G,
      Polynomial.C (IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F : ℚ) *
        ∏ F' ∈ Finset.univ.erase F,
          ∏ C : (edgeSubgraph G F'.edges).ConnectedComponent,
            (1 - Polynomial.X ^ subsetWeight lam (componentVertexFinset G F'.edges C))

/-- Definitional unfolding of `flatsNumeratorPoly`. -/
theorem flatsNumeratorPoly_def {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : V → ℕ) :
    flatsNumeratorPoly G lam =
      Polynomial.X ^ (∑ v : V, lam v) *
        ∑ F : GraphFlat G,
          Polynomial.C (IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F : ℚ) *
            ∏ F' ∈ Finset.univ.erase F,
              ∏ C : (edgeSubgraph G F'.edges).ConnectedComponent,
                (1 - Polynomial.X ^ subsetWeight lam (componentVertexFinset G F'.edges C)) := by
  unfold flatsNumeratorPoly; rfl

/-- For $\lambda > 0$, `flatsCommonDenom G lam` is nonzero in $\mathbb{Q}[X]$. -/
theorem flatsCommonDenom_ne_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) :
    flatsCommonDenom G lam ≠ 0 := by
  rw [flatsCommonDenom_def, Finset.prod_ne_zero_iff]
  intro F _
  rw [Finset.prod_ne_zero_iff]
  intro C _
  have hw : 0 < subsetWeight lam (componentVertexFinset G F.edges C) :=
    subsetWeight_pos hlam (componentVertexFinset_nonempty G F.edges C)
  intro h0
  have hev := congrArg (Polynomial.eval (0 : ℚ)) h0
  simp [hw.ne'] at hev

/-- For $\lambda > 0$, `(flatsCommonDenom G lam : RatFunc ℚ)` is nonzero in $\mathbb{Q}(q)$. -/
theorem flatsCommonDenom_ratFunc_ne_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) :
    (flatsCommonDenom G lam : RatFunc ℚ) ≠ 0 :=
  RatFunc.algebraMap_ne_zero (flatsCommonDenom_ne_zero G hlam)

/-- Cleared-denominator polynomial identity in $\mathbb{Q}(q)$ for
$\widetilde{\chi}_G^\lambda(q, (1 - q)^{-1})$. -/
theorem flatsCommonDenom_mul_eval_inv_one_sub {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) :
    (flatsCommonDenom G lam : RatFunc ℚ) * (qChromaticPoly G lam).eval (1 - ratFuncQ)⁻¹ =
      (flatsNumeratorPoly G lam : RatFunc ℚ) := by
  let flatProd : GraphFlat G → ℚ[X] := fun F ↦
    ∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
      (1 - Polynomial.X ^ subsetWeight lam (componentVertexFinset G F.edges C))
  have hcast_prod (F : GraphFlat G) :
      (flatProd F : RatFunc ℚ) =
        ∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
          (1 - ratFuncQ ^ subsetWeight lam (componentVertexFinset G F.edges C)) := by
    change algebraMap ℚ[X] (RatFunc ℚ) (flatProd F) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun C _ ↦ ?_
    rw [map_sub, map_one, map_pow, ratFuncQ_def]
  rw [qChromaticPoly_eval_inv_one_sub_eq_mobius G hlam, mul_left_comm, Finset.mul_sum]
  have hrhs :
      (flatsNumeratorPoly G lam : RatFunc ℚ) =
        ratFuncQ ^ (∑ v : V, lam v) *
          ∑ F : GraphFlat G,
            (IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F : RatFunc ℚ) *
              ((∏ F' ∈ Finset.univ.erase F, flatProd F' : ℚ[X]) : RatFunc ℚ) := by
    change algebraMap ℚ[X] (RatFunc ℚ) (flatsNumeratorPoly G lam) = _
    rw [flatsNumeratorPoly_def, map_mul, map_pow, ← ratFuncQ_def, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun F _ ↦ ?_)
    rw [map_mul, RatFunc.algebraMap_C, map_intCast]
    rfl
  rw [hrhs]
  refine congrArg _ (Finset.sum_congr rfl fun F _ ↦ ?_)
  have hsplit : (flatsCommonDenom G lam : RatFunc ℚ) =
      (flatProd F : RatFunc ℚ) *
        ((∏ F' ∈ Finset.univ.erase F, flatProd F' : ℚ[X]) : RatFunc ℚ) := by
    change algebraMap ℚ[X] (RatFunc ℚ) (flatsCommonDenom G lam) = _
    rw [flatsCommonDenom_def, ← Finset.mul_prod_erase Finset.univ flatProd (Finset.mem_univ F),
      map_mul]
    rfl
  have hcancel :
      (flatProd F : RatFunc ℚ) *
          (∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
            (1 - ratFuncQ ^ subsetWeight lam (componentVertexFinset G F.edges C))⁻¹) =
        1 := by
    rw [hcast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun C _ ↦ ?_
    exact mul_inv_cancel₀
      (one_sub_ratFuncQ_pow_ne_zero
        (subsetWeight_pos hlam (componentVertexFinset_nonempty G F.edges C)))
  calc
    (flatsCommonDenom G lam : RatFunc ℚ) *
        ((IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F : RatFunc ℚ) *
          ∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
            (1 - ratFuncQ ^ subsetWeight lam (componentVertexFinset G F.edges C))⁻¹)
      = (IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F : RatFunc ℚ) *
          ((flatProd F : RatFunc ℚ) *
            ∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
              (1 - ratFuncQ ^ subsetWeight lam (componentVertexFinset G F.edges C))⁻¹) *
          ((∏ F' ∈ Finset.univ.erase F, flatProd F' : ℚ[X]) : RatFunc ℚ) := by
          rw [hsplit]; ring
    _ = _ := by rw [hcancel, mul_one]

private lemma prod_one_sub_X_pow_sub_one_dvd {ι : Type*} (s : Finset ι) (N : ℕ)
    (e : ι → ℕ) (he : ∀ i ∈ s, N ≤ e i) :
    (Polynomial.X : ℚ[X]) ^ N ∣ (∏ i ∈ s, (1 - (Polynomial.X : ℚ[X]) ^ e i)) - 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : (Polynomial.X : ℚ[X]) ^ N ∣
        (∏ i ∈ s, (1 - (Polynomial.X : ℚ[X]) ^ e i)) - 1 :=
      ih fun i hi ↦ he i (Finset.mem_insert_of_mem hi)
    have h2 : (Polynomial.X : ℚ[X]) ^ N ∣ (Polynomial.X : ℚ[X]) ^ e a :=
      pow_dvd_pow _ (he a (Finset.mem_insert_self a s))
    have hsplit :
        (1 - (Polynomial.X : ℚ[X]) ^ e a) * (∏ i ∈ s, (1 - (Polynomial.X : ℚ[X]) ^ e i)) - 1 =
          ((∏ i ∈ s, (1 - (Polynomial.X : ℚ[X]) ^ e i)) - 1) -
            (Polynomial.X : ℚ[X]) ^ e a * (∏ i ∈ s, (1 - (Polynomial.X : ℚ[X]) ^ e i)) := by
      ring
    rw [hsplit]
    exact dvd_sub h1 (dvd_mul_of_dvd_left h2 _)

/-- Cleared-denominator power series identity in $\mathbb{Q}[[q]]$ for
`weightedProperColoringSeries G lam ℚ` (`thm:oneoveroneminusq`). -/
theorem flatsCommonDenom_mul_weightedProperColoringSeries {V : Type*} [Fintype V]
    (G : SimpleGraph V) {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) :
    (flatsCommonDenom G lam : PowerSeries ℚ) * weightedProperColoringSeries G lam ℚ =
      (flatsNumeratorPoly G lam : PowerSeries ℚ) := by
  ext k
  have htrunc :
      PowerSeries.coeff k
          ((flatsCommonDenom G lam : PowerSeries ℚ) * weightedProperColoringSeries G lam ℚ) =
        PowerSeries.coeff k
          ((flatsCommonDenom G lam : PowerSeries ℚ) *
            ((qChromaticCount G lam (Polynomial.X : ℚ[X]) (k + 1) : ℚ[X]) : PowerSeries ℚ)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 ≤ k := Finset.HasAntidiagonal.antidiagonal.snd_le hp
    congr 1
    rw [coeff_weightedProperColoringSeries_eq_coeff_qChromaticCount G hlam ℚ (n := k + 1)
        (by omega),
      qChromaticCount_def, qChromaticCount_def,
      ← Polynomial.coeToPowerSeries.ringHom_apply (R := ℚ),
      map_sum Polynomial.coeToPowerSeries.ringHom]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow, Polynomial.coe_X]
  rw [htrunc, ← Polynomial.coe_mul, Polynomial.coeff_coe, Polynomial.coeff_coe]
  let flatProd : GraphFlat G → ℚ[X] := fun F ↦
    ∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
      (1 - Polynomial.X ^ subsetWeight lam (componentVertexFinset G F.edges C))
  have hdvd : (Polynomial.X : ℚ[X]) ^ (k + 1) ∣
      flatsCommonDenom G lam * qChromaticCount G lam (Polynomial.X : ℚ[X]) (k + 1) -
        flatsNumeratorPoly G lam := by
    rw [qChromaticCount_eq_sum_moebius G lam (Polynomial.X : ℚ[X]) (k + 1),
      mul_left_comm (flatsCommonDenom G lam), Finset.mul_sum, flatsNumeratorPoly_def,
      ← mul_sub, ← Finset.sum_sub_distrib]
    refine dvd_mul_of_dvd_right (Finset.dvd_sum fun F _ ↦ ?_) _
    have hsplit : flatsCommonDenom G lam = flatProd F * ∏ F' ∈ Finset.univ.erase F, flatProd F' :=
      by rw [flatsCommonDenom_def, ← Finset.mul_prod_erase Finset.univ flatProd (Finset.mem_univ F)]
    have hprod_eq :
        flatProd F *
            (∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
              QAnalogue.qInt
                ((Polynomial.X : ℚ[X]) ^ subsetWeight lam (componentVertexFinset G F.edges C))
                (k + 1)) =
          ∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
            (1 - (Polynomial.X : ℚ[X]) ^
              (subsetWeight lam (componentVertexFinset G F.edges C) * (k + 1))) := by
      dsimp only [flatProd]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun C _ ↦ ?_
      rw [QAnalogue.one_sub_mul_qInt, pow_mul]
    have hterm :
        flatsCommonDenom G lam *
            ((IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F : ℚ[X]) *
              ∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
                QAnalogue.qInt
                  ((Polynomial.X : ℚ[X]) ^ subsetWeight lam (componentVertexFinset G F.edges C))
                  (k + 1)) -
          Polynomial.C (IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F : ℚ) *
            ∏ F' ∈ Finset.univ.erase F,
              ∏ C : (edgeSubgraph G F'.edges).ConnectedComponent,
                (1 - Polynomial.X ^ subsetWeight lam (componentVertexFinset G F'.edges C)) =
          (IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F : ℚ[X]) *
            (∏ F' ∈ Finset.univ.erase F, flatProd F') *
            ((∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
                (1 - (Polynomial.X : ℚ[X]) ^
                  (subsetWeight lam (componentVertexFinset G F.edges C) * (k + 1)))) - 1) := by
      have hcast : Polynomial.C (IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F : ℚ) =
          (IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F : ℚ[X]) := map_intCast Polynomial.C _
      rw [hcast, ← hprod_eq, hsplit]
      dsimp only [flatProd]
      ring
    rw [hterm]
    refine dvd_mul_of_dvd_right (prod_one_sub_X_pow_sub_one_dvd _ (k + 1) _ fun C _ ↦ ?_) _
    have hw : 1 ≤ subsetWeight lam (componentVertexFinset G F.edges C) :=
      subsetWeight_pos hlam (componentVertexFinset_nonempty G F.edges C)
    exact Nat.le_mul_of_pos_left (k + 1) hw
  have hdiff0 := Polynomial.X_pow_dvd_iff.mp hdvd k (Nat.lt_succ_self k)
  rw [Polynomial.coeff_sub, sub_eq_zero] at hdiff0
  exact hdiff0

open scoped RatFunc in
/-- Theorem `thm:oneoveroneminusq` (`L412–451`): evaluating $\widetilde{\chi}_G^\lambda(q, x)$
at $x = (1 - q)^{-1}$ coincides in `LaurentSeries ℚ` with the weighted proper
$\mathbb{Z}_{>0}$-coloring series `weightedProperColoringSeries G lam ℚ` whenever $\lambda > 0$.
-/
theorem qChromaticPoly_eval_inv_one_sub_eq_laurentSeries {V : Type*} [Fintype V]
    (G : SimpleGraph V) {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) :
    (((qChromaticPoly G lam).eval (1 - ratFuncQ)⁻¹ : RatFunc ℚ) : LaurentSeries ℚ) =
      ((weightedProperColoringSeries G lam ℚ : PowerSeries ℚ) : LaurentSeries ℚ) := by
  have hD_ne : ((flatsCommonDenom G lam : PowerSeries ℚ) : LaurentSeries ℚ) ≠ 0 := by
    intro h0
    apply flatsCommonDenom_ne_zero G hlam
    have h1 : (flatsCommonDenom G lam : PowerSeries ℚ) = ((0 : ℚ[X]) : PowerSeries ℚ) := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      rw [Polynomial.coe_zero (R := ℚ), map_zero]
      exact h0
    exact Polynomial.coe_injective ℚ h1
  have hrat := congrArg (algebraMap (RatFunc ℚ) (LaurentSeries ℚ))
    (flatsCommonDenom_mul_eval_inv_one_sub G hlam)
  rw [map_mul] at hrat
  change ((flatsCommonDenom G lam : RatFunc ℚ) : LaurentSeries ℚ) *
      (((qChromaticPoly G lam).eval (1 - ratFuncQ)⁻¹ : RatFunc ℚ) : LaurentSeries ℚ) =
    ((flatsNumeratorPoly G lam : RatFunc ℚ) : LaurentSeries ℚ) at hrat
  rw [← RatFunc.coe_coe (flatsCommonDenom G lam),
    ← RatFunc.coe_coe (flatsNumeratorPoly G lam)] at hrat
  have hps := congrArg (HahnSeries.ofPowerSeries ℤ ℚ)
    (flatsCommonDenom_mul_weightedProperColoringSeries G hlam)
  change (((flatsCommonDenom G lam : PowerSeries ℚ) *
      weightedProperColoringSeries G lam ℚ : PowerSeries ℚ) : LaurentSeries ℚ) =
    ((flatsNumeratorPoly G lam : PowerSeries ℚ) : LaurentSeries ℚ) at hps
  rw [PowerSeries.coe_mul] at hps
  exact mul_left_cancel₀ hD_ne (hrat.trans hps.symm)

/-- Cleared-denominator power series identity in $\mathbb{Q}[[q]]$ for `stablePrincipalEval G ℚ`
(`thm:oneoveroneminusq`, unweighted case). -/
theorem flatsCommonDenom_mul_stablePrincipalEval {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (flatsCommonDenom G (fun _ ↦ 1) : PowerSeries ℚ) * stablePrincipalEval G ℚ =
      (flatsNumeratorPoly G (fun _ ↦ 1) : PowerSeries ℚ) := by
  rw [← weightedProperColoringSeries_one]
  exact flatsCommonDenom_mul_weightedProperColoringSeries G fun _ ↦ Nat.one_pos

/-- Unweighted corollary of `thm:oneoveroneminusq`: $\widetilde{\chi}_G^{\mathbf{1}}(q,
(1 - q)^{-1}) = X_G(q, q^2, q^3, \dots)$ in `LaurentSeries ℚ`. -/
theorem qChromaticPoly_one_eval_inv_one_sub_eq_stablePrincipalEval {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (((qChromaticPoly G (fun _ ↦ 1)).eval (1 - ratFuncQ)⁻¹ : RatFunc ℚ) : LaurentSeries ℚ) =
      ((stablePrincipalEval G ℚ : PowerSeries ℚ) : LaurentSeries ℚ) := by
  rw [← weightedProperColoringSeries_one]
  exact qChromaticPoly_eval_inv_one_sub_eq_laurentSeries G fun _ ↦ Nat.one_pos

/-- Explicit $P_2$ example (`L425–434`): $\widetilde{\chi}_{P_2}^{\mathbf{1}}(q, (1 - q)^{-1}) =
\frac{2q^3}{(1 - q)^2 (1 + q)}$. -/
theorem qChromaticPoly_path_two_one_eval_inv_one_sub :
    (qChromaticPoly (SimpleGraph.pathGraph 2) (fun _ ↦ 1)).eval (1 - ratFuncQ)⁻¹ =
      2 * ratFuncQ ^ 3 / ((1 - ratFuncQ) ^ 2 * (1 + ratFuncQ)) := by
  have hd1 : (1 : RatFunc ℚ) - ratFuncQ ≠ 0 := by
    simpa using one_sub_ratFuncQ_pow_ne_zero (k := 1) Nat.one_pos
  have hqp1 : ratFuncQ + 1 ≠ 0 := by
    have hpoly : Polynomial.X + (1 : ℚ[X]) ≠ 0 := by
      intro h
      have hev := congrArg (Polynomial.eval (1 : ℚ)) h
      norm_num at hev
    simpa only [map_add, map_one, ratFuncQ_def] using RatFunc.algebraMap_ne_zero hpoly
  have h1pq : (1 : RatFunc ℚ) + ratFuncQ ≠ 0 := by rwa [add_comm]
  rw [qChromaticPoly_path_two_one]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  field_simp
  ring

end OneOverOneMinusQ

section DeletionContractionAndExpansion

private lemma qChromaticOneCount_eq_qChromaticCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qChromaticOneCount G q n = qChromaticCount G (fun _ ↦ 1) q n := by
  rw [qChromaticOneCount_def, qChromaticCount_def]
  simp

/-- Weighted deletion–contraction identity for $\widetilde{\chi}_G^\lambda(q, x)$
(`thm:deletion-contraction`): for $\lambda > 0$ and adjacent vertices $u \sim v$,
$\widetilde{\chi}_G^\lambda(q, x) = \widetilde{\chi}_{G \setminus uv}^\lambda(q, x) -
\widetilde{\chi}_{G / uv}^{\lambda'}(q, x)$. -/
theorem qChromaticPoly_deletion_contraction {V : Type*} [Fintype V]
    (G : SimpleGraph V) {lam : V → ℕ} (hlam : ∀ w : V, 0 < lam w) {u v : V} (huv : G.Adj u v)
    [Fintype (Quotient (SimpleGraph.edgeSetoid s(u, v)))] :
    qChromaticPoly G lam =
      qChromaticPoly (G.deleteEdges {s(u, v)}) lam -
        qChromaticPoly (G.contractEdge s(u, v)) (contractWeight lam s(u, v)) := by
  have hlam' : ∀ c : Quotient (SimpleGraph.edgeSetoid s(u, v)),
      0 < contractWeight lam s(u, v) c :=
    contractWeight_pos hlam s(u, v)
  refine eq_of_eval_ratFuncQInt_eq_nat fun n ↦ ?_
  rw [Polynomial.eval_sub, qChromaticPoly_eval_ratFuncQInt G hlam n,
    qChromaticPoly_eval_ratFuncQInt (G.deleteEdges {s(u, v)}) hlam n,
    qChromaticPoly_eval_ratFuncQInt (G.contractEdge s(u, v)) hlam' n]
  exact qChromaticCount_deletion_contraction G lam huv ratFuncQ n

/-- Expansion–addition reduction (`thm:repeated_application`) at the polynomial level: any
$\widetilde{\chi}_G^\lambda(q, x)$ with $\lambda > 0$ is a $\mathbb{Z}$-linear combination of
unweighted $q$-chromatic polynomials $\widetilde{\chi}_{H_i}^{\mathbf{1}}(q, x)$ on graphs with
$\Lambda = \sum_{v \in V} \lambda_v$ vertices. -/
theorem qChromaticPoly_eq_sum_oneWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) :
    ∃ terms : List (ℤ × SimpleGraph (Fin (∑ v : V, lam v))),
      qChromaticPoly G lam =
        (terms.map fun p ↦
          Polynomial.C (p.1 : RatFunc ℚ) * qChromaticPoly p.2 (fun _ ↦ 1)).sum := by
  obtain ⟨terms, hterms⟩ := qChromaticCount_eq_sum_oneWeight G hlam
  refine ⟨terms, eq_of_eval_ratFuncQInt_eq_nat fun n ↦ ?_⟩
  rw [qChromaticPoly_eval_ratFuncQInt G hlam n, hterms ratFuncQ n]
  change _ = (Polynomial.evalRingHom (ratFuncQInt n)) _
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  simp only [Function.comp_def, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
  rw [qChromaticPoly_eval_ratFuncQInt p.2 (fun _ ↦ Nat.one_pos) n,
    qChromaticOneCount_eq_qChromaticCount]

end DeletionContractionAndExpansion

section QChromaticReciprocity

/-- A coloring $c : V \to \mathrm{Fin}\, n$ is compatible with an acyclic orientation $\rho$ of
$G$ if $c(u) \le c(v)$ along every directed arc $u \to v$ of $\rho$. -/
def IsCompatibleColoring {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (c : V → Fin n) (ρ : G.AcyclicOrientation) : Prop :=
  ∀ ⦃u v : V⦄, ρ.toDigraph.Adj u v → c u ≤ c v

/-- Definitional unfolding of `IsCompatibleColoring`. -/
theorem isCompatibleColoring_def {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (c : V → Fin n) (ρ : G.AcyclicOrientation) :
    IsCompatibleColoring c ρ = ∀ ⦃u v : V⦄, ρ.toDigraph.Adj u v → c u ≤ c v := by
  unfold IsCompatibleColoring; rfl

/-- Characterization of `IsCompatibleColoring`. -/
@[simp, grind =] theorem isCompatibleColoring_iff {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {c : V → Fin n} {ρ : G.AcyclicOrientation} :
    IsCompatibleColoring c ρ ↔ ∀ ⦃u v : V⦄, ρ.toDigraph.Adj u v → c u ≤ c v := by
  rw [isCompatibleColoring_def]

noncomputable instance instDecidableIsCompatibleColoring {V : Type*}
    {G : SimpleGraph V} {n : ℕ} (c : V → Fin n) (ρ : G.AcyclicOrientation) :
    Decidable (IsCompatibleColoring c ρ) :=
  Classical.propDecidable _

noncomputable instance instFintypeCompatibleColoring {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} :
    Fintype {p : (V → Fin n) × G.AcyclicOrientation // IsCompatibleColoring p.1 p.2} := by
  classical
  exact Subtype.fintype _

/-- Stanley–Chapoton $q$-chromatic reciprocity (`thm:qchromrec`, L600–653): for every finite graph
$G$, every $\lambda > 0$, and every $n \in \mathbb{N}$,
$(-1)^{|V|} q^{\Lambda} \widetilde{\chi}_G^\lambda(q^{-1}, [-n]_{q^{-1}}) =
\sum_{(c, \rho)} q^{\sum_{v \in V} \lambda_v (c(v) + 1)}$, summed over pairs of $n$-colorings $c$
and compatible acyclic orientations $\rho$. -/
theorem qChromaticPoly_reciprocity {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) (n : ℕ) :
    (-1 : RatFunc ℚ) ^ Fintype.card V * ratFuncQ ^ (∑ v : V, lam v) *
        ((qChromaticPoly G lam).map invQ.toRingHom).eval
          (QAnalogue.signedQInt (Units.mk0 ratFuncQ⁻¹ (inv_ne_zero ratFuncQ_ne_zero)) (-n)) =
      ∑ p : {p : (V → Fin n) × G.AcyclicOrientation // IsCompatibleColoring p.1 p.2},
        ratFuncQ ^ (∑ v : V, lam v * ((p.1.1 v : ℕ) + 1)) := by
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · have hpoly : qChromaticPoly G lam = 1 := by
      refine eq_of_eval_ratFuncQInt_eq_nat fun k ↦ ?_
      rw [qChromaticPoly_eval_ratFuncQInt G hlam k, qChromaticCount_isEmpty, Polynomial.eval_one]
    rw [hpoly, Fintype.card_eq_zero, Fintype.sum_empty, pow_zero, pow_zero, mul_one,
      Polynomial.map_one, Polynomial.eval_one, mul_one]
    obtain ⟨ρ₀⟩ := SimpleGraph.nonempty_acyclicOrientation G
    let p₀ : {p : (V → Fin n) × G.AcyclicOrientation // IsCompatibleColoring p.1 p.2} :=
      ⟨(IsEmpty.elim hEmpty, ρ₀), fun u ↦ IsEmpty.elim hEmpty u⟩
    have : Subsingleton
        {p : (V → Fin n) × G.AcyclicOrientation // IsCompatibleColoring p.1 p.2} := by
      refine ⟨fun a b ↦ Subtype.ext (Prod.ext (funext fun u ↦ IsEmpty.elim hEmpty u) ?_)⟩
      apply SimpleGraph.AcyclicOrientation.toDigraph_injective
      ext u
      exact IsEmpty.elim hEmpty u
    rw [Fintype.sum_subsingleton _ p₀]
    simp
  · cases n with
    | zero =>
      have h0 : ((qChromaticPoly G lam).map invQ.toRingHom).eval
          (QAnalogue.signedQInt
            (Units.mk0 ratFuncQ⁻¹ (inv_ne_zero ratFuncQ_ne_zero)) (-(0 : ℕ))) = 0 := by
        rw [Nat.cast_zero, neg_zero, QAnalogue.signedQInt_zero,
          ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
          qChromaticPoly_coeff_zero G lam, map_zero]
      have hEmpty :
          IsEmpty {p : (V → Fin 0) × G.AcyclicOrientation // IsCompatibleColoring p.1 p.2} :=
        ⟨fun p ↦ Fin.elim0 (p.1.1 (Classical.arbitrary V))⟩
      rw [h0, mul_zero, Fintype.sum_empty]
    | succ m =>
      classical
      let uInv : (RatFunc ℚ)ˣ := Units.mk0 ratFuncQ⁻¹ (inv_ne_zero ratFuncQ_ne_zero)
      have hmap :
          (qChromaticPoly G lam).map invQ.toRingHom =
            ∑ ρ : G.AcyclicOrientation,
              ((openQOrderEhrPoly ρ.InducedPoset (fun x ↦ lam x.toVertex)).map invQ.toRingHom).comp
                (Polynomial.C ratFuncQ⁻¹ * Polynomial.X + 1) := by
        rw [qChromaticPoly_eq_sum_openQOrderEhrPoly_comp G hlam, Polynomial.map_sum]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_X, Polynomial.map_one,
          show invQ.toRingHom ratFuncQ = invQ ratFuncQ from rfl, invQ_ratFuncQ]
      have harg :
          ratFuncQ⁻¹ * QAnalogue.signedQInt uInv (-((m + 1 : ℕ) : ℤ)) + 1 =
            QAnalogue.signedQInt uInv (-(m : ℤ)) := by
        have hadd := QAnalogue.signedQInt_add uInv 1 (-((m + 1 : ℕ) : ℤ))
        rw [show (1 : ℤ) + -((m + 1 : ℕ) : ℤ) = -(m : ℤ) by omega,
          QAnalogue.signedQInt_one, zpow_one] at hadd
        change QAnalogue.signedQInt uInv (-(m : ℤ)) =
          1 + ratFuncQ⁻¹ * QAnalogue.signedQInt uInv (-((m + 1 : ℕ) : ℤ)) at hadd
        linear_combination -hadd
      have hlhs :
          (-1 : RatFunc ℚ) ^ Fintype.card V * ratFuncQ ^ (∑ v : V, lam v) *
              ((qChromaticPoly G lam).map invQ.toRingHom).eval
                (QAnalogue.signedQInt uInv (-((m + 1 : ℕ) : ℤ))) =
            ∑ ρ : G.AcyclicOrientation,
              ratFuncQ ^ (∑ v : V, lam v) *
                qOrderEhrCount ρ.InducedPoset (fun x ↦ lam x.toVertex) ratFuncQ m := by
        rw [hmap, Polynomial.eval_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        have hcard : Fintype.card ρ.InducedPoset = Fintype.card V :=
          Fintype.card_congr (SimpleGraph.AcyclicOrientation.InducedPoset.equivVertex ρ)
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_one, harg, mul_assoc,
          mul_left_comm ((-1 : RatFunc ℚ) ^ Fintype.card V), ← hcard,
          openQOrderEhrPoly_map_invQ_reciprocity_eval ρ.InducedPoset (fun x ↦ lam x.toVertex) m,
          qOrderEhrPoly_eval_ratFuncQInt ρ.InducedPoset (fun x ↦ hlam x.toVertex) m]
      rw [hlhs]
      let eCompat (ρ : G.AcyclicOrientation) :
          {c : V → Fin (m + 1) // IsCompatibleColoring c ρ} ≃
            (Set.finite_coe_iff.mp
              (Order.finite_orderPolytopeLatticeSet ρ.InducedPoset m)).toFinset :=
        { toFun := fun c ↦
            ⟨fun x ↦ ((c.1 x.toVertex : ℕ) : ℤ), (Set.Finite.mem_toFinset _).mpr
              (Order.mem_orderPolytopeLatticeSet.mpr ⟨fun x ↦
                ⟨by positivity, by have := (c.1 x.toVertex).isLt; omega⟩,
                SimpleGraph.AcyclicOrientation.InducedPoset.monotone_of_adj_le fun u v huv ↦
                  Int.ofNat_le.mpr (Fin.le_def.mp (c.2 huv))⟩)⟩
          invFun := fun z ↦
            have hz := Order.mem_orderPolytopeLatticeSet.mp ((Set.Finite.mem_toFinset _).mp z.2)
            ⟨fun v ↦ ⟨(z.1 ⟨v⟩).toNat, by have := hz.1 ⟨v⟩; omega⟩, fun u v huv ↦
              Fin.le_def.mpr (by
                have hle := hz.2 (SimpleGraph.AcyclicOrientation.InducedPoset.lt_of_adj huv).le
                have h1 := hz.1 ⟨u⟩
                have h2 := hz.1 ⟨v⟩
                dsimp only
                omega)⟩
          left_inv := fun c ↦ Subtype.ext (funext fun v ↦ Fin.ext (by simp))
          right_inv := fun z ↦ Subtype.ext (funext fun x ↦ by
            have hz :=
              (Order.mem_orderPolytopeLatticeSet.mp ((Set.Finite.mem_toFinset _).mp z.2)).1 x
            rcases x with ⟨v⟩
            dsimp only
            omega) }
      let eSigma :
          (Σ ρ : G.AcyclicOrientation, {c : V → Fin (m + 1) // IsCompatibleColoring c ρ}) ≃
            {p : (V → Fin (m + 1)) × G.AcyclicOrientation // IsCompatibleColoring p.1 p.2} :=
        { toFun := fun ⟨ρ, c⟩ ↦ ⟨(c.1, ρ), c.2⟩
          invFun := fun p ↦ ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.sum_equiv eSigma _ (fun q ↦ ratFuncQ ^ (∑ v : V, lam v * ((q.1.1 v : ℕ) + 1)))
          (fun _ ↦ rfl), Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [qOrderEhrCount_def, Finset.mul_sum, ← Finset.sum_coe_sort]
      symm
      refine Fintype.sum_equiv (eCompat ρ) _ _ fun c ↦ ?_
      rw [← pow_add]
      congr 1
      have h1 : (∑ v : V, lam v * (((eSigma ⟨ρ, c⟩).1.1 v : ℕ) + 1)) =
          ∑ v : V, lam v * ((c.1 v : ℕ) + 1) := rfl
      have h2 : (∑ x : ρ.InducedPoset, lam x.toVertex * ((eCompat ρ c).1 x).toNat) =
          ∑ x : ρ.InducedPoset, lam x.toVertex * (c.1 x.toVertex : ℕ) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        change lam x.toVertex * ((c.1 x.toVertex : ℕ) : ℤ).toNat = _
        rw [Int.toNat_natCast]
      have hsum :
          (∑ x : ρ.InducedPoset, lam x.toVertex * (c.1 x.toVertex : ℕ)) =
            ∑ v : V, lam v * (c.1 v : ℕ) :=
        Fintype.sum_equiv (SimpleGraph.AcyclicOrientation.InducedPoset.equivVertex ρ) _ _
          fun _ ↦ rfl
      rw [h1, h2, hsum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by ring

/-- Verification of the signed $q$-integer $[-2]_{q^{-1}} = -q - q^2$ in $\mathbb{Q}(q)$. -/
theorem signedQInt_inv_neg_two :
    QAnalogue.signedQInt (Units.mk0 ratFuncQ⁻¹ (inv_ne_zero ratFuncQ_ne_zero)) (-2) =
      -ratFuncQ - ratFuncQ ^ 2 := by
  rw [show (-2 : ℤ) = Int.negSucc 1 from rfl, QAnalogue.signedQInt_negSucc]
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv, Nat.reduceAdd,
    QAnalogue.qInt_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    pow_one]
  have hq : ratFuncQ ≠ 0 := ratFuncQ_ne_zero
  field_simp
  ring

private lemma pathGraph_two_orient_cases (ρ : (SimpleGraph.pathGraph 2).AcyclicOrientation) :
    ρ.toDigraph.Adj 0 1 ∨ ρ.toDigraph.Adj 1 0 :=
  ρ.adj_iff_or_rev.mp (by simp [SimpleGraph.pathGraph_adj])

private noncomputable def pathTwoAcyclicOrientationEquivBool :
    (SimpleGraph.pathGraph 2).AcyclicOrientation ≃ Bool where
  toFun ρ := @decide (ρ.toDigraph.Adj 0 1) (Classical.propDecidable _)
  invFun b :=
    let ρ₀ := SimpleGraph.AcyclicOrientation.ofLinearOrder (SimpleGraph.pathGraph 2)
    if b then ρ₀ else ρ₀.reverse
  left_inv ρ := by
    classical
    apply SimpleGraph.AcyclicOrientation.toDigraph_injective
    ext u v
    fin_cases u <;> fin_cases v
    · exact iff_of_false (fun h ↦ SimpleGraph.AcyclicOrientation.ne_of_adj _ h rfl)
        (fun h ↦ ρ.ne_of_adj h rfl)
    · by_cases h01 : ρ.toDigraph.Adj 0 1
      · simp [h01, SimpleGraph.pathGraph_adj]
      · simp [h01, SimpleGraph.pathGraph_adj]
    · by_cases h01 : ρ.toDigraph.Adj 0 1
      · have h10 : ¬ ρ.toDigraph.Adj 1 0 := ρ.not_adj_symm h01
        simp [h01, h10, SimpleGraph.pathGraph_adj]
      · have h10 : ρ.toDigraph.Adj 1 0 := (pathGraph_two_orient_cases ρ).resolve_left h01
        simp [h01, h10, SimpleGraph.pathGraph_adj]
    · exact iff_of_false (fun h ↦ SimpleGraph.AcyclicOrientation.ne_of_adj _ h rfl)
        (fun h ↦ ρ.ne_of_adj h rfl)
  right_inv b := by
    cases b <;> simp [SimpleGraph.pathGraph_adj]

private theorem pathTwoAcyclicOrientationEquivBool_def :
    pathTwoAcyclicOrientationEquivBool =
      { toFun := fun ρ ↦ @decide (ρ.toDigraph.Adj 0 1) (Classical.propDecidable _)
        invFun := fun b ↦
          let ρ₀ := SimpleGraph.AcyclicOrientation.ofLinearOrder (SimpleGraph.pathGraph 2)
          if b then ρ₀ else ρ₀.reverse
        left_inv := pathTwoAcyclicOrientationEquivBool.left_inv
        right_inv := pathTwoAcyclicOrientationEquivBool.right_inv } := by
  unfold pathTwoAcyclicOrientationEquivBool; rfl

private theorem pathTwoAcyclicOrientationEquivBool_apply
    (ρ : (SimpleGraph.pathGraph 2).AcyclicOrientation) :
    pathTwoAcyclicOrientationEquivBool ρ =
      @decide (ρ.toDigraph.Adj 0 1) (Classical.propDecidable _) := by
  rw [pathTwoAcyclicOrientationEquivBool_def]; rfl

private theorem pathTwoAcyclicOrientationEquivBool_symm_apply (b : Bool) :
    pathTwoAcyclicOrientationEquivBool.symm b =
      let ρ₀ := SimpleGraph.AcyclicOrientation.ofLinearOrder (SimpleGraph.pathGraph 2)
      if b then ρ₀ else ρ₀.reverse := by
  rw [pathTwoAcyclicOrientationEquivBool_def]; rfl

/-- There are exactly $6$ pairs of $2$-colorings and compatible acyclic orientations on $P_2$
(`Example`, `L610–628`). -/
theorem card_compatibleColoring_path_two_two :
    Fintype.card
      {p : (Fin 2 → Fin 2) × (SimpleGraph.pathGraph 2).AcyclicOrientation //
        IsCompatibleColoring p.1 p.2} = 6 := by
  let e : {p : (Fin 2 → Fin 2) × (SimpleGraph.pathGraph 2).AcyclicOrientation //
        IsCompatibleColoring p.1 p.2} ≃
      {p : (Fin 2 → Fin 2) × Bool // if p.2 then p.1 0 ≤ p.1 1 else p.1 1 ≤ p.1 0} :=
    { toFun := fun p ↦ ⟨(p.1.1, pathTwoAcyclicOrientationEquivBool p.1.2), by
        rw [pathTwoAcyclicOrientationEquivBool_apply]
        split_ifs with h
        · exact p.2 (by simpa using h)
        · have h10 : p.1.2.toDigraph.Adj 1 0 :=
            (pathGraph_two_orient_cases p.1.2).resolve_left (by simpa using h)
          exact p.2 h10⟩
      invFun := fun q ↦ ⟨(q.1.1, pathTwoAcyclicOrientationEquivBool.symm q.1.2), by
        intro u v huv
        have hadj := q.2
        rw [pathTwoAcyclicOrientationEquivBool_symm_apply] at huv
        dsimp only at huv
        cases hb : q.1.2 <;> simp only [hb, ↓reduceIte] at hadj huv <;>
          fin_cases u <;> fin_cases v <;>
          simp_all⟩
      left_inv := fun p ↦
        Subtype.ext (Prod.ext rfl (pathTwoAcyclicOrientationEquivBool.left_inv p.1.2))
      right_inv := fun q ↦
        Subtype.ext (Prod.ext rfl (pathTwoAcyclicOrientationEquivBool.right_inv q.1.2)) }
  rw [Fintype.card_congr e]
  decide

/-- Direct $P_2$ reciprocity computation (`L610–628`):
$(-q)^2 \, \widetilde{\chi}_{P_2}^{\mathbf{1}}(q^{-1}, -q - q^2) = 2 q^4 + 2 q^3 + 2 q^2$, matching
both `qChromaticPoly_path_two_one` and the $6$ compatible $(2\text{-coloring}, \rho)$ pairs in
`qChromaticPoly_reciprocity`. -/
theorem qChromaticPoly_path_two_one_invQ_rec :
    ((-ratFuncQ) ^ 2 : RatFunc ℚ) *
        ((qChromaticPoly (SimpleGraph.pathGraph 2) (fun _ ↦ 1)).map invQ.toRingHom).eval
          (-ratFuncQ - ratFuncQ ^ 2) =
      2 * ratFuncQ ^ 4 + 2 * ratFuncQ ^ 3 + 2 * ratFuncQ ^ 2 := by
  have hqp1 : ratFuncQ + 1 ≠ 0 := by
    have hpoly : Polynomial.X + (1 : ℚ[X]) ≠ 0 := by
      intro h
      have hev := congrArg (Polynomial.eval (1 : ℚ)) h
      norm_num at hev
    simpa only [map_add, map_one, ratFuncQ_def] using RatFunc.algebraMap_ne_zero hpoly
  have h1pq : (1 : RatFunc ℚ) + ratFuncQ ≠ 0 := by rwa [add_comm]
  have hq : ratFuncQ ≠ 0 := ratFuncQ_ne_zero
  rw [qChromaticPoly_path_two_one, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  change (-ratFuncQ) ^ 2 *
      (invQ (2 * ratFuncQ ^ 2 / (ratFuncQ + 1)) * (-ratFuncQ - ratFuncQ ^ 2) ^ 2 +
        invQ (-2 * ratFuncQ ^ 2 / (ratFuncQ + 1)) * (-ratFuncQ - ratFuncQ ^ 2)) = _
  simp only [map_div₀, map_mul, map_neg, map_add, map_pow, map_one, map_ofNat, invQ_ratFuncQ]
  field_simp
  ring

/-- The reciprocity sum over the $6$ compatible pairs for $P_2$ and $n = 2$ equals
$2 q^4 + 2 q^3 + 2 q^2$ (`L610–628`). -/
theorem sum_compatibleColoring_path_two_two :
    (∑ p : {p : (Fin 2 → Fin 2) × (SimpleGraph.pathGraph 2).AcyclicOrientation //
          IsCompatibleColoring p.1 p.2},
        ratFuncQ ^ (∑ v : Fin 2, 1 * ((p.1.1 v : ℕ) + 1))) =
      2 * ratFuncQ ^ 4 + 2 * ratFuncQ ^ 3 + 2 * ratFuncQ ^ 2 := by
  have hrec := qChromaticPoly_reciprocity (SimpleGraph.pathGraph 2) (lam := fun _ ↦ 1)
    (fun _ ↦ Nat.one_pos) 2
  have hneg2 : QAnalogue.signedQInt (Units.mk0 ratFuncQ⁻¹ (inv_ne_zero ratFuncQ_ne_zero))
      (-(2 : ℕ)) = -ratFuncQ - ratFuncQ ^ 2 := signedQInt_inv_neg_two
  rw [Fintype.card_fin, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, hneg2] at hrec
  have hsign : (-1 : RatFunc ℚ) ^ 2 * ratFuncQ ^ 2 = (-ratFuncQ) ^ 2 := by ring
  rw [hsign, qChromaticPoly_path_two_one_invQ_rec] at hrec
  convert hrec.symm

end QChromaticReciprocity

end Papers.arxiv_2403_19573
