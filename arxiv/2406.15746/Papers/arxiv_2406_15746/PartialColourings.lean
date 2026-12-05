module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Farr, Kerri Morgan, "Graph
   polynomials: some questions on the edge", arXiv:2406.15746, https://arxiv.org/abs/2406.15746v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MultigraphChromatic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2406_15746.ForcingDynamics

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Polynomials for Partial Colourings, Non-Polynomiality, and Forced $3$-Colouring Benchmarks

This module formalizes the random partial-colouring functions and univariate polynomials of
Section 3.5 (`Polynomials for partial colourings`, lines
918–1158) of Graham Farr and Kerri Morgan, *Graph polynomials: some questions on the edge*
(`arXiv:2406.15746v1`), under standard Lean axioms:

* `partialChromaticFun`, `extendableColoringFun`, `forcedColoringFun` and their univariate
  polynomial lifts `partialChromaticPoly`, `extendableColoringPoly`, `forcedColoringPoly`,
  subset expansions, boundary evaluations at $p = q^{-1}$ and $p = 0$, and the chain of
  inequalities $\mathrm{FC}(G; p, q) \le \mathrm{EC}(G; p, q) \le \mathrm{PC}(G; p, q)$ for
  $0 \le p \le q^{-1}$;
* exact evaluations on $K_2$ and $\overline{K_n}$ proving that $\mathrm{EC}(K_2; p, q)$ and
  $\mathrm{FC}(\overline{K_n}; p, q)$ ($n \ge 1$) are not bivariate polynomials in $(p, q)$;
* algebraic bridges to the Dohmen–Pönitz–Tittmann generalized chromatic polynomial
  (`SimpleGraph.dptChromaticPoly`) and the Borzacchini–Pulito trivariate polynomial
  (`Graph.borzacchiniPulitoPoly`, `SimpleGraph.borzacchiniPulitoPoly`);
* all seven displayed forced $3$-colouring identities (`FC_3` on $\overline{K_n}$, $K_2$, $K_3$,
  $K_{1,2}$, evaluations at $1/3$ and $1/4$, and multiplicativity over disjoint unions
  $G \sqcup H$).

## Source correspondence

Source file: `gph-polys-qns-on-edge-v3.1.tex`
(Section 3.5, lines 918–1158).

## Formalization Notes

* **Dohmen–Pönitz–Tittmann change-of-variables exponent (lines 990 and 994 of
  `arXiv:2406.15746v1`)**: $P(G; x, q) = x^n \mathrm{PC}(G; x^{-1}, q)$ and
  $\mathrm{PC}(G; p, q) = p^n P(G; p^{-1}, q)$, multiplying rather than dividing by $x^n$ and
  $p^n$ (`dptChromaticPoly_eval_eq_partialChromaticFun`,
  `partialChromaticFun_eq_dptChromaticPoly_eval`, and counterexample
  `dptChromaticPoly_fin_one_ne_div` on $K_1$).
* **Palette parameter in $\mathrm{EC}(G; 0, \lambda)$ (line 1030 of `arXiv:2406.15746v1`)**:
  line 1030 writes "$3$-colourable" in place of "$\lambda$-colourable"
  (`extendableColoringFun_eval_zero`).
-/

public section

open Set Function
open scoped BigOperators Graph symmDiff

namespace Papers.arxiv_2406_15746

universe u v

/-! ### 1. Partial Colouring Functions, Polynomials, Evaluations, and Inequalities -/

section PartialColoringFunctions

variable {V : Type u}

/-- Probability weight $p^{|\mathrm{dom}\,f|} (1 - q p)^{n - |\mathrm{dom}\,f|}$ of a partial
$q$-assignment `f` on an $n$-vertex graph under the independent random partial-colouring model. -/
noncomputable def assignWeight (n : ℕ) (p : ℝ) (q : ℕ)
    (f : PartialColorAssignment V q) : ℝ :=
  p ^ f.dom.ncard * (1 - (q : ℝ) * p) ^ (n - f.dom.ncard)

/-- Unfolding characterization of `assignWeight`. -/
theorem assignWeight_def (n : ℕ) (p : ℝ) (q : ℕ) (f : PartialColorAssignment V q) :
    assignWeight n p q f = p ^ f.dom.ncard * (1 - (q : ℝ) * p) ^ (n - f.dom.ncard) := by rfl

/-- Polynomial weight $X^{|\mathrm{dom}\,f|} (1 - q X)^{n - |\mathrm{dom}\,f|} \in \mathbb{Z}[X]$
of a partial $q$-assignment `f` on an $n$-vertex graph. -/
noncomputable def assignPolyWeight (n q : ℕ) (f : PartialColorAssignment V q) :
    Polynomial ℤ :=
  Polynomial.X ^ f.dom.ncard * (1 - Polynomial.C (q : ℤ) * Polynomial.X) ^ (n - f.dom.ncard)

/-- Unfolding characterization of `assignPolyWeight`. -/
theorem assignPolyWeight_def (n q : ℕ) (f : PartialColorAssignment V q) :
    assignPolyWeight n q f =
      Polynomial.X ^ f.dom.ncard *
        (1 - Polynomial.C (q : ℤ) * Polynomial.X) ^ (n - f.dom.ncard) := by rfl

/-- Weighted sum of `assignWeight (Nat.card V) p q` over partial $q$-assignments satisfying `P`. -/
noncomputable def weightedSum (q : ℕ) (P : PartialColorAssignment V q → Prop) (p : ℝ) : ℝ :=
  ∑ᶠ f : PartialColorAssignment V q, {f | P f}.indicator (assignWeight (Nat.card V) p q) f

/-- Unfolding characterization of `weightedSum`. -/
theorem weightedSum_def (q : ℕ) (P : PartialColorAssignment V q → Prop) (p : ℝ) :
    weightedSum q P p =
      ∑ᶠ f : PartialColorAssignment V q,
        {f | P f}.indicator (assignWeight (Nat.card V) p q) f := by
  rfl

/-- Weighted polynomial sum of `assignPolyWeight (Nat.card V) q` over partial $q$-assignments
satisfying `P`. -/
noncomputable def weightedPoly (q : ℕ) (P : PartialColorAssignment V q → Prop) :
    Polynomial ℤ :=
  ∑ᶠ f : PartialColorAssignment V q, {f | P f}.indicator (assignPolyWeight (Nat.card V) q) f

/-- Unfolding characterization of `weightedPoly`. -/
theorem weightedPoly_def (q : ℕ) (P : PartialColorAssignment V q → Prop) :
    weightedPoly q P =
      ∑ᶠ f : PartialColorAssignment V q,
        {f | P f}.indicator (assignPolyWeight (Nat.card V) q) f := by
  rfl

/-- The **partial chromatic function** $\mathrm{PC}(G; p, q)$ (Section 3.5, line 975). -/
noncomputable def partialChromaticFun (G : _root_.SimpleGraph V) (p : ℝ) (q : ℕ) : ℝ :=
  weightedSum q (SimpleGraph.IsPartialColoring G) p

/-- Unfolding characterization of `partialChromaticFun`. -/
theorem partialChromaticFun_def (G : _root_.SimpleGraph V) (p : ℝ) (q : ℕ) :
    partialChromaticFun G p q = weightedSum q (SimpleGraph.IsPartialColoring G) p := by rfl

/-- The **extendable colouring function** $\mathrm{EC}(G; p, q)$ (Section 3.5, line 1027). -/
noncomputable def extendableColoringFun (G : _root_.SimpleGraph V) (p : ℝ) (q : ℕ) : ℝ :=
  weightedSum q (IsExtendable G) p

/-- Unfolding characterization of `extendableColoringFun`. -/
theorem extendableColoringFun_def (G : _root_.SimpleGraph V) (p : ℝ) (q : ℕ) :
    extendableColoringFun G p q = weightedSum q (IsExtendable G) p := by rfl

/-- The **forced colouring function** $\mathrm{FC}(G; p, q)$ (Section 3.5, line 1066). -/
noncomputable def forcedColoringFun (G : _root_.SimpleGraph V) (p : ℝ) (q : ℕ) : ℝ :=
  weightedSum q (ForcesColoring G) p

/-- Unfolding characterization of `forcedColoringFun`. -/
theorem forcedColoringFun_def (G : _root_.SimpleGraph V) (p : ℝ) (q : ℕ) :
    forcedColoringFun G p q = weightedSum q (ForcesColoring G) p := by rfl

/-- Univariate integer polynomial $\mathrm{PC}_q(G; X) \in \mathbb{Z}[X]$ (line 1003). -/
noncomputable def partialChromaticPoly (G : _root_.SimpleGraph V) (q : ℕ) : Polynomial ℤ :=
  weightedPoly q (SimpleGraph.IsPartialColoring G)

/-- Unfolding characterization of `partialChromaticPoly`. -/
theorem partialChromaticPoly_def (G : _root_.SimpleGraph V) (q : ℕ) :
    partialChromaticPoly G q = weightedPoly q (SimpleGraph.IsPartialColoring G) := by rfl

/-- Univariate integer polynomial $\mathrm{EC}_q(G; X) \in \mathbb{Z}[X]$ (line 1052). -/
noncomputable def extendableColoringPoly (G : _root_.SimpleGraph V) (q : ℕ) : Polynomial ℤ :=
  weightedPoly q (IsExtendable G)

/-- Unfolding characterization of `extendableColoringPoly`. -/
theorem extendableColoringPoly_def (G : _root_.SimpleGraph V) (q : ℕ) :
    extendableColoringPoly G q = weightedPoly q (IsExtendable G) := by rfl

/-- Univariate integer polynomial $\mathrm{FC}_q(G; X) \in \mathbb{Z}[X]$ (line 1093). -/
noncomputable def forcedColoringPoly (G : _root_.SimpleGraph V) (q : ℕ) : Polynomial ℤ :=
  weightedPoly q (ForcesColoring G)

/-- Unfolding characterization of `forcedColoringPoly`. -/
theorem forcedColoringPoly_def (G : _root_.SimpleGraph V) (q : ℕ) :
    forcedColoringPoly G q = weightedPoly q (ForcesColoring G) := by rfl

/-- Evaluating `weightedPoly q P` at `p : ℝ` yields `weightedSum q P p`. -/
theorem aeval_weightedPoly [Finite V] (q : ℕ) (P : PartialColorAssignment V q → Prop)
    (p : ℝ) : Polynomial.aeval p (weightedPoly q P) = weightedSum q P p := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype (PartialColorAssignment V q)
  simp only [weightedPoly, weightedSum, finsum_eq_sum_of_fintype, map_sum]
  exact Finset.sum_congr rfl fun f _ ↦ by
    by_cases h : P f <;> simp [h, assignWeight, assignPolyWeight]

/-- Evaluating `partialChromaticPoly G q` at `p : ℝ` yields `partialChromaticFun G p q`. -/
theorem aeval_partialChromaticPoly (G : _root_.SimpleGraph V) [Finite V] (p : ℝ) (q : ℕ) :
    Polynomial.aeval p (partialChromaticPoly G q) = partialChromaticFun G p q :=
  aeval_weightedPoly q _ p

/-- Evaluating `extendableColoringPoly G q` at `p : ℝ` yields `extendableColoringFun G p q`. -/
theorem aeval_extendableColoringPoly (G : _root_.SimpleGraph V) [Finite V] (p : ℝ) (q : ℕ) :
    Polynomial.aeval p (extendableColoringPoly G q) = extendableColoringFun G p q :=
  aeval_weightedPoly q _ p

/-- Evaluating `forcedColoringPoly G q` at `p : ℝ` yields `forcedColoringFun G p q`. -/
theorem aeval_forcedColoringPoly (G : _root_.SimpleGraph V) [Finite V] (p : ℝ) (q : ℕ) :
    Polynomial.aeval p (forcedColoringPoly G q) = forcedColoringFun G p q :=
  aeval_weightedPoly q _ p

private def optWeight (p : ℝ) (q : ℕ) : Option (Fin q) → ℝ
  | none => 1 - (q : ℝ) * p
  | some _ => p

private theorem assignWeight_toOptionEquiv_symm [Fintype V] (p : ℝ) (q : ℕ)
    (φ : V → Option (Fin q)) :
    assignWeight (Nat.card V) p q ((PartialAssignment.toOptionEquiv V (Fin q)).symm φ) =
      ∏ v : V, optWeight p q (φ v) := by
  classical
  let S : Finset V := Finset.univ.filter fun v ↦ (φ v).isSome
  have hdom : ((PartialAssignment.toOptionEquiv V (Fin q)).symm φ).dom.ncard = S.card := by
    have : ((PartialAssignment.toOptionEquiv V (Fin q)).symm φ).dom = (S : Set V) := by
      ext v; simp [S]
    rw [this, ncard_coe_finset]
  rw [assignWeight, hdom, show Nat.card V - S.card = Sᶜ.card by
    rw [Finset.card_compl, Nat.card_eq_fintype_card], ← Finset.prod_mul_prod_compl S]
  congr 1
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun v hv ↦ by cases h : φ v <;> simp_all [S, optWeight]
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun v hv ↦ by
      have := Finset.mem_compl.mp hv; cases h : φ v <;> simp_all [S, optWeight]

private theorem sum_assignWeight_eq_one (V : Type u) [Finite V] (p : ℝ) (q : ℕ) :
    (∑ᶠ f : PartialColorAssignment V q, assignWeight (Nat.card V) p q f) = 1 := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype (PartialColorAssignment V q)
  rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp (PartialAssignment.toOptionEquiv V (Fin q)).symm]
  simp_rw [assignWeight_toOptionEquiv_symm, ← Fintype.prod_sum, Fintype.sum_option, optWeight]
  simp

private theorem weightedSum_eq_finsum_powerset [Finite V] (p : ℝ) (q : ℕ)
    (P : PartialColorAssignment V q → Prop) :
    weightedSum q P p =
      ∑ᶠ C ∈ 𝒫 (Set.univ : Set V),
        (Nat.card {f : PartialColorAssignment V q // f.dom = C ∧ P f} : ℝ) *
          p ^ C.ncard * (1 - (q : ℝ) * p) ^ (Nat.card V - C.ncard) := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype (PartialColorAssignment V q)
  rw [weightedSum, finsum_eq_sum_of_fintype]
  have hbij : BijOn ((↑) : Finset V → Set V) ((Finset.univ : Finset (Finset V)) : Set (Finset V))
      (𝒫 (Set.univ : Set V)) :=
    ⟨fun _ _ ↦ subset_univ _, fun _ _ _ _ h ↦ Finset.coe_inj.mp h,
     fun C _ ↦ ⟨(Set.toFinite C).toFinset, Finset.mem_coe.mpr (Finset.mem_univ _),
       (Set.toFinite C).coe_toFinset⟩⟩
  rw [← finsum_mem_eq_of_bijOn ((↑) : Finset V → Set V) hbij (fun _ _ ↦ rfl),
    finsum_mem_coe_finset,
    ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Finset V)))
      (g := fun f : PartialColorAssignment V q ↦ (Set.toFinite f.dom).toFinset)
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have hc : ∀ f ∈ Finset.univ.filter (fun f : PartialColorAssignment V q ↦
      (Set.toFinite f.dom).toFinset = C),
      {f | P f}.indicator (assignWeight (Nat.card V) p q) f =
      if P f then p ^ (C : Set V).ncard *
        (1 - (q : ℝ) * p) ^ (Nat.card V - (C : Set V).ncard) else 0 := fun f hf ↦ by
    have hd : f.dom = (C : Set V) := by
      rw [← (Finset.mem_filter.mp hf).2, (Set.toFinite f.dom).coe_toFinset]
    by_cases h : P f <;> simp [h, assignWeight, hd]
  rw [Finset.sum_congr rfl hc, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_assoc]
  congr 1; norm_cast
  have hsub : {f : PartialColorAssignment V q //
      f ∈ (Finset.univ.filter fun f : PartialColorAssignment V q ↦
        (Set.toFinite f.dom).toFinset = C).filter P} ≃
      {f : PartialColorAssignment V q // f.dom = (C : Set V) ∧ P f} :=
    Equiv.subtypeEquivRight fun f ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_left_iff]
      exact fun _ ↦ ⟨fun h ↦ by rw [← h, (Set.toFinite f.dom).coe_toFinset],
        fun h ↦ by ext x; simp [h]⟩
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr hsub]

/-- Subset-domain expansion of `partialChromaticFun` (Section 3.5, line 999). -/
theorem partialChromaticFun_eq_finsum_powerset (G : _root_.SimpleGraph V) [Finite V]
    (p : ℝ) (q : ℕ) :
    partialChromaticFun G p q =
      ∑ᶠ C ∈ 𝒫 (Set.univ : Set V),
        ((Polynomial.eval (q : ℤ) (G.induce C).chromaticPolynomial : ℤ) : ℝ) *
          p ^ C.ncard * (1 - (q : ℝ) * p) ^ (Nat.card V - C.ncard) := by
  rw [partialChromaticFun, weightedSum_eq_finsum_powerset]
  refine finsum_mem_congr rfl fun C _ ↦ ?_
  rw [Nat.card_congr (SimpleGraph.partialColoringWithDomEquiv G C (Fin q)),
    ← Int.cast_natCast,
    ← _root_.SimpleGraph.eval_chromaticPolynomial_natCast_eq_natCard (G.induce C) q]

/-- Number $\mathrm{EC}(G, C; q)$ of $q$-extendable partial assignments with domain `C`. -/
noncomputable def extendableColoringCount (G : _root_.SimpleGraph V) (C : Set V) (q : ℕ) : ℕ :=
  Nat.card {f : PartialColorAssignment V q // f.dom = C ∧ IsExtendable G f}

/-- Unfolding characterization of `extendableColoringCount`. -/
theorem extendableColoringCount_def (G : _root_.SimpleGraph V) (C : Set V) (q : ℕ) :
    extendableColoringCount G C q =
      Nat.card {f : PartialColorAssignment V q // f.dom = C ∧ IsExtendable G f} := by rfl

/-- Number $\mathrm{FC}(G, C; q)$ of partial assignments with domain `C` forcing a $q$-colouring. -/
noncomputable def forcedColoringCount (G : _root_.SimpleGraph V) (C : Set V) (q : ℕ) : ℕ :=
  Nat.card {f : PartialColorAssignment V q // f.dom = C ∧ ForcesColoring G f}

/-- Unfolding characterization of `forcedColoringCount`. -/
theorem forcedColoringCount_def (G : _root_.SimpleGraph V) (C : Set V) (q : ℕ) :
    forcedColoringCount G C q =
      Nat.card {f : PartialColorAssignment V q // f.dom = C ∧ ForcesColoring G f} := by rfl

/-- Subset-domain expansion of `extendableColoringFun` (Section 3.5, line 1033). -/
theorem extendableColoringFun_eq_finsum_powerset (G : _root_.SimpleGraph V) [Finite V]
    (p : ℝ) (q : ℕ) :
    extendableColoringFun G p q =
      ∑ᶠ C ∈ 𝒫 (Set.univ : Set V),
        (extendableColoringCount G C q : ℝ) *
          p ^ C.ncard * (1 - (q : ℝ) * p) ^ (Nat.card V - C.ncard) :=
  weightedSum_eq_finsum_powerset p q (IsExtendable G)

/-- Subset-domain expansion of `forcedColoringFun` (Section 3.5, line 1071). -/
theorem forcedColoringFun_eq_finsum_powerset (G : _root_.SimpleGraph V) [Finite V]
    (p : ℝ) (q : ℕ) :
    forcedColoringFun G p q =
      ∑ᶠ C ∈ 𝒫 (Set.univ : Set V),
        (forcedColoringCount G C q : ℝ) *
          p ^ C.ncard * (1 - (q : ℝ) * p) ^ (Nat.card V - C.ncard) :=
  weightedSum_eq_finsum_powerset p q (ForcesColoring G)

private theorem eval_inv_common (G : _root_.SimpleGraph V) [Finite V] {q : ℕ} (hq : 1 ≤ q)
    (P : PartialColorAssignment V q → Prop)
    (hP : ∀ f : PartialColorAssignment V q, f.IsTotal →
      (P f ↔ SimpleGraph.IsPartialColoring G f)) :
    weightedSum q P (q : ℝ)⁻¹ =
      ((q : ℝ) ^ Nat.card V)⁻¹ * ((Polynomial.eval (q : ℤ) G.chromaticPolynomial : ℤ) : ℝ) := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype (PartialColorAssignment V q)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 : 1 - (q : ℝ) * (q : ℝ)⁻¹ = 0 := by field_simp [hq0]; ring
  rw [weightedSum, finsum_eq_sum_of_fintype]
  have ht : ∀ f : PartialColorAssignment V q,
      {f | P f}.indicator (assignWeight (Nat.card V) (q : ℝ)⁻¹ q) f =
      if f.IsTotal ∧ SimpleGraph.IsPartialColoring G f then ((q : ℝ) ^ Nat.card V)⁻¹ else 0 := by
    intro f
    by_cases htot : f.IsTotal
    · have hd : f.dom.ncard = Nat.card V := by
        rw [PartialAssignment.isTotal_iff.mp htot, ncard_univ]
      by_cases hp : SimpleGraph.IsPartialColoring G f
      · rw [Set.indicator_of_mem ((hP f htot).mpr hp), ite_eq_left_iff.mpr fun h ↦
          (h ⟨htot, hp⟩).elim]
        simp [assignWeight, hd, inv_pow]
      · rw [Set.indicator_of_notMem ((hP f htot).not.mpr hp),
          ite_eq_right_iff.mpr fun h ↦ (hp h.2).elim]
    · have hne : Nat.card V - f.dom.ncard ≠ 0 := by
        have hle : f.dom.ncard ≤ Nat.card V := by
          rw [← ncard_univ (α := V)]; exact ncard_le_ncard (subset_univ _) (Set.toFinite _)
        have hneq : f.dom.ncard ≠ Nat.card V := fun he ↦
          htot (eq_of_subset_of_ncard_le (subset_univ _) (by rw [ncard_univ]; omega)
            (Set.toFinite _))
        omega
      have hw : assignWeight (Nat.card V) (q : ℝ)⁻¹ q f = 0 := by
        rw [assignWeight, h0, zero_pow hne, mul_zero]
      by_cases hp : P f
      · rw [Set.indicator_of_mem hp, hw, ite_eq_right_iff.mpr fun h ↦ (htot h.1).elim]
      · rw [Set.indicator_of_notMem hp, ite_eq_right_iff.mpr fun h ↦ (htot h.1).elim]
  simp_rw [ht, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_comm]
  congr 1
  have hsub : {f : PartialColorAssignment V q //
      f ∈ Finset.univ.filter fun f : PartialColorAssignment V q ↦
        f.IsTotal ∧ SimpleGraph.IsPartialColoring G f} ≃
      {f : PartialColorAssignment V q //
        f.dom = (Set.univ : Set V) ∧ SimpleGraph.IsPartialColoring G f} :=
    Equiv.subtypeEquivRight fun f ↦ by simp [PartialAssignment.isTotal_iff]
  have hiso : G.induce (Set.univ : Set V) ≃g G := _root_.SimpleGraph.Iso.comap (Equiv.Set.univ V) G
  have hcard_eq : (Polynomial.eval (q : ℤ) G.chromaticPolynomial : ℤ) =
      ((Finset.univ.filter fun f : PartialColorAssignment V q ↦
        f.IsTotal ∧ SimpleGraph.IsPartialColoring G f).card : ℤ) := by
    rw [← _root_.SimpleGraph.Iso.chromaticPolynomial_eq hiso,
      _root_.SimpleGraph.eval_chromaticPolynomial_natCast_eq_natCard (G.induce Set.univ) q,
      ← Nat.card_congr (SimpleGraph.partialColoringWithDomEquiv G Set.univ (Fin q)),
      ← Nat.card_congr hsub, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard_eq, Int.cast_natCast]

/-- Boundary evaluation $\mathrm{PC}(G; q^{-1}, q) = q^{-n} P(G; q)$ for $q \ge 1$ (line 980). -/
theorem partialChromaticFun_eval_inv (G : _root_.SimpleGraph V) [Finite V] {q : ℕ} (hq : 1 ≤ q) :
    partialChromaticFun G (q : ℝ)⁻¹ q =
      ((q : ℝ) ^ Nat.card V)⁻¹ * ((Polynomial.eval (q : ℤ) G.chromaticPolynomial : ℤ) : ℝ) :=
  eval_inv_common G hq _ fun _ _ ↦ Iff.rfl

/-- Boundary evaluation $\mathrm{EC}(G; q^{-1}, q) = q^{-n} P(G; q)$ for $q \ge 1$ (line 1029). -/
theorem extendableColoringFun_eval_inv (G : _root_.SimpleGraph V) [Finite V] {q : ℕ} (hq : 1 ≤ q) :
    extendableColoringFun G (q : ℝ)⁻¹ q =
      ((q : ℝ) ^ Nat.card V)⁻¹ * ((Polynomial.eval (q : ℤ) G.chromaticPolynomial : ℤ) : ℝ) :=
  eval_inv_common G hq (IsExtendable G) fun f ht ↦
    ⟨IsExtendable.isPartialColoring, fun hp ↦ by rw [isExtendable_def]; exact ⟨f, le_rfl, ht, hp⟩⟩

/-- Boundary evaluation $\mathrm{FC}(G; q^{-1}, q) = q^{-n} P(G; q)$ for $q \ge 1$ (line 1068). -/
theorem forcedColoringFun_eval_inv (G : _root_.SimpleGraph V) [Finite V] {q : ℕ} (hq : 1 ≤ q) :
    forcedColoringFun G (q : ℝ)⁻¹ q =
      ((q : ℝ) ^ Nat.card V)⁻¹ * ((Polynomial.eval (q : ℤ) G.chromaticPolynomial : ℤ) : ℝ) := by
  exact eval_inv_common G hq (ForcesColoring G) fun f ht ↦
    ⟨ForcesColoring.isPartialColoring,
     fun hp ↦ by rw [forcesColoring_def]; exact ⟨f, ForcesTo.refl f, ht, hp⟩⟩

private theorem eval_zero_common [Finite V] (q : ℕ) (P : PartialColorAssignment V q → Prop)
    [Decidable (P PartialAssignment.empty)] :
    weightedSum q P 0 = if P PartialAssignment.empty then 1 else 0 := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype (PartialColorAssignment V q)
  rw [weightedSum, finsum_eq_sum_of_fintype,
    Finset.sum_eq_single PartialAssignment.empty (fun f _ hne ↦ by
      have hd : f.dom ≠ ∅ := fun he ↦
        hne (PartialAssignment.ext_assign he fun _ hv ↦ by simp [he] at hv)
      have hc : f.dom.ncard ≠ 0 := fun h0 ↦ hd ((ncard_eq_zero (Set.toFinite f.dom)).mp h0)
      by_cases hp : P f <;> simp [hp, assignWeight, zero_pow hc])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
  by_cases hp : P PartialAssignment.empty <;> simp [hp, assignWeight]

/-- Boundary evaluation $\mathrm{PC}(G; 0, q) = 1$ (Section 3.5, line 981). -/
theorem partialChromaticFun_eval_zero (G : _root_.SimpleGraph V) [Finite V] (q : ℕ) :
    partialChromaticFun G 0 q = 1 := by
  classical
  rw [partialChromaticFun, eval_zero_common]; simp [SimpleGraph.isPartialColoring_empty]

/-- Boundary evaluation $\mathrm{EC}(G; 0, q) = 1$ iff `G` is $q$-colourable (line 1030). -/
theorem extendableColoringFun_eval_zero (G : _root_.SimpleGraph V) [Finite V] (q : ℕ)
    [Decidable (Nonempty (G.Coloring (Fin q)))] :
    extendableColoringFun G 0 q = if Nonempty (G.Coloring (Fin q)) then 1 else 0 := by
  classical
  rw [extendableColoringFun, eval_zero_common]
  by_cases h : Nonempty (G.Coloring (Fin q))
  · simp [h, (isExtendable_empty_iff G q).mpr h]
  · simp [h, (isExtendable_empty_iff G q).not.mpr h]

/-- Boundary evaluation $\mathrm{FC}(G; 0, q) = 1$ iff `empty` forces a $q$-colouring of `G`. -/
theorem forcedColoringFun_eval_zero (G : _root_.SimpleGraph V) [Finite V] (q : ℕ)
    [Decidable (ForcesColoring G (PartialAssignment.empty : PartialColorAssignment V q))] :
    forcedColoringFun G 0 q =
      if ForcesColoring G (PartialAssignment.empty : PartialColorAssignment V q) then 1 else 0 :=
  eval_zero_common q (ForcesColoring G)

private theorem not_exists_bivariatePoly_of_step (F : ℝ → ℕ → ℝ) (c₁ c₂ : ℝ) (hne : c₁ ≠ c₂)
    (h1 : F 0 1 = c₁) (h2 : ∀ m : ℕ, F 0 (m + 2) = c₂) :
    ¬ ∃ P : MvPolynomial (Fin 2) ℝ, ∀ (p : ℝ) (q : ℕ),
      F p q = MvPolynomial.eval ![p, (q : ℝ)] P := by
  rintro ⟨P, hP⟩
  have hcomp : ∀ (R : MvPolynomial (Fin 2) ℝ) (q : ℕ),
      Polynomial.eval (q : ℝ) (MvPolynomial.aeval ![0, Polynomial.X] R) =
        MvPolynomial.eval ![0, (q : ℝ)] R := fun R q ↦ by
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, Polynomial.eval_add, ih₁, ih₂]
    | mul_X p' i ih =>
      fin_cases i
      · simp [map_mul]
      · simp [map_mul, Polynomial.eval_mul, ih]
  let Q : Polynomial ℝ := MvPolynomial.aeval ![0, Polynomial.X] P
  have hev : ∀ q : ℕ, Q.eval (q : ℝ) = F 0 q := fun q ↦ (hcomp P q).trans (hP 0 q).symm
  have hinj : Injective (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ)) := fun _ _ h ↦ by
    have := Nat.cast_injective (R := ℝ) h; omega
  have hQ : Q = Polynomial.C c₂ := sub_eq_zero.mp <|
    Polynomial.eq_of_infinite_eval_eq (Q - Polynomial.C c₂) 0 <|
      (Set.infinite_range_of_injective hinj).mono <| by
        rintro _ ⟨m, rfl⟩
        change (Q - Polynomial.C c₂).eval ((m + 2 : ℕ) : ℝ) = Polynomial.eval _ 0
        rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, hev (m + 2), h2 m,
          sub_self]
  have h01 := hev 1; rw [hQ, Polynomial.eval_C, h1] at h01; exact hne h01.symm

/-- For $q = 1$, $\mathrm{EC}(K_2; p, 1) = 0$ (`eq:EC-null`, line 1043). -/
theorem extendableColoringFun_top_fin_two_one (p : ℝ) :
    extendableColoringFun (⊤ : _root_.SimpleGraph (Fin 2)) p 1 = 0 := by
  cases nonempty_fintype (PartialColorAssignment (Fin 2) 1)
  rw [extendableColoringFun, weightedSum, finsum_eq_sum_of_fintype]
  refine Finset.sum_eq_zero fun f _ ↦ Set.indicator_of_notMem (fun he ↦ ?_) _
  obtain ⟨col, _⟩ := (isExtendable_iff_exists_coloring _ _).mp he
  exact col.valid (by decide : (⊤ : _root_.SimpleGraph (Fin 2)).Adj 0 1) (Subsingleton.elim _ _)

/-- For $q \ge 2$, $\mathrm{EC}(K_2; p, q) = 1 - q p^2$ (`eq:EC-null`, line 1044). -/
theorem extendableColoringFun_top_fin_two_of_two_le (p : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    extendableColoringFun (⊤ : _root_.SimpleGraph (Fin 2)) p q = 1 - (q : ℝ) * p ^ 2 := by
  classical
  let e := PartialAssignment.toOptionEquiv (Fin 2) (Fin q)
  have hbad : ∀ φ : Fin 2 → Option (Fin q),
      ¬ IsExtendable (⊤ : _root_.SimpleGraph (Fin 2)) (e.symm φ) ↔
        ∃ c : Fin q, φ = fun _ ↦ some c := fun φ ↦ by
    refine ⟨fun hne ↦ ?_, fun ⟨c, hc⟩ he ↦ by
      subst hc
      exact SimpleGraph.isPartialColoring_iff_adj_ne.mp he.isPartialColoring
        (by decide : (⊤ : _root_.SimpleGraph (Fin 2)).Adj 0 1) (by simp [e]) (by simp [e]) rfl⟩
    by_contra hno; apply hne; rw [isExtendable_iff_exists_coloring]
    let z0 : Fin q := ⟨0, by omega⟩; let z1 : Fin q := ⟨1, by omega⟩
    let c0 : Fin q := (φ 0).getD (if φ 1 = some z0 then z1 else z0)
    let c1 : Fin q := (φ 1).getD (if c0 = z0 then z1 else z0)
    have h01 : c0 ≠ c1 := by
      cases h0 : φ 0 with
      | none =>
        cases h1 : φ 1 with
        | none => simp [c0, c1, h0, h1, z0, z1, Fin.ext_iff]
        | some b =>
          simp only [c0, c1, h0, h1, Option.getD_none, Option.getD_some]
          split_ifs with heq <;> intro he <;> simp_all [z0, z1, Fin.ext_iff]
      | some a =>
        cases h1 : φ 1 with
        | none =>
          simp only [c0, c1, h0, h1, Option.getD_none, Option.getD_some]
          split_ifs with heq <;> intro he <;> simp_all [z0, z1, Fin.ext_iff]
        | some b =>
          intro he
          have hab : a = b := by simp only [c0, c1, h0, h1, Option.getD_some] at he; exact he
          subst hab
          exact hno ⟨a, funext fun i ↦ by fin_cases i <;> simp [h0, h1]⟩
    refine ⟨_root_.SimpleGraph.Coloring.mk (fun i ↦ if i = 0 then c0 else c1) fun {u v} _ ↦ by
      fin_cases u <;> fin_cases v <;> simp_all [h01.symm],
      ⟨fun _ _ ↦ mem_univ _, fun ⟨i, hi⟩ ↦ Option.some_injective _ ?_⟩⟩
    fin_cases i
    · cases h0 : φ 0 with
      | none => simp [e, h0] at hi
      | some a =>
        have hc0 : c0 = a := by simp [c0, h0]
        change some c0 = _
        exact (congr_arg some hc0).trans (h0.symm.trans (Option.some_get hi).symm)
    · cases h1 : φ 1 with
      | none => simp [e, h1] at hi
      | some b =>
        have hc1 : c1 = b := by simp [c1, h1]
        change some c1 = _
        exact (congr_arg some hc1).trans (h1.symm.trans (Option.some_get hi).symm)
  cases nonempty_fintype (PartialColorAssignment (Fin 2) q)
  have h1 := sum_assignWeight_eq_one (Fin 2) p q
  rw [finsum_eq_sum_of_fintype] at h1
  rw [extendableColoringFun, weightedSum, finsum_eq_sum_of_fintype]
  have hdiff : (∑ f : PartialColorAssignment (Fin 2) q, assignWeight (Nat.card (Fin 2)) p q f) -
      (∑ f : PartialColorAssignment (Fin 2) q,
        {f | IsExtendable (⊤ : _root_.SimpleGraph (Fin 2)) f}.indicator
          (assignWeight (Nat.card (Fin 2)) p q) f) = (q : ℝ) * p ^ 2 := by
    rw [← Finset.sum_sub_distrib, ← Equiv.sum_comp e.symm]
    have hterm : ∀ φ : Fin 2 → Option (Fin q),
        assignWeight (Nat.card (Fin 2)) p q (e.symm φ) -
          {f | IsExtendable (⊤ : _root_.SimpleGraph (Fin 2)) f}.indicator
            (assignWeight (Nat.card (Fin 2)) p q) (e.symm φ) =
          if ∃ c : Fin q, φ = fun _ ↦ some c then p ^ 2 else 0 := fun φ ↦ by
      by_cases he : IsExtendable (⊤ : _root_.SimpleGraph (Fin 2)) (e.symm φ)
      · have hnb : ¬ ∃ c : Fin q, φ = fun _ ↦ some c := (hbad φ).not.mp (not_not.mpr he)
        rw [Set.indicator_of_mem he, sub_self, ite_eq_right_iff.mpr fun h ↦ (hnb h).elim]
      · obtain ⟨c, rfl⟩ := (hbad φ).mp he
        rw [Set.indicator_of_notMem he, sub_zero, ite_eq_left_iff.mpr fun h ↦ (h ⟨c, rfl⟩).elim,
          assignWeight_toOptionEquiv_symm]; simp [optWeight, sq]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1; norm_cast
    rw [show (Finset.univ.filter fun φ : Fin 2 → Option (Fin q) ↦ ∃ c : Fin q, φ = fun _ ↦ some c) =
        Finset.univ.image (fun c : Fin q ↦ (fun _ : Fin 2 ↦ some c)) by ext φ; simp [eq_comm],
      Finset.card_image_of_injective _ fun _ _ h ↦ Option.some_injective _ (congr_fun h 0),
      Finset.card_univ, Fintype.card_fin]
  linarith

/-- Non-polynomiality of $\mathrm{EC}(K_2; p, q)$ in $(p, q)$ (lines 1048–1050). -/
theorem not_exists_bivariatePoly_extendableColoringFun_top_fin_two :
    ¬ ∃ P : MvPolynomial (Fin 2) ℝ, ∀ (p : ℝ) (q : ℕ),
      extendableColoringFun (⊤ : _root_.SimpleGraph (Fin 2)) p q =
        MvPolynomial.eval ![p, (q : ℝ)] P :=
  not_exists_bivariatePoly_of_step _ 0 1 (by norm_num)
    (extendableColoringFun_top_fin_two_one 0)
    (fun m ↦ by rw [extendableColoringFun_top_fin_two_of_two_le 0 (q := m + 2) (by omega)]; ring)

/-- For $q = 1$, $\mathrm{FC}(\overline{K_n}; p, 1) = 1$ (`eq:FC-null`, line 1080). -/
theorem forcedColoringFun_bot_fin_one (n : ℕ) (p : ℝ) :
    forcedColoringFun (⊥ : _root_.SimpleGraph (Fin n)) p 1 = 1 := by
  have hall : ∀ f : PartialColorAssignment (Fin n) 1,
      ForcesColoring (⊥ : _root_.SimpleGraph (Fin n)) f := fun f ↦ by
    have hext : IsExtendable (⊥ : _root_.SimpleGraph (Fin n)) f :=
      (isExtendable_iff_exists_coloring _ _).mpr
        ⟨_root_.SimpleGraph.Coloring.mk (fun _ ↦ 0) fun h ↦ False.elim h,
          ⟨fun _ _ ↦ mem_univ _, fun _ ↦ Subsingleton.elim _ _⟩⟩
    refine (forcesColoring_iff_forall_eventuallyForces hext).mpr fun v ↦ ?_
    by_cases hv : v ∈ f.dom
    · exact ⟨f, ForcesTo.refl f, hv⟩
    · have hemp : neighborColors (⊥ : _root_.SimpleGraph (Fin n)) f v = ∅ := by ext c; simp
      have hfv : IsImmediatelyForced (⊥ : _root_.SimpleGraph (Fin n)) f v := by
        rw [isImmediatelyForced_def]; exact ⟨le_rfl, hv, by rw [hemp, Finset.card_empty]⟩
      exact ⟨forceStep _ f v, ForcesTo.step (ForcesTo.refl f) hfv,
        (dom_forceStep_of_forced hfv).symm ▸ mem_insert v f.dom⟩
  rw [forcedColoringFun, weightedSum,
    finsum_congr fun f ↦ Set.indicator_of_mem (hall f) _, sum_assignWeight_eq_one]

/-- For $q \ge 2$, $\mathrm{FC}(\overline{K_n}; p, q) = (q p)^n$ (`eq:FC-null`, line 1081). -/
theorem forcedColoringFun_bot_fin_of_two_le (n : ℕ) (p : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    forcedColoringFun (⊥ : _root_.SimpleGraph (Fin n)) p q = ((q : ℝ) * p) ^ n := by
  classical
  cases nonempty_fintype (PartialColorAssignment (Fin n) q)
  have hiff : ∀ f : PartialColorAssignment (Fin n) q,
      ForcesColoring (⊥ : _root_.SimpleGraph (Fin n)) f ↔ f.IsTotal := fun f ↦ by
    rw [forcesColoring_def]
    refine ⟨fun ⟨g, hfg, ht, _⟩ ↦ ?_, fun ht ↦ ⟨f, ForcesTo.refl f, ht,
      SimpleGraph.isPartialColoring_iff_adj_ne.mpr fun _ _ h ↦ False.elim h⟩⟩
    cases hfg with
    | refl => exact ht
    | @step k w _ hv =>
      have hemp : neighborColors (⊥ : _root_.SimpleGraph (Fin n)) k w = ∅ := by ext c; simp
      have := hv.2.2; rw [hemp, Finset.card_empty] at this; omega
  rw [forcedColoringFun, weightedSum, finsum_eq_sum_of_fintype]
  have ht : ∀ f : PartialColorAssignment (Fin n) q,
      {f | ForcesColoring (⊥ : _root_.SimpleGraph (Fin n)) f}.indicator
        (assignWeight (Nat.card (Fin n)) p q) f = if f.IsTotal then p ^ n else 0 := fun f ↦ by
    by_cases h : f.IsTotal
    · have hd : f.dom.ncard = n := by
        rw [PartialAssignment.isTotal_iff.mp h, ncard_univ, Nat.card_fin]
      rw [Set.indicator_of_mem ((hiff f).mpr h), ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
      simp [assignWeight, hd]
    · rw [Set.indicator_of_notMem ((hiff f).not.mpr h), ite_eq_right_iff.mpr fun hh ↦ (h hh).elim]
  simp_rw [ht, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hsub : {f : PartialColorAssignment (Fin n) q //
      f ∈ Finset.univ.filter (PartialAssignment.IsTotal (V := Fin n) (Λ := Fin q))} ≃
      {f : PartialColorAssignment (Fin n) q // f.IsTotal} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter_univ _
  have hc : (Finset.univ.filter (PartialAssignment.IsTotal (V := Fin n) (Λ := Fin q))).card =
      q ^ n := by
    rw [← Fintype.card_coe, Fintype.card_congr hsub,
      Fintype.card_congr (PartialAssignment.totalEquiv (V := Fin n) (Λ := Fin q)),
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [hc, Nat.cast_pow, mul_pow]

/-- Non-polynomiality of $\mathrm{FC}(\overline{K_n}; p, q)$ in $(p, q)$ for $n \ge 1$
(lines 1089–1090). -/
theorem not_exists_bivariatePoly_forcedColoringFun_bot_fin {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ P : MvPolynomial (Fin 2) ℝ, ∀ (p : ℝ) (q : ℕ),
      forcedColoringFun (⊥ : _root_.SimpleGraph (Fin n)) p q =
        MvPolynomial.eval ![p, (q : ℝ)] P :=
  not_exists_bivariatePoly_of_step _ 1 0 (by norm_num) (forcedColoringFun_bot_fin_one n 0)
    (fun m ↦ by
      rw [forcedColoringFun_bot_fin_of_two_le n 0 (q := m + 2) (by omega), mul_zero,
        zero_pow (by omega)])

private theorem weightedSum_mono [Finite V] {p : ℝ} (hp : 0 ≤ p) {q : ℕ} (hqp : (q : ℝ) * p ≤ 1)
    {P Q : PartialColorAssignment V q → Prop} (hPQ : ∀ f, P f → Q f) :
    weightedSum q P p ≤ weightedSum q Q p := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype (PartialColorAssignment V q)
  rw [weightedSum, weightedSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  have hw : 0 ≤ assignWeight (Nat.card V) p q f :=
    mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hqp) _)
  by_cases hP : P f
  · rw [Set.indicator_of_mem hP, Set.indicator_of_mem (hPQ f hP)]
  · rw [Set.indicator_of_notMem hP]
    by_cases hQ : Q f
    · rw [Set.indicator_of_mem hQ]; exact hw
    · rw [Set.indicator_of_notMem hQ]

/-- Inequality $\mathrm{FC}(G; p, q) \le \mathrm{EC}(G; p, q)$ for $0 \le p$, $q p \le 1$
(line 1098). -/
theorem forcedColoringFun_le_extendableColoringFun (G : _root_.SimpleGraph V) [Finite V]
    {p : ℝ} (hp : 0 ≤ p) {q : ℕ} (hqp : (q : ℝ) * p ≤ 1) :
    forcedColoringFun G p q ≤ extendableColoringFun G p q :=
  weightedSum_mono hp hqp fun _ h ↦ h.isExtendable

/-- Inequality $\mathrm{EC}(G; p, q) \le \mathrm{PC}(G; p, q)$ for $0 \le p$, $q p \le 1$
(line 1098). -/
theorem extendableColoringFun_le_partialChromaticFun (G : _root_.SimpleGraph V) [Finite V]
    {p : ℝ} (hp : 0 ≤ p) {q : ℕ} (hqp : (q : ℝ) * p ≤ 1) :
    extendableColoringFun G p q ≤ partialChromaticFun G p q :=
  weightedSum_mono hp hqp fun _ h ↦ h.isPartialColoring

end PartialColoringFunctions

/-! ### 2. Bridges to Dohmen–Pönitz–Tittmann and Borzacchini–Pulito Polynomials -/

section PolynomialBridges

variable {α : Type u} {β : Type v} {V : Type u}

/-- The **Dohmen–Pönitz–Tittmann generalized chromatic polynomial** $P(G; X_0, X_1)$
(lines 983–1001). -/
noncomputable def SimpleGraph.dptChromaticPoly (G : _root_.SimpleGraph V) [Finite V] :
    MvPolynomial (Fin 2) ℤ :=
  ∑ᶠ C ∈ 𝒫 (Set.univ : Set V),
    Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)
        (G.induce C).chromaticPolynomial *
      (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (Nat.card V - C.ncard)

/-- Unfolding characterization of `SimpleGraph.dptChromaticPoly`. -/
theorem SimpleGraph.dptChromaticPoly_def (G : _root_.SimpleGraph V) [Finite V] :
    SimpleGraph.dptChromaticPoly G =
      ∑ᶠ C ∈ 𝒫 (Set.univ : Set V),
        Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)
            (G.induce C).chromaticPolynomial *
          (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (Nat.card V - C.ncard) := by rfl

/-- Change of variables $P(G; x, q) = x^n \mathrm{PC}(G; x^{-1}, q)$ for $x \ne 0$
(cf. line 990, with corrected $x^n$ factor). -/
theorem dptChromaticPoly_eval_eq_partialChromaticFun (G : _root_.SimpleGraph V) [Finite V]
    {x : ℝ} (hx : x ≠ 0) (q : ℕ) :
    MvPolynomial.aeval ![x, (q : ℝ)] (SimpleGraph.dptChromaticPoly G) =
      x ^ Nat.card V * partialChromaticFun G x⁻¹ q := by
  have hfin : (𝒫 (Set.univ : Set V)).Finite := (Set.toFinite (Set.univ : Set V)).powerset
  rw [SimpleGraph.dptChromaticPoly_def, partialChromaticFun_eq_finsum_powerset,
    finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have hle : C.ncard ≤ Nat.card V := by
    rw [← ncard_univ (α := V)]; exact ncard_le_ncard (subset_univ _) (Set.toFinite _)
  have haev : MvPolynomial.aeval ![x, (q : ℝ)]
      (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)
        (G.induce C).chromaticPolynomial) =
      ((Polynomial.eval (q : ℤ) (G.induce C).chromaticPolynomial : ℤ) : ℝ) := by
    induction (G.induce C).chromaticPolynomial using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | monomial k a => simp
  have hpow : (x - (q : ℝ)) ^ (Nat.card V - C.ncard) =
      x ^ Nat.card V * ((x⁻¹) ^ C.ncard * (1 - (q : ℝ) * x⁻¹) ^ (Nat.card V - C.ncard)) := by
    have h1 : x - (q : ℝ) = x * (1 - (q : ℝ) * x⁻¹) := by field_simp [hx]
    have h2 : x ^ (Nat.card V - C.ncard) = x ^ Nat.card V * (x⁻¹) ^ C.ncard := by
      have := congr_arg (· * (x⁻¹) ^ C.ncard) (pow_sub_mul_pow x hle)
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one] at this
      exact this
    rw [h1, mul_pow, h2]; ring
  simp only [map_mul, map_pow, map_sub, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, haev, hpow]; ring

/-- Inverse change of variables $\mathrm{PC}(G; p, q) = p^n P(G; p^{-1}, q)$ for $p \ne 0$
(cf. line 994, with corrected $p^n$ factor). -/
theorem partialChromaticFun_eq_dptChromaticPoly_eval (G : _root_.SimpleGraph V) [Finite V]
    {p : ℝ} (hp : p ≠ 0) (q : ℕ) :
    partialChromaticFun G p q =
      p ^ Nat.card V * MvPolynomial.aeval ![p⁻¹, (q : ℝ)] (SimpleGraph.dptChromaticPoly G) := by
  rw [dptChromaticPoly_eval_eq_partialChromaticFun G (inv_ne_zero hp) q, inv_inv, ← mul_assoc,
    ← mul_pow, mul_inv_cancel₀ hp, one_pow, one_mul]

/-- Erratum witness for line 990: on $K_1$ at $(x, q) = (2, 1)$,
$P(K_1; 2, 1) = 2 \ne \tfrac{1}{2} = \mathrm{PC}(K_1; 2^{-1}, 1) / 2^1$. -/
theorem dptChromaticPoly_fin_one_ne_div :
    MvPolynomial.aeval ![(2 : ℝ), (1 : ℝ)]
        (SimpleGraph.dptChromaticPoly (⊥ : _root_.SimpleGraph (Fin 1))) ≠
      partialChromaticFun (⊥ : _root_.SimpleGraph (Fin 1)) (2 : ℝ)⁻¹ 1 / (2 : ℝ) ^ 1 := by
  have h1 := dptChromaticPoly_eval_eq_partialChromaticFun (⊥ : _root_.SimpleGraph (Fin 1))
    (x := (2 : ℝ)) (by norm_num) 1
  simp only [Nat.cast_one, Nat.card_fin] at h1
  have hp : ∀ f : PartialColorAssignment (Fin 1) 1,
      SimpleGraph.IsPartialColoring (⊥ : _root_.SimpleGraph (Fin 1)) f :=
    fun f ↦ SimpleGraph.isPartialColoring_iff_adj_ne.mpr fun _ _ h ↦ False.elim h
  have hpc : partialChromaticFun (⊥ : _root_.SimpleGraph (Fin 1)) (2 : ℝ)⁻¹ 1 = 1 := by
    rw [partialChromaticFun, weightedSum, finsum_congr fun f ↦ Set.indicator_of_mem (hp f) _,
      sum_assignWeight_eq_one]
  rw [h1, hpc]; norm_num

/-- The **Borzacchini–Pulito trivariate polynomial**
$\mathrm{BP}(G; X_0, X_1, X_2) = \sum_{X \subseteq E(G)} X_0^{|X|} X_1^{k(X)} X_2^{\nu(X)}$
(line 1011). -/
noncomputable def Graph.borzacchiniPulitoPoly (G : _root_.Graph α β) : MvPolynomial (Fin 3) ℤ :=
  ∑ᶠ X ∈ 𝒫 E(G),
    MvPolynomial.X 0 ^ X.ncard * MvPolynomial.X 1 ^ (G.restrict X).componentCount *
      MvPolynomial.X 2 ^ (Graph.nu G X)

/-- Unfolding characterization of `Graph.borzacchiniPulitoPoly`. -/
theorem Graph.borzacchiniPulitoPoly_def (G : _root_.Graph α β) :
    Graph.borzacchiniPulitoPoly G =
      ∑ᶠ X ∈ 𝒫 E(G),
        MvPolynomial.X 0 ^ X.ncard * MvPolynomial.X 1 ^ (G.restrict X).componentCount *
          MvPolynomial.X 2 ^ (Graph.nu G X) := by
  rw [Graph.borzacchiniPulitoPoly]

/-- The Borzacchini–Pulito polynomial of a simple graph `G`. -/
noncomputable def SimpleGraph.borzacchiniPulitoPoly (G : _root_.SimpleGraph V) :
    MvPolynomial (Fin 3) ℤ :=
  Graph.borzacchiniPulitoPoly (_root_.Graph.ofSimpleGraph G)

/-- Unfolding characterization of `SimpleGraph.borzacchiniPulitoPoly`. -/
theorem SimpleGraph.borzacchiniPulitoPoly_def (G : _root_.SimpleGraph V) :
    SimpleGraph.borzacchiniPulitoPoly G =
      Graph.borzacchiniPulitoPoly (_root_.Graph.ofSimpleGraph G) := by rfl

/-- Isolated-free component expansion of `Graph.borzacchiniPulitoPoly` (line 1013). -/
theorem Graph.borzacchiniPulitoPoly_eq_kappa (G : _root_.Graph α β) [Finite V(G)] :
    Graph.borzacchiniPulitoPoly G =
      ∑ᶠ X ∈ 𝒫 E(G),
        MvPolynomial.X 0 ^ X.ncard *
          MvPolynomial.X 1 ^ ((Graph.kappa G) X + V(G).ncard - (Graph.nu G) X) *
          MvPolynomial.X 2 ^ (Graph.nu G X) :=
  finsum_mem_congr rfl fun _ hX ↦ by rw [Graph.componentCount_restrict_eq_kappa_add_sub hX]

/-- Graphic-rank expansion of `Graph.borzacchiniPulitoPoly` (line 1014). -/
theorem Graph.borzacchiniPulitoPoly_eq_rank (G : _root_.Graph α β) [Finite V(G)] :
    Graph.borzacchiniPulitoPoly G =
      ∑ᶠ X ∈ 𝒫 E(G),
        MvPolynomial.X 0 ^ X.ncard *
          MvPolynomial.X 1 ^ (V(G).ncard - G.cycleMatroid.rk X) *
          MvPolynomial.X 2 ^ (Graph.nu G X) := by
  refine finsum_mem_congr rfl fun X hX ↦ ?_
  have _ : Finite V(G.restrict X) := by rw [_root_.Graph.vertexSet_restrict]; infer_instance
  have hle : (G.restrict X).componentCount ≤ V(G).ncard := by
    simpa [_root_.Graph.vertexSet_restrict] using (G.restrict X).componentCount_le_ncard_vertexSet
  rw [Graph.cycleMatroid_rk_eq_ncard_vertexSet_sub_componentCount hX, Nat.sub_sub_self hle]

/-- Specialization of Borzacchini–Pulito to $\mathrm{PC}(G; p, q)$:
$q^n \mathrm{PC}(G; p, q) = \mathrm{BP}(G; -1, q, q p)$ (line 1005). -/
theorem SimpleGraph.borzacchiniPulitoPoly_spec_partialChromaticFun (G : _root_.SimpleGraph V)
    [Finite V] (q : ℕ) (p : ℝ) :
    (q : ℝ) ^ Nat.card V * partialChromaticFun G p q =
      MvPolynomial.aeval ![-1, (q : ℝ), (q : ℝ) * p] (SimpleGraph.borzacchiniPulitoPoly G) := by
  classical
  cases nonempty_fintype V
  let M := _root_.Graph.ofSimpleGraph G
  have _ : Finite V(M) := by rw [_root_.Graph.vertexSet_ofSimpleGraph]; infer_instance
  have hind_le : ∀ C : Finset V, M.induce (C : Set V) ≤ M := fun C ↦
    _root_.Graph.induce_le (by simp [M])
  have hind_poly : ∀ C : Finset V,
      (G.induce (C : Set V)).chromaticPolynomial = (M.induce (C : Set V)).chromaticPoly :=
    fun C ↦ by
      have _ : Finite V(M.induce (C : Set V)) := by
        simp only [_root_.Graph.vertexSet_induce, SetLike.coe_sort_coe]; infer_instance
      have _ : Finite E(M.induce (C : Set V)) :=
        (Set.toFinite E(M)).subset (hind_le C).edgeSet_mono
      refine Polynomial.eq_of_infinite_eval_eq _ _ <|
        (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono <| by
          rintro _ ⟨k, rfl⟩
          change Polynomial.eval (k : ℤ) (G.induce (C : Set V)).chromaticPolynomial =
            Polynomial.eval (k : ℤ) (M.induce (C : Set V)).chromaticPoly
          rw [_root_.SimpleGraph.eval_chromaticPolynomial_natCast_eq_natCard,
            _root_.Graph.eval_natCast_chromaticPoly]
          congr 1
          refine Nat.card_congr
            { toFun := fun col ↦ ⟨fun v ↦ col ⟨v.1, by simpa [M] using v.2⟩,
                fun {e x y} hl hx hy ↦ by
                  rw [_root_.Graph.induce_isLink, _root_.Graph.ofSimpleGraph_isLink] at hl
                  have he : s(x, y) ∈ G.edgeSet := hl.1.1 ▸ hl.1.2
                  have hadj : G.Adj x y := by simpa using he
                  exact col.valid (v := ⟨x, by simpa [M] using hx⟩)
                    (w := ⟨y, by simpa [M] using hy⟩) (_root_.SimpleGraph.comap_adj.mpr hadj)⟩
              invFun := fun col ↦ _root_.SimpleGraph.Coloring.mk
                (fun v ↦ col ⟨v.1, by simp [M, v.2]⟩) fun {x y} ha ↦
                  col.ne_of_isLink' ((_root_.Graph.induce_isLink ..).mpr
                    ⟨(_root_.Graph.ofSimpleGraph_isLink ..).mpr ⟨rfl, by simpa using ha⟩,
                      x.2, y.2⟩)
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
  have hE_iff : ∀ (C : Finset V) (X : Set (Sym2 V)), X ⊆ E(M) →
      (X ⊆ E(M.induce (C : Set V)) ↔ (Graph.incidentVertices M X) ⊆ (C : Set V)) := fun C X hX ↦ by
    refine ⟨fun hXC v hv ↦ ?_, fun hVC e heX ↦ ?_⟩
    · obtain ⟨_, e, heX, hinc⟩ := Graph.mem_incidentVertices_iff.mp hv
      obtain ⟨a, b, hl⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet (hXC heX)
      have hl' := (_root_.Graph.induce_isLink ..).mp hl
      rcases hinc.eq_or_eq_of_isLink hl'.1 with rfl | rfl
      · exact hl'.2.1
      · exact hl'.2.2
    · obtain ⟨a, b, hl⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet (hX heX)
      exact ((_root_.Graph.induce_isLink ..).mpr
        ⟨hl, hVC ⟨hl.left_mem, e, heX, hl.inc_left⟩,
          hVC ⟨hl.right_mem, e, heX, hl.inc_right⟩⟩).edge_mem
  have hcomp_eq : ∀ (C : Finset V) (X : Set (Sym2 V)), X ⊆ E(M.induce (C : Set V)) →
      ((M.induce (C : Set V)).restrict X).componentCount + Nat.card V =
        (M.restrict X).componentCount + C.card := fun C X hXC ↦ by
    have hX : X ⊆ E(M) := hXC.trans (hind_le C).edgeSet_mono
    have hinc : Graph.incidentVertices (M.induce (C : Set V)) X = Graph.incidentVertices M X := by
      ext v; simp only [Graph.mem_incidentVertices_iff_exists_inc]
      refine ⟨fun ⟨e, he, y, hl⟩ ↦ ⟨e, he, y, hl.1⟩, fun ⟨e, he, hi⟩ ↦ ?_⟩
      obtain ⟨a, b, hl⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet (hXC he)
      rcases hi.eq_or_eq_of_isLink ((_root_.Graph.induce_isLink ..).mp hl).1 with rfl | rfl
      · exact ⟨e, he, hl.inc_left⟩
      · exact ⟨e, he, hl.inc_right⟩
    have hsubG : ((M.induce (C : Set V)).restrict X).induce
        (Graph.incidentVertices (M.induce (C : Set V)) X) =
        (M.restrict X).induce (Graph.incidentVertices M X) := by
      refine _root_.Graph.ext (by simp [hinc]) fun e u v ↦ ?_
      simp only [_root_.Graph.induce_isLink, _root_.Graph.restrict_isLink, hinc]
      refine ⟨fun ⟨⟨he, hl⟩, hu, hv⟩ ↦ ⟨⟨he, hl.1⟩, hu, hv⟩, fun ⟨⟨he, hl⟩, hu, hv⟩ ↦ ?_⟩
      have hVC := (hE_iff C X hX).mp hXC
      exact ⟨⟨he, hl, hVC hu, hVC hv⟩, hu, hv⟩
    have hnu : Graph.nu (M.induce (C : Set V)) X = Graph.nu M X := by simp [Graph.nu_def, hinc]
    have hka : Graph.kappa (M.induce (C : Set V)) X = Graph.kappa M X := by
      simp [Graph.kappa_def, hsubG]
    have _ : Finite V(M.induce (C : Set V)) := by
      simp only [_root_.Graph.vertexSet_induce, SetLike.coe_sort_coe]; infer_instance
    have h1 := Graph.componentCount_restrict_add_nu (G := M.induce (C : Set V)) hXC
    have h2 := Graph.componentCount_restrict_add_nu (G := M) hX
    have hVC : V(M.induce (C : Set V)).ncard = C.card := by simp [M, ncard_coe_finset]
    have hVM : V(M).ncard = Nat.card V := by simp [M, ncard_univ]
    omega
  have hEM_fin : (𝒫 E(M)).Finite := (Set.toFinite E(M)).powerset
  have hbijV : BijOn ((↑) : Finset V → Set V) ((Finset.univ : Finset (Finset V)) : Set (Finset V))
      (𝒫 (Set.univ : Set V)) :=
    ⟨fun _ _ ↦ subset_univ _, fun _ _ _ _ h ↦ Finset.coe_inj.mp h,
     fun C _ ↦ ⟨(Set.toFinite C).toFinset, Finset.mem_coe.mpr (Finset.mem_univ _),
       (Set.toFinite C).coe_toFinset⟩⟩
  rw [partialChromaticFun_eq_finsum_powerset, ← finsum_mem_eq_of_bijOn _ hbijV (fun _ _ ↦ rfl),
    finsum_mem_coe_finset, Finset.mul_sum]
  have hterm : ∀ C : Finset V,
      (q : ℝ) ^ Nat.card V *
        (((Polynomial.eval (q : ℤ) (G.induce (C : Set V)).chromaticPolynomial : ℤ) : ℝ) *
          p ^ (C : Set V).ncard * (1 - (q : ℝ) * p) ^ (Nat.card V - (C : Set V).ncard)) =
      ∑ X ∈ hEM_fin.toFinset, if (Graph.incidentVertices M X) ⊆ (C : Set V) then
        (-1 : ℝ) ^ X.ncard * (q : ℝ) ^ (M.restrict X).componentCount *
          ((q : ℝ) * p) ^ C.card * (1 - (q : ℝ) * p) ^ (Nat.card V - C.card) else 0 := fun C ↦ by
    have _ : Finite V(M.induce (C : Set V)) := by
      simp only [_root_.Graph.vertexSet_induce, SetLike.coe_sort_coe]; infer_instance
    rw [hind_poly C, _root_.Graph.chromaticPoly_eq_finsum_powerset,
      finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite E(M.induce (C : Set V))).powerset,
      ← Polynomial.coe_evalRingHom, map_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_mul,
      Finset.mul_sum]
    have hsub : (Set.toFinite E(M.induce (C : Set V))).powerset.toFinset =
        hEM_fin.toFinset.filter fun X ↦ (Graph.incidentVertices M X) ⊆ (C : Set V) := by
      ext X; simp only [Set.Finite.mem_toFinset, Finset.mem_filter, mem_powerset_iff]
      exact ⟨fun hXC ↦ ⟨hXC.trans (hind_le C).edgeSet_mono,
          (hE_iff C X (hXC.trans (hind_le C).edgeSet_mono)).mp hXC⟩,
        fun ⟨hX, hVC⟩ ↦ (hE_iff C X hX).mpr hVC⟩
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    split_ifs with hVC
    · have hXC : X ⊆ E(M.induce (C : Set V)) :=
        (hE_iff C X (hEM_fin.mem_toFinset.mp hX)).mpr hVC
      have he := hcomp_eq C X hXC
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_X, Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one, Int.cast_natCast, ncard_coe_finset, mul_pow]
      calc (q : ℝ) ^ Nat.card V * ((-1 : ℝ) ^ X.ncard * (q : ℝ) ^
              ((M.induce (C : Set V)).restrict X).componentCount * p ^ C.card *
              (1 - (q : ℝ) * p) ^ (Nat.card V - C.card))
          = (-1 : ℝ) ^ X.ncard * (q : ℝ) ^ (((M.induce (C : Set V)).restrict X).componentCount +
              Nat.card V) * p ^ C.card * (1 - (q : ℝ) * p) ^ (Nat.card V - C.card) := by
              rw [pow_add]; ring
        _ = (-1 : ℝ) ^ X.ncard * (q : ℝ) ^ ((M.restrict X).componentCount + C.card) * p ^ C.card *
              (1 - (q : ℝ) * p) ^ (Nat.card V - C.card) := by rw [he]
        _ = (-1 : ℝ) ^ X.ncard * (q : ℝ) ^ (M.restrict X).componentCount *
              ((q : ℝ) ^ C.card * p ^ C.card) * (1 - (q : ℝ) * p) ^ (Nat.card V - C.card) := by
              rw [pow_add]; ring
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_comm, SimpleGraph.borzacchiniPulitoPoly, Graph.borzacchiniPulitoPoly_def,
    finsum_mem_eq_finite_toFinset_sum _ hEM_fin, map_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  let S : Finset V := (Set.toFinite (Graph.incidentVertices M X)).toFinset
  have hS : (S : Set V) = Graph.incidentVertices M X := Set.Finite.coe_toFinset _
  have hScard : S.card = Graph.nu M X := by rw [Graph.nu_def, ← hS, ncard_coe_finset]
  have hsum : (∑ C : Finset V, if (Graph.incidentVertices M X) ⊆ (C : Set V) then
      (-1 : ℝ) ^ X.ncard * (q : ℝ) ^ (M.restrict X).componentCount *
        ((q : ℝ) * p) ^ C.card * (1 - (q : ℝ) * p) ^ (Nat.card V - C.card) else 0) =
      (-1 : ℝ) ^ X.ncard * (q : ℝ) ^ (M.restrict X).componentCount * ((q : ℝ) * p) ^ S.card *
        ∑ D ∈ Sᶜ.powerset, ((q : ℝ) * p) ^ D.card * (1 - (q : ℝ) * p) ^ (Sᶜ.card - D.card) := by
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun C _ ↦ C \ S)
      (fun C _ ↦ Finset.mem_powerset.mpr fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2)
      (fun C₁ h₁ C₂ h₂ h ↦ by
        have hS₁ : S ⊆ C₁ := Finset.coe_subset.mp (hS.symm ▸ (Finset.mem_filter.mp h₁).2)
        have hS₂ : S ⊆ C₂ := Finset.coe_subset.mp (hS.symm ▸ (Finset.mem_filter.mp h₂).2)
        rw [← Finset.sdiff_union_of_subset hS₁, ← Finset.sdiff_union_of_subset hS₂, h])
      (fun D hD ↦ ⟨D ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hS]; exact Finset.coe_subset.mpr Finset.subset_union_right⟩,
        Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun x hxD hxS ↦
          Finset.mem_compl.mp (Finset.mem_powerset.mp hD hxD) hxS)⟩)
      (fun C hC ↦ ?_)
    have hSC : S ⊆ C := Finset.coe_subset.mp (hS.symm ▸ (Finset.mem_filter.mp hC).2)
    have hc1 : C.card = S.card + (C \ S).card := by
      rw [Finset.card_sdiff_of_subset hSC, Nat.add_sub_of_le (Finset.card_le_card hSC)]
    have hc2 : Nat.card V - C.card = Sᶜ.card - (C \ S).card := by
      rw [Finset.card_compl, Nat.card_eq_fintype_card, hc1, Nat.sub_sub]
    rw [hc2, hc1, pow_add]; ring
  have hbinom : (∑ D ∈ Sᶜ.powerset,
      ((q : ℝ) * p) ^ D.card * (1 - (q : ℝ) * p) ^ (Sᶜ.card - D.card)) = 1 := by
    have h := (Finset.prod_add (fun _ : V ↦ (q : ℝ) * p) (fun _ : V ↦ 1 - (q : ℝ) * p) Sᶜ).symm
    simp only [add_sub_cancel, Finset.prod_const_one, Finset.prod_const] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hD)]
  rw [hsum, hbinom, mul_one, hScard]; simp [M]

end PolynomialBridges

/-! ### 3. Forced 3-Colouring Polynomial (`FC_3`) Evaluations and Multiplicativity -/

section ForcedThreeColoring

variable {V : Type u} {W : Type v}

/-- Disjoint-triple expansion of $\mathrm{FC}_3(G; p)$ (Section 3.5, line 1152). -/
theorem forcedColoringFun_three_eq_sum_disjointTuple (G : _root_.SimpleGraph V) [Finite V]
    (p : ℝ) :
    forcedColoringFun G p 3 =
      ∑ᶠ C : {C : Fin 3 → Set V // Pairwise (Disjoint on C)},
        {C | ForcesColoring G ((PartialAssignment.equivDisjointTuple V (Fin 3)).symm C)}.indicator
          (fun C ↦ p ^ (∑ i : Fin 3, (C.1 i).ncard) *
            (1 - 3 * p) ^ (Nat.card V - ∑ i : Fin 3, (C.1 i).ncard)) C := by
  classical
  let e := PartialAssignment.equivDisjointTuple V (Fin 3)
  cases nonempty_fintype V; cases nonempty_fintype (PartialColorAssignment V 3)
  have _ : Fintype {C : Fin 3 → Set V // Pairwise (Disjoint on C)} := Fintype.ofEquiv _ e
  rw [forcedColoringFun, weightedSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have hnc : (e.symm C).dom.ncard = ∑ i : Fin 3, (C.1 i).ncard := by
    rw [PartialAssignment.dom_equivDisjointTuple_symm]
    have h01 : Disjoint (C.1 0) (C.1 1) := C.2 (by decide)
    have h012 : Disjoint (C.1 0 ∪ C.1 1) (C.1 2) :=
      Disjoint.union_left (C.2 (by decide)) (C.2 (by decide))
    have hun : (⋃ i : Fin 3, C.1 i) = (C.1 0 ∪ C.1 1) ∪ C.1 2 := by
      ext v; simp only [mem_iUnion, mem_union]
      refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all, fun h ↦ ?_⟩
      rcases h with (h | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    rw [hun, ncard_union_eq h012 ((Set.toFinite _).union (Set.toFinite _)) (Set.toFinite _),
      ncard_union_eq h01 (Set.toFinite _) (Set.toFinite _), Fin.sum_univ_three]
  by_cases h : ForcesColoring G ((PartialAssignment.equivDisjointTuple V (Fin 3)).symm C)
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, assignWeight]
    change p ^ (e.symm C).dom.ncard * (1 - ((3 : ℕ) : ℝ) * p) ^
        (Nat.card V - (e.symm C).dom.ncard) = _
    rw [hnc, Nat.cast_ofNat]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]

/-- $\mathrm{FC}_3(\overline{K_n}; p) = (3 p)^n$ (Section 3.5, line 1113). -/
theorem forcedColoringFun_bot_fin_three (n : ℕ) (p : ℝ) :
    forcedColoringFun (⊥ : _root_.SimpleGraph (Fin n)) p 3 = (3 * p) ^ n := by
  simpa using forcedColoringFun_bot_fin_of_two_le n p (q := 3) (by decide)

private lemma forcedColoringFun_three_eq_range_sum [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) :
    forcedColoringFun G p 3 =
      ∑ k ∈ Finset.range (Fintype.card V + 1),
        ((Finset.univ.filter fun φ : V → Option (Fin 3) ↦
            IsProperTotalOpt G (forceClose G φ) ∧
              (Finset.univ.filter fun v : V ↦ (φ v).isSome).card = k).card : ℝ) *
          p ^ k * (1 - 3 * p) ^ (Fintype.card V - k) := by
  classical
  cases nonempty_fintype (PartialColorAssignment V 3)
  let sz (φ : V → Option (Fin 3)) : ℕ := (Finset.univ.filter fun v : V ↦ (φ v).isSome).card
  have hsz : ∀ φ,
      ((PartialAssignment.toOptionEquiv V (Fin 3)).symm φ).dom.ncard = sz φ := fun φ ↦ by
    have : ((PartialAssignment.toOptionEquiv V (Fin 3)).symm φ).dom =
        ((Finset.univ.filter fun v : V ↦ (φ v).isSome) : Set V) := by ext v; simp
    rw [this, ncard_coe_finset]
  rw [forcedColoringFun, weightedSum, finsum_eq_sum_of_fintype,
    ← Equiv.sum_comp (PartialAssignment.toOptionEquiv V (Fin 3)).symm,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (Fintype.card V + 1)) (g := sz)
      (fun φ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : ∀ φ ∈ Finset.univ.filter (fun φ : V → Option (Fin 3) ↦ sz φ = k),
      {f | ForcesColoring G f}.indicator (assignWeight (Nat.card V) p 3)
        ((PartialAssignment.toOptionEquiv V (Fin 3)).symm φ) =
      if IsProperTotalOpt G (forceClose G φ) then
        p ^ k * (1 - 3 * p) ^ (Fintype.card V - k) else 0 := fun φ hφ ↦ by
    have hk : sz φ = k := (Finset.mem_filter.mp hφ).2
    have hiff := forcesColoring_iff_isProperTotalOpt_forceClose G φ
    by_cases h : IsProperTotalOpt G (forceClose G φ)
    · rw [Set.indicator_of_mem (hiff.mpr h), ite_eq_left_iff.mpr fun hn ↦ (hn h).elim,
        assignWeight, hsz φ, hk, Nat.card_eq_fintype_card, Nat.cast_ofNat]
    · rw [Set.indicator_of_notMem (hiff.not.mpr h), ite_eq_right_iff.mpr fun hh ↦ (h hh).elim]
  rw [Finset.sum_congr rfl hc, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_assoc]
  congr 1; norm_cast; congr 1; ext φ; simp [sz, and_comm]

/-- $\mathrm{FC}_3(K_2; p) = 6 p^2$ (Section 3.5, line 1114). -/
theorem forcedColoringFun_top_fin_two_three (p : ℝ) :
    forcedColoringFun (⊤ : _root_.SimpleGraph (Fin 2)) p 3 = 6 * p ^ 2 := by
  let G : _root_.SimpleGraph (Fin 2) := ⊤
  rw [forcedColoringFun_three_eq_range_sum G p]
  simp only [Fintype.card_fin, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have h0 : (Finset.univ.filter fun φ : Fin 2 → Option (Fin 3) ↦
      IsProperTotalOpt G (forceClose G φ) ∧
        (Finset.univ.filter fun v : Fin 2 ↦ (φ v).isSome).card = 0).card = 0 := by decide
  have h1 : (Finset.univ.filter fun φ : Fin 2 → Option (Fin 3) ↦
      IsProperTotalOpt G (forceClose G φ) ∧
        (Finset.univ.filter fun v : Fin 2 ↦ (φ v).isSome).card = 1).card = 0 := by decide
  have h2 : (Finset.univ.filter fun φ : Fin 2 → Option (Fin 3) ↦
      IsProperTotalOpt G (forceClose G φ) ∧
        (Finset.univ.filter fun v : Fin 2 ↦ (φ v).isSome).card = 2).card = 6 := by decide
  rw [h0, h1, h2]; norm_num

/-- $\mathrm{FC}_3(K_3; p) = 6 p^2 (3 - 8 p)$ (Section 3.5, line 1115). -/
theorem forcedColoringFun_top_fin_three_three (p : ℝ) :
    forcedColoringFun (⊤ : _root_.SimpleGraph (Fin 3)) p 3 = 6 * p ^ 2 * (3 - 8 * p) := by
  let G : _root_.SimpleGraph (Fin 3) := ⊤
  rw [forcedColoringFun_three_eq_range_sum G p]
  simp only [Fintype.card_fin, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have h0 : (Finset.univ.filter fun φ : Fin 3 → Option (Fin 3) ↦
      IsProperTotalOpt G (forceClose G φ) ∧
        (Finset.univ.filter fun v : Fin 3 ↦ (φ v).isSome).card = 0).card = 0 := by decide
  have h1 : (Finset.univ.filter fun φ : Fin 3 → Option (Fin 3) ↦
      IsProperTotalOpt G (forceClose G φ) ∧
        (Finset.univ.filter fun v : Fin 3 ↦ (φ v).isSome).card = 1).card = 0 := by decide
  have h2 : (Finset.univ.filter fun φ : Fin 3 → Option (Fin 3) ↦
      IsProperTotalOpt G (forceClose G φ) ∧
        (Finset.univ.filter fun v : Fin 3 ↦ (φ v).isSome).card = 2).card = 18 := by decide
  have h3 : (Finset.univ.filter fun φ : Fin 3 → Option (Fin 3) ↦
      IsProperTotalOpt G (forceClose G φ) ∧
        (Finset.univ.filter fun v : Fin 3 ↦ (φ v).isSome).card = 3).card = 6 := by decide
  rw [h0, h1, h2, h3]; norm_num; ring

private local instance instDecidableRelCompleteBipartiteFin12 :
    DecidableRel (completeBipartiteGraph (Fin 1) (Fin 2)).Adj :=
  fun u v ↦ by dsimp [completeBipartiteGraph]; infer_instance

/-- $\mathrm{FC}_3(K_{1, 2}; p) = 6 p^2 (1 - p)$ (Section 3.5, line 1116). -/
theorem forcedColoringFun_star_fin_two_three (p : ℝ) :
    forcedColoringFun (completeBipartiteGraph (Fin 1) (Fin 2)) p 3 = 6 * p ^ 2 * (1 - p) := by
  let G := completeBipartiteGraph (Fin 1) (Fin 2)
  rw [forcedColoringFun_three_eq_range_sum G p]
  have hcard : Fintype.card (Fin 1 ⊕ Fin 2) = 3 := by decide
  rw [hcard]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have h0 : (Finset.univ.filter fun φ : Fin 1 ⊕ Fin 2 → Option (Fin 3) ↦
      IsProperTotalOpt G (forceClose G φ) ∧
        (Finset.univ.filter fun v : Fin 1 ⊕ Fin 2 ↦ (φ v).isSome).card = 0).card = 0 := by decide
  have h1 : (Finset.univ.filter fun φ : Fin 1 ⊕ Fin 2 → Option (Fin 3) ↦
      IsProperTotalOpt G (forceClose G φ) ∧
        (Finset.univ.filter fun v : Fin 1 ⊕ Fin 2 ↦ (φ v).isSome).card = 1).card = 0 := by decide
  have h2 : (Finset.univ.filter fun φ : Fin 1 ⊕ Fin 2 → Option (Fin 3) ↦
      IsProperTotalOpt G (forceClose G φ) ∧
        (Finset.univ.filter fun v : Fin 1 ⊕ Fin 2 ↦ (φ v).isSome).card = 2).card = 6 := by decide
  have h3 : (Finset.univ.filter fun φ : Fin 1 ⊕ Fin 2 → Option (Fin 3) ↦
      IsProperTotalOpt G (forceClose G φ) ∧
        (Finset.univ.filter fun v : Fin 1 ⊕ Fin 2 ↦ (φ v).isSome).card = 3).card = 12 := by decide
  rw [h0, h1, h2, h3]; norm_num; ring

/-- $\mathrm{FC}_3(G; 1/3) = 3^{-n} P(G; 3)$ (Section 3.5, line 1117). -/
theorem forcedColoringFun_three_eval_one_third (G : _root_.SimpleGraph V) [Finite V] :
    forcedColoringFun G (1 / 3 : ℝ) 3 =
      ((3 : ℝ) ^ Nat.card V)⁻¹ *
        ((Polynomial.eval (3 : ℤ) G.chromaticPolynomial : ℤ) : ℝ) := by
  simpa [one_div] using forcedColoringFun_eval_inv G (q := 3) (by decide)

/-- $4^n \mathrm{FC}_3(G; 1/4) = |\{f : \mathrm{ForcesColoring}\,G\,f\}|$ (line 1118). -/
theorem four_pow_mul_forcedColoringFun_three_eval_one_fourth (G : _root_.SimpleGraph V) [Finite V] :
    (4 : ℝ) ^ Nat.card V * forcedColoringFun G (1 / 4 : ℝ) 3 =
      (Nat.card {f : PartialColorAssignment V 3 // ForcesColoring G f} : ℝ) := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype (PartialColorAssignment V 3)
  rw [forcedColoringFun, weightedSum, finsum_eq_sum_of_fintype, Finset.mul_sum]
  have ht : ∀ f : PartialColorAssignment V 3,
      (4 : ℝ) ^ Nat.card V *
        {f | ForcesColoring G f}.indicator (assignWeight (Nat.card V) (1 / 4 : ℝ) 3) f =
      if ForcesColoring G f then 1 else 0 := fun f ↦ by
    have hle : f.dom.ncard ≤ Nat.card V := by
      rw [← ncard_univ (α := V)]; exact ncard_le_ncard (subset_univ _) (Set.toFinite _)
    have hw : (4 : ℝ) ^ Nat.card V * assignWeight (Nat.card V) (1 / 4 : ℝ) 3 f = 1 := by
      rw [assignWeight, show (1 - ((3 : ℕ) : ℝ) * (1 / 4 : ℝ)) = 1 / 4 by norm_num, ← pow_add,
        Nat.add_sub_of_le hle, ← mul_pow]; norm_num
    by_cases h : ForcesColoring G f
    · rw [Set.indicator_of_mem h, hw, ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
    · rw [Set.indicator_of_notMem h, mul_zero, ite_eq_right_iff.mpr fun hh ↦ (h hh).elim]
  simp_rw [ht, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  norm_cast
  rw [← Fintype.card_coe, Fintype.card_congr (Equiv.subtypeEquivRight fun f ↦
    Finset.mem_filter_univ f), Nat.card_eq_fintype_card]

/-- Multiplicativity of `forcedColoringFun` over disjoint unions `G ⊕g H` for all `q`. -/
theorem forcedColoringFun_sum (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W)
    [Finite V] [Finite W] (p : ℝ) (q : ℕ) :
    forcedColoringFun (G ⊕g H) p q = forcedColoringFun G p q * forcedColoringFun H p q := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype W
  cases nonempty_fintype (PartialColorAssignment V q)
  cases nonempty_fintype (PartialColorAssignment W q)
  cases nonempty_fintype (PartialColorAssignment (V ⊕ W) q)
  have hstep : ∀ (φ₁ : V → Option (Fin q)) (φ₂ : W → Option (Fin q)),
      stepOpt (G ⊕g H) (Sum.elim φ₁ φ₂) = Sum.elim (stepOpt G φ₁) (stepOpt H φ₂) := fun φ₁ φ₂ ↦ by
    funext x; rcases x with v | w
    · have hnb : nbColorsOpt (G ⊕g H) (Sum.elim φ₁ φ₂) (Sum.inl v) = nbColorsOpt G φ₁ v := by
        ext c; simp only [nbColorsOpt_def, Finset.mem_biUnion, Finset.mem_univ, true_and]
        refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ⟨Sum.inl u, by simpa using hu⟩⟩
        rcases y with u | u
        · exact ⟨u, by simpa using hy⟩
        · simp at hy
      simp [stepOpt_def, hnb]
    · have hnb : nbColorsOpt (G ⊕g H) (Sum.elim φ₁ φ₂) (Sum.inr w) = nbColorsOpt H φ₂ w := by
        ext c; simp only [nbColorsOpt_def, Finset.mem_biUnion, Finset.mem_univ, true_and]
        refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ⟨Sum.inr u, by simpa using hu⟩⟩
        rcases y with u | u
        · simp at hy
        · exact ⟨u, by simpa using hy⟩
      simp [stepOpt_def, hnb]
  have hiter : ∀ k (φ₁ : V → Option (Fin q)) (φ₂ : W → Option (Fin q)),
      (stepOpt (G ⊕g H))^[k] (Sum.elim φ₁ φ₂) =
        Sum.elim ((stepOpt G)^[k] φ₁) ((stepOpt H)^[k] φ₂) := fun k ↦ by
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro φ₁ φ₂
      rw [Function.iterate_succ_apply', ih, hstep, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
  have hclose : ∀ (φ₁ : V → Option (Fin q)) (φ₂ : W → Option (Fin q)),
      forceClose (G ⊕g H) (Sum.elim φ₁ φ₂) = Sum.elim (forceClose G φ₁) (forceClose H φ₂) :=
    fun φ₁ φ₂ ↦ by
      rw [forceClose_def (G ⊕g H) (Sum.elim φ₁ φ₂), hiter, Fintype.card_sum,
        stepOpt_iterate_stationary G φ₁ _ (Nat.le_add_right _ _),
        stepOpt_iterate_stationary H φ₂ _ (Nat.le_add_left _ _)]
  have hfc : ∀ (φ₁ : V → Option (Fin q)) (φ₂ : W → Option (Fin q)),
      ForcesColoring (G ⊕g H) ((PartialAssignment.toOptionEquiv (V ⊕ W) (Fin q)).symm
          (Sum.elim φ₁ φ₂)) ↔
        ForcesColoring G ((PartialAssignment.toOptionEquiv V (Fin q)).symm φ₁) ∧
        ForcesColoring H ((PartialAssignment.toOptionEquiv W (Fin q)).symm φ₂) := fun φ₁ φ₂ ↦ by
    rw [forcesColoring_iff_isProperTotalOpt_forceClose,
      forcesColoring_iff_isProperTotalOpt_forceClose,
      forcesColoring_iff_isProperTotalOpt_forceClose, hclose, isProperTotalOpt_def,
      isProperTotalOpt_def, isProperTotalOpt_def]
    refine ⟨fun ⟨ht, hp⟩ ↦ ⟨⟨fun v ↦ ht (Sum.inl v),
          fun u v ha ↦ hp (Sum.inl u) (Sum.inl v) (by simpa using ha)⟩,
        ⟨fun w ↦ ht (Sum.inr w),
          fun u v ha ↦ hp (Sum.inr u) (Sum.inr v) (by simpa using ha)⟩⟩,
      fun ⟨⟨ht1, hp1⟩, ⟨ht2, hp2⟩⟩ ↦ ⟨fun x ↦ Sum.casesOn x ht1 ht2, fun x y ha ↦ by
        rcases x with u | u <;> rcases y with v | v
        · exact hp1 u v (by simpa using ha)
        · simp at ha
        · simp at ha
        · exact hp2 u v (by simpa using ha)⟩⟩
  rw [forcedColoringFun, forcedColoringFun, forcedColoringFun, weightedSum, weightedSum,
    weightedSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Equiv.sum_comp (PartialAssignment.toOptionEquiv (V ⊕ W) (Fin q)).symm,
    ← Equiv.sum_comp (PartialAssignment.toOptionEquiv V (Fin q)).symm,
    ← Equiv.sum_comp (PartialAssignment.toOptionEquiv W (Fin q)).symm,
    ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow V W (Option (Fin q))).symm,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun φ₁ _ ↦ Finset.sum_congr rfl fun φ₂ _ ↦ ?_
  have hw : assignWeight (Nat.card (V ⊕ W)) p q
        ((PartialAssignment.toOptionEquiv (V ⊕ W) (Fin q)).symm (Sum.elim φ₁ φ₂)) =
      assignWeight (Nat.card V) p q ((PartialAssignment.toOptionEquiv V (Fin q)).symm φ₁) *
      assignWeight (Nat.card W) p q ((PartialAssignment.toOptionEquiv W (Fin q)).symm φ₂) := by
    simp only [assignWeight_toOptionEquiv_symm, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  have helim : (Equiv.sumArrowEquivProdArrow V W (Option (Fin q))).symm (φ₁, φ₂) =
      Sum.elim φ₁ φ₂ := rfl
  rw [helim]
  by_cases h1 : ForcesColoring G ((PartialAssignment.toOptionEquiv V (Fin q)).symm φ₁) <;>
  by_cases h2 : ForcesColoring H ((PartialAssignment.toOptionEquiv W (Fin q)).symm φ₂)
  · rw [Set.indicator_of_mem ((hfc φ₁ φ₂).mpr ⟨h1, h2⟩), Set.indicator_of_mem h1,
      Set.indicator_of_mem h2, hw]
  · rw [Set.indicator_of_notMem (fun h ↦ h2 ((hfc φ₁ φ₂).mp h).2), Set.indicator_of_mem h1,
      Set.indicator_of_notMem h2, mul_zero]
  · rw [Set.indicator_of_notMem (fun h ↦ h1 ((hfc φ₁ φ₂).mp h).1), Set.indicator_of_notMem h1,
      zero_mul]
  · rw [Set.indicator_of_notMem (fun h ↦ h1 ((hfc φ₁ φ₂).mp h).1), Set.indicator_of_notMem h1,
      zero_mul]

/-- $\mathrm{FC}_3(G \sqcup H; p) = \mathrm{FC}_3(G; p)\,\mathrm{FC}_3(H; p)$ (line 1119). -/
theorem forcedColoringFun_sum_three (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W)
    [Finite V] [Finite W] (p : ℝ) :
    forcedColoringFun (G ⊕g H) p 3 = forcedColoringFun G p 3 * forcedColoringFun H p 3 :=
  forcedColoringFun_sum G H p 3

end ForcedThreeColoring

end Papers.arxiv_2406_15746
