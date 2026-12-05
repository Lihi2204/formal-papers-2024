module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarel Cohen, Lior Kamma, Aikaterini
   Niklanovits, "A New Approach for Approximating Directed Rooted Networks", arXiv:2407.07543,
   https://arxiv.org/abs/2407.07543. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Ellipsoid.Basic
public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import CslibFrontier.Foundations.Combinatorics.WeightedCut.RealCut
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2407_07543.AuxGraph
public import Papers.arxiv_2407_07543.Defs
public import Papers.arxiv_2407_07543.EllipsoidLP
public import Papers.arxiv_2407_07543.HittingSetRounding
public import Papers.arxiv_2407_07543.TIntersecting

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation Oracle for Strict-Core LP \eqref{eq:LPCores} and Lemma `l:strictAlgorithm`

This module formalizes Appendix C.3 (`main.tex:747-852`: LP \eqref{eq:LPCores}, Algorithm
`alg:LPSep`, Claims `main.tex:822, 833`, Corollary `cor:seperation`) and Lemma `l:strictAlgorithm`
(`main.tex:543-545`) of Cohen, Kamma, and Niklanovits, *"A New Approach for Approximating Directed
Rooted Networks"* (`arXiv:2407.07543`).

## Main definitions

* `Papers.arxiv_2407_07543.strictCoreHSInstance`: the strict-core hitting-set instance
  $(A_{\mathrm{avail}}, w, \mathcal{S}^F)$ defining LP \eqref{eq:LPCores}.
* `Papers.arxiv_2407_07543.sepAuxCap`, `lpSepOracle`: auxiliary real-capacitated network $H_t$
  and Algorithm `alg:LPSep` (`main.tex:792-816`) via `Cslib.WeightedCut.minRealCutBetween`.
* `Papers.arxiv_2407_07543.lpSepRatNetwork`, `lpSepOracleRat`: computable rational-input
  Edmonds–Karp separation oracle on `Fin n` using `edmondsKarpDense`.
* `Papers.arxiv_2407_07543.strictCoreHSRRPMF`: generic Algorithm `appAlg:HSRR` instantiation on
  repaired `auxGraphEdges`.
* `Papers.arxiv_2407_07543.strictCoreCoverPMF`: unconditional $O(|S|)$ Las Vegas core-cover
  algorithm via Steiner/terminal split rounding (`splitRoundLasVegasPMF`).

## Main results

* `Papers.arxiv_2407_07543.lpSepOracle_verifies_feasible`,
  `lpSepOracle_finds_violated_strictCore`: Claims `main.tex:822` and `main.tex:833`.
* `Papers.arxiv_2407_07543.lpSepOracle_isCoverSepOracle`,
  `lpSepOracle_isStrongSeparationOracle`: Corollary `cor:seperation` (`main.tex:842`).
* `Papers.arxiv_2407_07543.lpSepOracleRat_spec`: correctness and polynomial Edmonds–Karp
  augmentation bound of the computable rational oracle `lpSepOracleRat`.
* `Papers.arxiv_2407_07543.strictCoreHSRR_support_spec`, `strictCoreHSRR_prob_lt`: generic
  HSRR bound $O(|S| + \log |T|) \cdot \mathrm{opt}_{\mathrm{aug}}$ (`main.tex:849-852`).
* `Papers.arxiv_2407_07543.strictCoreCover_support_spec`, `strictCoreCover_prob_lt`:
  unconditional Lemma `l:strictAlgorithm` (`32 * (|S| + 2) * optAug`) for all $|S|, |T|$.
-/

public section

namespace Papers.arxiv_2407_07543

open Cslib.Algorithms.Ellipsoid
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.WeightedCut

section EdgeSubtypes

variable {V : Type*} [DecidableEq V]

/-- Entering arcs of `X` restricted to the subtype `A_avail` of available edges. -/
def enteringSub (A_avail : Finset (V × V)) (X : Finset V) : Finset A_avail :=
  Finset.univ.filter fun e : A_avail ↦ e.1.1 ∉ X ∧ e.1.2 ∈ X

/-- Membership in `enteringSub A_avail X`. -/
theorem mem_enteringSub {A_avail : Finset (V × V)} {X : Finset V} {e : A_avail} :
    e ∈ enteringSub A_avail X ↔ e.1.1 ∉ X ∧ e.1.2 ∈ X := by
  simp [enteringSub]

/-- Image of a subset `B : Finset A_avail` under `Subtype.val` into `Finset (V × V)`. -/
def liftEdges {A_avail : Finset (V × V)} (B : Finset A_avail) : Finset (V × V) :=
  B.image Subtype.val

/-- `liftEdges B` is always a subset of `A_avail`. -/
theorem liftEdges_subset {A_avail : Finset (V × V)} (B : Finset A_avail) :
    liftEdges B ⊆ A_avail := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩
  exact a.2

/-- Weight equality between `B : Finset A_avail` and `liftEdges B`. -/
theorem edgeWeight_liftEdges {A_avail : Finset (V × V)} (w : V × V → ℝ) (B : Finset A_avail) :
    edgeWeight w (liftEdges B) = ∑ e ∈ B, w e.1 := by
  rw [edgeWeight_eq_sum, liftEdges, Finset.sum_image]
  intro a _ b _ h
  exact Subtype.ext h

/-- Pulling back any subset `A ⊆ A_avail` to `Finset A_avail`. -/
def restrictEdges (A_avail : Finset (V × V)) (A : Finset (V × V)) : Finset A_avail :=
  Finset.univ.filter fun e : A_avail ↦ e.1 ∈ A

/-- `liftEdges (restrictEdges A_avail A) = A` whenever `A ⊆ A_avail`. -/
theorem liftEdges_restrictEdges {A_avail A : Finset (V × V)} (hA : A ⊆ A_avail) :
    liftEdges (restrictEdges A_avail A) = A := by
  ext e
  simp only [liftEdges, restrictEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro he
    exact ⟨⟨e, hA he⟩, he, rfl⟩

/-- `B : Finset A_avail` hits `enteringSub A_avail X` iff `liftEdges B` covers `X`. -/
theorem nonempty_inter_enteringSub_iff {A_avail : Finset (V × V)} (B : Finset A_avail)
    (X : Finset V) :
    (B ∩ enteringSub A_avail X).Nonempty ↔ Covers (liftEdges B) X := by
  rw [covers_iff_exists]
  constructor
  · rintro ⟨e, he⟩
    rw [Finset.mem_inter, mem_enteringSub] at he
    exact ⟨e.1, Finset.mem_image.mpr ⟨e, he.1, rfl⟩, he.2.1, he.2.2⟩
  · rintro ⟨e, he, h1, h2⟩
    rcases Finset.mem_image.mp he with ⟨a, haB, rfl⟩
    exact ⟨a, Finset.mem_inter.mpr ⟨haB, mem_enteringSub.mpr ⟨h1, h2⟩⟩⟩

end EdgeSubtypes

section StrictCoreLP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Strict-core hitting set instance \eqref{eq:LPCores} (`main.tex:747-757`)** on any available
edge set `A_avail ⊇ G.edges \ E_l` with non-negative edge weights `w`. -/
def strictCoreHSInstance (G : KDSTInstance V) (F : Finset (V × V)) {E_l A_avail : Finset (V × V)}
    {l : ℕ} (hEl : G.IsOutconnected l E_l) (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star)
    (hsub : G.edges \ E_l ⊆ A_avail) (w : V × V → ℝ) (hw : ∀ e ∈ A_avail, 0 ≤ w e) :
    HittingSetInstance A_avail where
  sets := (strictCoreFamily G.terminals (residualTightFamily G E_l l F)).image (enteringSub A_avail)
  weight e := w e.1
  weight_nonneg e := hw e.1 e.2
  sets_nonempty U hU := by
    rcases Finset.mem_image.mp hU with ⟨X, hX, rfl⟩
    obtain ⟨F_star, hFstar⟩ := hfeas
    have hFaug := (isFeasibleAug_iff_forall_tightCut G hEl F_star).mp hFstar
    have hXres : X ∈ residualTightFamily G E_l l F := (mem_strictCoreFamily_iff.mp hX).mem
    have hXtight := residualTightFamily_subset_tightFamily G E_l l F hXres
    obtain ⟨e, heF, h1, h2⟩ := covers_iff_exists.mp (hFaug.2.covers hXtight)
    exact ⟨⟨e, hsub (hFaug.1 heF)⟩, mem_enteringSub.mpr ⟨h1, h2⟩⟩

/-- A subset `B : Finset A_avail` is feasible for `strictCoreHSInstance` iff `liftEdges B` covers
all strict $\mathcal{F}^F$-cores. -/
theorem strictCoreHSInstance_isFeasible_iff (G : KDSTInstance V) (F : Finset (V × V))
    {E_l A_avail : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star) (hsub : G.edges \ E_l ⊆ A_avail)
    (w : V × V → ℝ) (hw : ∀ e ∈ A_avail, 0 ≤ w e) (B : Finset A_avail) :
    (strictCoreHSInstance G F hEl hfeas hsub w hw).IsFeasible B ↔
      CoversFamily (liftEdges B)
        (strictCoreFamily G.terminals (residualTightFamily G E_l l F)) := by
  rw [HittingSetInstance.isFeasible_iff, coversFamily_iff]
  constructor
  · intro h X hX
    have hU : enteringSub A_avail X ∈ (strictCoreHSInstance G F hEl hfeas hsub w hw).sets :=
      Finset.mem_image.mpr ⟨X, hX, rfl⟩
    exact (nonempty_inter_enteringSub_iff B X).mp (h _ hU)
  · intro h U hU
    rcases Finset.mem_image.mp hU with ⟨X, hX, rfl⟩
    exact (nonempty_inter_enteringSub_iff B X).mpr (h X hX)

/-- `setWeight` in `strictCoreHSInstance` equals `edgeWeight w (liftEdges B)`. -/
theorem strictCoreHSInstance_setWeight (G : KDSTInstance V) (F : Finset (V × V))
    {E_l A_avail : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star) (hsub : G.edges \ E_l ⊆ A_avail)
    (w : V × V → ℝ) (hw : ∀ e ∈ A_avail, 0 ≤ w e) (B : Finset A_avail) :
    (strictCoreHSInstance G F hEl hfeas hsub w hw).setWeight B = edgeWeight w (liftEdges B) := by
  rw [HittingSetInstance.setWeight_eq_sum, edgeWeight_liftEdges]
  rfl

/-- Auxiliary edge capacity function $x^t$ of $H_t$ (`main.tex:765, 796-805`): parallel sum of
unit capacities on $E_\ell$, $F$, and $\{(r, s) : s \in T \setminus C_t\}$ plus fractional
capacities $x_e$ on $A_{\mathrm{avail}}$. -/
def sepAuxCap (G : KDSTInstance V) (E_l F A_avail : Finset (V × V)) (x : A_avail → ℝ)
    (C_t : Finset V) (u v : V) : ℝ :=
  (if (u, v) ∈ E_l then (1 : ℝ) else 0) +
  (if (u, v) ∈ F then (1 : ℝ) else 0) +
  (if u = G.root ∧ v ∈ G.terminals \ C_t then (1 : ℝ) else 0) +
  (if h : (u, v) ∈ A_avail then x ⟨(u, v), h⟩ else 0)

/-- Exact 4-term decomposition of `Cslib.WeightedCut.cutWeight (sepAuxCap ...) U` for any cut `U`
containing `G.root`, expressed in terms of `Finset.univ \ U`. -/
theorem cutWeight_sepAuxCap (G : KDSTInstance V) (E_l F A_avail : Finset (V × V))
    (x : A_avail → ℝ) (C_t U : Finset V) (hrU : G.root ∈ U) :
    cutWeight (sepAuxCap G E_l F A_avail x C_t) U =
      ((enteringEdges E_l (Finset.univ \ U)).card : ℝ) +
      ((enteringEdges F (Finset.univ \ U)).card : ℝ) +
      (((Finset.univ \ U) ∩ (G.terminals \ C_t)).card : ℝ) +
      ∑ e ∈ enteringSub A_avail (Finset.univ \ U), x e := by
  set X := Finset.univ \ U
  have hprod : ∀ f : V → V → ℝ,
      (∑ u ∈ U, ∑ v ∈ X, f u v) = ∑ p ∈ U ×ˢ X, f p.1 p.2 := fun f ↦
    (Finset.sum_product' U X f).symm
  have hcard_ent : ∀ H : Finset (V × V),
      (∑ p ∈ U ×ˢ X, if p ∈ H then (1 : ℝ) else 0) = ((enteringEdges H X).card : ℝ) := by
    intro H
    rw [← Finset.sum_filter]
    have hfilt : (U ×ˢ X).filter (fun p ↦ p ∈ H) = enteringEdges H X := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, mem_enteringEdges, X, Finset.mem_sdiff,
        Finset.mem_univ, true_and, not_not]
      tauto
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hterm3 :
      (∑ u ∈ U, ∑ v ∈ X, if u = G.root ∧ v ∈ G.terminals \ C_t then (1 : ℝ) else 0) =
        ((X ∩ (G.terminals \ C_t)).card : ℝ) := by
    rw [Finset.sum_eq_single G.root]
    · simp only [true_and, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    · intro u _ hur
      refine Finset.sum_eq_zero fun v _ ↦ by simp [hur]
    · intro hnot
      exact absurd hrU hnot
  have hterm4 :
      (∑ p ∈ U ×ˢ X, if h : p ∈ A_avail then x ⟨p, h⟩ else 0) =
        ∑ e ∈ enteringSub A_avail X, x e := by
    have hfilt_eq :
        (∑ p ∈ U ×ˢ X, if h : p ∈ A_avail then x ⟨p, h⟩ else 0) =
          ∑ p ∈ (U ×ˢ X).filter (· ∈ A_avail), if h : p ∈ A_avail then x ⟨p, h⟩ else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h : p ∈ A_avail <;> simp [h]
    rw [hfilt_eq]
    symm
    refine Finset.sum_bij (fun e _ ↦ e.1) ?_ ?_ ?_ ?_
    · intro e he
      rw [mem_enteringSub] at he
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, he.2⟩, e.2⟩
      have := he.1
      simp only [X, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at this
      exact this
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨⟨p, hp.2⟩, mem_enteringSub.mpr ⟨?_, hp.1.2⟩, rfl⟩
      simp [X, hp.1.1]
    · intro e _
      simp [e.2]
  unfold cutWeight sepAuxCap
  change ∑ u ∈ U, ∑ v ∈ X,
    (((if (u, v) ∈ E_l then (1 : ℝ) else 0) + (if (u, v) ∈ F then (1 : ℝ) else 0)) +
      (if u = G.root ∧ v ∈ G.terminals \ C_t then (1 : ℝ) else 0) +
      (if h : (u, v) ∈ A_avail then x ⟨(u, v), h⟩ else 0)) = _
  simp_rw [Finset.sum_add_distrib]
  rw [hprod (fun u v ↦ if (u, v) ∈ E_l then (1 : ℝ) else 0),
    hprod (fun u v ↦ if (u, v) ∈ F then (1 : ℝ) else 0),
    hprod (fun u v ↦ if h : (u, v) ∈ A_avail then x ⟨(u, v), h⟩ else 0),
    hcard_ent E_l, hcard_ent F, hterm3, hterm4]

/-- **Algorithm `alg:LPSep` (`main.tex:792-816`)**: separation oracle for LP \eqref{eq:LPCores}.
Checks every $t \in T$ with $C_t \in \mathcal{M}(\mathcal{F}^F)$ for a minimum $r$–$t$ cut $U$ in
$H_t$ of capacity strictly less than $\ell + 1$; if one exists, returns the violated constraint
$\varrho_{A_{\mathrm{avail}}}(V \setminus U)$, and otherwise certifies LP feasibility (`none`). -/
noncomputable def lpSepOracle (G : KDSTInstance V) (E_l F A_avail : Finset (V × V)) (l : ℕ)
    (x : A_avail → ℝ) : Option (Finset A_avail) := by
  classical
  exact if h : ∃ t ∈ G.terminals,
      minSetContaining (residualTightFamily G E_l l F) t ∈
        minimalElements (residualTightFamily G E_l l F) ∧
      minRealCutBetween
        (sepAuxCap G E_l F A_avail x (minSetContaining (residualTightFamily G E_l l F) t))
        G.root t < (l : ℝ) + 1 then
    let t := h.choose
    let C_t := minSetContaining (residualTightFamily G E_l l F) t
    let hrt : G.root ≠ t := fun heq ↦ G.root_not_mem_terminals (heq ▸ h.choose_spec.1)
    let U := (exists_cutWeight_eq_minRealCutBetween
      (sepAuxCap G E_l F A_avail x C_t) hrt).choose
    some (enteringSub A_avail (Finset.univ \ U))
  else
    none

/-- **Shared cut-analysis helper**: any $r$–$t$ cut $U$ in $H_t$ (where $t \in T$ and
$C_t \in \mathcal{M}(\mathcal{F}^F)$) with capacity strictly less than $\ell + 1$ for `x ≥ 0`
yields a strict $\mathcal{F}^F$-core `X = Finset.univ \ U` with `∑ e ∈ enteringSub A_avail X, x e
< 1`. -/
private theorem violated_strictCore_of_cutWeight_lt (G : KDSTInstance V)
    {E_l F A_avail : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    {x : A_avail → ℝ} (hxnn : ∀ e, 0 ≤ x e) {t : V} (htT : t ∈ G.terminals)
    (hCt_min : minSetContaining (residualTightFamily G E_l l F) t ∈
      minimalElements (residualTightFamily G E_l l F))
    {U : Finset V} (hrU : G.root ∈ U) (htU : t ∉ U)
    (hU_lt : cutWeight (sepAuxCap G E_l F A_avail x
      (minSetContaining (residualTightFamily G E_l l F) t)) U < (l : ℝ) + 1) :
    let X := Finset.univ \ U
    X ∈ strictCoreFamily G.terminals (residualTightFamily G E_l l F) ∧
      ∑ e ∈ enteringSub A_avail X, x e < 1 := by
  set ℱ := residualTightFamily G E_l l F
  have h𝒢 := residualTightFamily_isTIntersecting G hEl F
  have hEl_cuts := ((isFeasibleKDST_iff_forall_cut G l E_l).mp
    (KDSTInstance.isOutconnected_iff.mp hEl)).2
  set X := Finset.univ \ U
  have hcut := cutWeight_sepAuxCap G E_l F A_avail x (minSetContaining ℱ t) U hrU
  have hrX : G.root ∉ X := by simp [X, hrU]
  have htX : t ∈ X := by simp [X, htU]
  have hXU : X ∈ targetFamily G :=
    mem_targetFamily.mpr ⟨hrX, ⟨t, Finset.mem_inter.mpr ⟨htX, htT⟩⟩⟩
  have hEl_ge : l ≤ (enteringEdges E_l X).card := hEl_cuts X hXU
  have hx_sum_nn : 0 ≤ ∑ e ∈ enteringSub A_avail X, x e :=
    Finset.sum_nonneg fun e _ ↦ hxnn e
  have hsum_lt : ((enteringEdges E_l X).card : ℝ) + ((enteringEdges F X).card : ℝ) +
      ((X ∩ (G.terminals \ minSetContaining ℱ t)).card : ℝ) +
      ∑ e ∈ enteringSub A_avail X, x e < (l : ℝ) + 1 := by
    linarith [hcut]
  have hEl_eq : (enteringEdges E_l X).card = l := by
    by_contra hne
    have hge1 : l + 1 ≤ (enteringEdges E_l X).card := by omega
    have hge1R : (l : ℝ) + 1 ≤ ((enteringEdges E_l X).card : ℝ) := by exact_mod_cast hge1
    have hFnn : (0 : ℝ) ≤ (enteringEdges F X).card := Nat.cast_nonneg _
    have hTnn : (0 : ℝ) ≤ (X ∩ (G.terminals \ minSetContaining ℱ t)).card := Nat.cast_nonneg _
    linarith
  have hF_eq : enteringEdges F X = ∅ := by
    rw [← Finset.card_eq_zero]
    by_contra hne
    have hge1 : 1 ≤ (enteringEdges F X).card := Nat.pos_of_ne_zero hne
    have hge1R : (1 : ℝ) ≤ ((enteringEdges F X).card : ℝ) := by exact_mod_cast hge1
    have hTnn : (0 : ℝ) ≤ (X ∩ (G.terminals \ minSetContaining ℱ t)).card := Nat.cast_nonneg _
    rw [hEl_eq] at hsum_lt
    linarith
  have hXres : X ∈ ℱ := mem_residualTightFamily.mpr ⟨mem_tightFamily.mpr ⟨hXU, hEl_eq⟩, hF_eq⟩
  have hTsdiff_eq : X ∩ (G.terminals \ minSetContaining ℱ t) = ∅ := by
    rw [← Finset.card_eq_zero]
    by_contra hne
    have hge1 : 1 ≤ (X ∩ (G.terminals \ minSetContaining ℱ t)).card := Nat.pos_of_ne_zero hne
    have hge1R : (1 : ℝ) ≤ ((X ∩ (G.terminals \ minSetContaining ℱ t)).card : ℝ) := by
      exact_mod_cast hge1
    rw [hEl_eq, hF_eq, Finset.card_empty, Nat.cast_zero] at hsum_lt
    linarith
  have hCt_sub_X : minSetContaining ℱ t ⊆ X :=
    (h𝒢.minSetContaining_spec htT ⟨X, hXres, htX⟩).2.2 X hXres htX
  have hXT_eq : X ∩ G.terminals = minSetContaining ℱ t ∩ G.terminals := by
    ext s
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hsX, hsT⟩
      refine ⟨?_, hsT⟩
      by_contra hsnot
      have hmem : s ∈ X ∩ (G.terminals \ minSetContaining ℱ t) :=
        Finset.mem_inter.mpr ⟨hsX, Finset.mem_sdiff.mpr ⟨hsT, hsnot⟩⟩
      rw [hTsdiff_eq] at hmem
      exact Finset.notMem_empty s hmem
    · rintro ⟨hsCt, hsT⟩
      exact ⟨hCt_sub_X hsCt, hsT⟩
  have hXstrict : X ∈ strictCoreFamily G.terminals ℱ :=
    mem_strictCoreFamily_iff.mpr ⟨hXres, minSetContaining ℱ t, hCt_min, hXT_eq⟩
  refine ⟨hXstrict, ?_⟩
  rw [hEl_eq, hF_eq, hTsdiff_eq, Finset.card_empty, Nat.cast_zero] at hsum_lt
  linarith

/-- **Claim `main.tex:822`**: if `x` is feasible for LP \eqref{eq:LPCores}, then Algorithm
`alg:LPSep` (`lpSepOracle`) returns `none` (certifying feasibility). -/
theorem lpSepOracle_verifies_feasible (G : KDSTInstance V) (F : Finset (V × V))
    {E_l A_avail : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star) (hsub : G.edges \ E_l ⊆ A_avail)
    (w : V × V → ℝ) (hw : ∀ e ∈ A_avail, 0 ≤ w e) {x : A_avail → ℝ}
    (hx : (strictCoreHSInstance G F hEl hfeas hsub w hw).IsLPFeasible x) :
    lpSepOracle G E_l F A_avail l x = none := by
  classical
  unfold lpSepOracle
  rw [dite_eq_right]
  rintro ⟨t, htT, hCt_min, hlt⟩
  have hrt : G.root ≠ t := fun heq ↦ G.root_not_mem_terminals (heq ▸ htT)
  obtain ⟨U, hrU, htU, hUeq⟩ := exists_cutWeight_eq_minRealCutBetween
    (sepAuxCap G E_l F A_avail x (minSetContaining (residualTightFamily G E_l l F) t)) hrt
  obtain ⟨hXstrict, hsum_lt⟩ :=
    violated_strictCore_of_cutWeight_lt G hEl hx.nonneg htT hCt_min hrU htU (hUeq.symm ▸ hlt)
  have hcov := hx.cover (enteringSub A_avail (Finset.univ \ U))
    (Finset.mem_image.mpr ⟨Finset.univ \ U, hXstrict, rfl⟩)
  linarith

/-- **Claim `main.tex:833` (soundness of returned cuts)**: whenever `x ≥ 0` and
`lpSepOracle ... x = some U_e`, `U_e` is the entering arc set of a strict $\mathcal{F}^F$-core
violated by `x` ($\sum_{e \in U_e} x_e < 1$). -/
theorem lpSepOracle_finds_violated_strictCore (G : KDSTInstance V) (F : Finset (V × V))
    {E_l A_avail : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star) (hsub : G.edges \ E_l ⊆ A_avail)
    (w : V × V → ℝ) (hw : ∀ e ∈ A_avail, 0 ≤ w e) {x : A_avail → ℝ} (hxnn : ∀ e, 0 ≤ x e)
    {U_e : Finset A_avail} (hcall : lpSepOracle G E_l F A_avail l x = some U_e) :
    U_e ∈ (strictCoreHSInstance G F hEl hfeas hsub w hw).sets ∧ ∑ e ∈ U_e, x e < 1 := by
  classical
  unfold lpSepOracle at hcall
  split_ifs at hcall with hex
  have hrt : G.root ≠ hex.choose := fun heq ↦ G.root_not_mem_terminals (heq ▸ hex.choose_spec.1)
  have hUe_eq : enteringSub A_avail (Finset.univ \
      (exists_cutWeight_eq_minRealCutBetween
        (sepAuxCap G E_l F A_avail x
          (minSetContaining (residualTightFamily G E_l l F) hex.choose)) hrt).choose) = U_e :=
    Option.some.inj hcall
  rw [← hUe_eq]
  have ht_spec := hex.choose_spec
  have hU_spec := (exists_cutWeight_eq_minRealCutBetween
    (sepAuxCap G E_l F A_avail x
      (minSetContaining (residualTightFamily G E_l l F) hex.choose)) hrt).choose_spec
  obtain ⟨hXstrict, hsum_lt⟩ := violated_strictCore_of_cutWeight_lt G hEl hxnn ht_spec.1
    ht_spec.2.1 hU_spec.1 hU_spec.2.1 (hU_spec.2.2.symm ▸ ht_spec.2.2)
  exact ⟨Finset.mem_image.mpr ⟨_, hXstrict, rfl⟩, hsum_lt⟩

/-- **Claim `main.tex:833` (completeness)**: if `x ≥ 0` and `lpSepOracle ... x = none`, then `x`
is feasible for LP \eqref{eq:LPCores}. -/
theorem lpSepOracle_mem_of_eq_none (G : KDSTInstance V) (F : Finset (V × V))
    {E_l A_avail : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star) (hsub : G.edges \ E_l ⊆ A_avail)
    (w : V × V → ℝ) (hw : ∀ e ∈ A_avail, 0 ≤ w e) {x : A_avail → ℝ} (hxnn : ∀ e, 0 ≤ x e)
    (hnone : lpSepOracle G E_l F A_avail l x = none) :
    (strictCoreHSInstance G F hEl hfeas hsub w hw).IsLPFeasible x := by
  classical
  set ℱ := residualTightFamily G E_l l F
  have h𝒢 := residualTightFamily_isTIntersecting G hEl F
  have hno_viol : ∀ t ∈ G.terminals,
      minSetContaining ℱ t ∈ minimalElements ℱ →
      (l : ℝ) + 1 ≤
        minRealCutBetween (sepAuxCap G E_l F A_avail x (minSetContaining ℱ t)) G.root t := by
    intro t htT hCt_min
    by_contra hlt
    push Not at hlt
    have hex : ∃ t' ∈ G.terminals,
        minSetContaining (residualTightFamily G E_l l F) t' ∈
          minimalElements (residualTightFamily G E_l l F) ∧
        minRealCutBetween
          (sepAuxCap G E_l F A_avail x (minSetContaining (residualTightFamily G E_l l F) t'))
          G.root t' < (l : ℝ) + 1 := ⟨t, htT, hCt_min, hlt⟩
    unfold lpSepOracle at hnone
    rw [dite_eq_left hex] at hnone
    cases hnone
  refine ⟨hxnn, fun U_e hUe ↦ ?_⟩
  rcases Finset.mem_image.mp hUe with ⟨X, hXstrict, rfl⟩
  rcases mem_strictCoreFamily_iff.mp hXstrict with ⟨hXres, C, hCmin, hXT_eq⟩
  obtain ⟨t, ht⟩ := h𝒢.nonempty_inter C (minimalElements_subset _ hCmin)
  rw [Finset.mem_inter] at ht
  have htXT : t ∈ X ∩ G.terminals := hXT_eq.symm ▸ (Finset.mem_inter.mpr ht)
  have htX : t ∈ X := (Finset.mem_inter.mp htXT).1
  have hCt_eq : minSetContaining ℱ t = C := by
    obtain ⟨hCt_mem, _, hCt_sub⟩ :=
      h𝒢.minSetContaining_spec ht.2 ⟨C, minimalElements_subset _ hCmin, ht.1⟩
    exact (mem_minimalElements.mp hCmin).2 _ hCt_mem
      (hCt_sub C (minimalElements_subset _ hCmin) ht.1)
  have hCt_min : minSetContaining ℱ t ∈ minimalElements ℱ := hCt_eq ▸ hCmin
  have hmin_ge := hno_viol t ht.2 hCt_min
  set U := Finset.univ \ X
  have hX_mem := mem_residualTightFamily.mp hXres
  have hX_tight := mem_tightFamily.mp hX_mem.1
  have hrX : G.root ∉ X := (mem_targetFamily.mp hX_tight.1).1
  have hrU : G.root ∈ U := by simp [U, hrX]
  have htU : t ∉ U := by simp [U, htX]
  have hUX : Finset.univ \ U = X := by
    ext v
    simp [U]
  have hcut := cutWeight_sepAuxCap G E_l F A_avail x (minSetContaining ℱ t) U hrU
  rw [hUX] at hcut
  have hle_cut := minRealCutBetween_le_cutWeight
    (sepAuxCap G E_l F A_avail x (minSetContaining ℱ t)) hrU htU
  have hTsdiff : X ∩ (G.terminals \ minSetContaining ℱ t) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro s hs
    rw [Finset.mem_inter, Finset.mem_sdiff] at hs
    have hsCT : s ∈ C ∩ G.terminals := hXT_eq ▸ Finset.mem_inter.mpr ⟨hs.1, hs.2.1⟩
    exact hs.2.2 (hCt_eq.symm ▸ (Finset.mem_inter.mp hsCT).1)
  rw [hX_tight.2, hX_mem.2, hTsdiff, Finset.card_empty, Finset.card_empty, Nat.cast_zero] at hcut
  linarith

/-- **Corollary `cor:seperation` (`main.tex:842-844`)**: Algorithm `alg:LPSep` (`lpSepOracle`) is an
exact covering separation oracle (`IsCoverSepOracle`) for LP \eqref{eq:LPCores}. -/
theorem lpSepOracle_isCoverSepOracle (G : KDSTInstance V) (F : Finset (V × V))
    {E_l A_avail : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star) (hsub : G.edges \ E_l ⊆ A_avail)
    (w : V × V → ℝ) (hw : ∀ e ∈ A_avail, 0 ≤ w e) :
    (strictCoreHSInstance G F hEl hfeas hsub w hw).IsCoverSepOracle
      (lpSepOracle G E_l F A_avail l) :=
  ⟨fun _ hnn hnone ↦ lpSepOracle_mem_of_eq_none G F hEl hfeas hsub w hw hnn hnone,
   fun _ _ hnn hsome ↦ lpSepOracle_finds_violated_strictCore G F hEl hfeas hsub w hw hnn hsome⟩

/-- **Corollary `cor:seperation` (ellipsoid-interface form)**: wrapping `lpSepOracle` in
`lpSepPolytope` yields a `Cslib.Algorithms.Ellipsoid.IsStrongSeparationOracle` for any target
objective bound `B ≥ 0`. -/
theorem lpSepOracle_isStrongSeparationOracle (G : KDSTInstance V) (F : Finset (V × V))
    {E_l A_avail : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star) (hsub : G.edges \ E_l ⊆ A_avail)
    (w : V × V → ℝ) (hw : ∀ e ∈ A_avail, 0 ≤ w e) {B : ℝ} (hB : 0 ≤ B) :
    IsStrongSeparationOracle
      ((strictCoreHSInstance G F hEl hfeas hsub w hw).lpPolytope B)
      ((strictCoreHSInstance G F hEl hfeas hsub w hw).lpSepPolytope
        (lpSepOracle G E_l F A_avail l) B) :=
  (strictCoreHSInstance G F hEl hfeas hsub w hw).lpSepPolytope_isStrongSeparationOracle
    (lpSepOracle_isCoverSepOracle G F hEl hfeas hsub w hw) hB

end StrictCoreLP

section ComputableRationalOracle

/-- Common positive denominator $D = \prod_{e \in A_{\mathrm{avail}}} \mathrm{den}(x_e)$ clearing
all rational coordinates of `x : A_avail → ℚ`. -/
def commonDen {E : Type*} [Fintype E] (x : E → ℚ) : ℕ :=
  ∏ e : E, (x e).den

/-- `commonDen x` is strictly positive. -/
theorem commonDen_pos {E : Type*} [Fintype E] (x : E → ℚ) : 0 < commonDen x :=
  Finset.prod_pos fun e _ ↦ (x e).den_pos

/-- Scaling `x e : ℚ` by `commonDen x` yields an exact integer equal to a natural number whenever
`0 ≤ x e`. -/
theorem commonDen_mul_rat_eq_nat {E : Type*} [Fintype E] (x : E → ℚ) (hx : ∀ e, 0 ≤ x e)
    (e : E) :
    ((commonDen x : ℕ) : ℝ) * (x e : ℝ) =
      (((x e * (commonDen x : ℚ)).num.toNat : ℕ) : ℝ) := by
  have hdvd : (x e).den ∣ commonDen x := Finset.dvd_prod_of_mem _ (Finset.mem_univ e)
  rcases hdvd with ⟨k, hk⟩
  have hden_ne : ((x e).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x e).den_pos.ne'
  have hprodQ : x e * (commonDen x : ℚ) = (((x e).num * (k : ℤ) : ℤ) : ℚ) := by
    calc x e * (commonDen x : ℚ)
        = ((x e).num : ℚ) / ((x e).den : ℚ) * (((x e).den : ℚ) * (k : ℚ)) := by
          rw [Rat.num_div_den, hk, Nat.cast_mul]
      _ = ((x e).num : ℚ) * (k : ℚ) := by field_simp [hden_ne]
      _ = (((x e).num * (k : ℤ) : ℤ) : ℚ) := by push_cast; rfl
  have hnum_nn : 0 ≤ (x e).num := Rat.num_nonneg.mpr (hx e)
  have hprod_nn : 0 ≤ (x e * (commonDen x : ℚ)).num := by
    rw [hprodQ, Rat.num_intCast]
    exact mul_nonneg hnum_nn (Int.natCast_nonneg k)
  have hden1 : (x e * (commonDen x : ℚ)).den = 1 := by
    rw [hprodQ, Rat.den_intCast]
  have hrat_eq : x e * (commonDen x : ℚ) = ((x e * (commonDen x : ℚ)).num.toNat : ℚ) := by
    have h1 : x e * (commonDen x : ℚ) = ((x e * (commonDen x : ℚ)).num : ℚ) := by
      have := (Rat.num_div_den (x e * (commonDen x : ℚ))).symm
      rwa [hden1, Nat.cast_one, div_one] at this
    rw [h1]
    exact_mod_cast (Int.toNat_of_nonneg hprod_nn).symm
  have hreal : ((x e * (commonDen x : ℚ) : ℚ) : ℝ) =
      (((x e * (commonDen x : ℚ)).num.toNat : ℕ) : ℝ) := by
    exact_mod_cast hrat_eq
  rw [Rat.cast_mul, Rat.cast_natCast, mul_comm] at hreal
  exact hreal

/-- Integer-capacitated `Network (Fin n)` obtained by scaling `sepAuxCap` by `D = commonDen x`,
suitable for `edmondsKarpDense` (`main.tex:806`). -/
def lpSepRatNetwork {n : ℕ} (G : KDSTInstance (Fin n)) (E_l F A_avail : Finset (Fin n × Fin n))
    (x : A_avail → ℚ) (C_t : Finset (Fin n)) (t : Fin n) : Network (Fin n) where
  s := G.root
  t := t
  cap u v :=
    let D := commonDen x
    D * (if (u, v) ∈ E_l then 1 else 0) +
    D * (if (u, v) ∈ F then 1 else 0) +
    D * (if u = G.root ∧ v ∈ G.terminals \ C_t then 1 else 0) +
    (if h : (u, v) ∈ A_avail then (x ⟨(u, v), h⟩ * (D : ℚ)).num.toNat else 0)

/-- The integer cut capacity of `lpSepRatNetwork` equals `commonDen x` times the real `cutWeight`
of `sepAuxCap` on `fun e ↦ (x e : ℝ)`. -/
theorem cutCapacity_lpSepRatNetwork {n : ℕ} (G : KDSTInstance (Fin n))
    (E_l F A_avail : Finset (Fin n × Fin n)) {x : A_avail → ℚ} (hx : ∀ e, 0 ≤ x e)
    (C_t U : Finset (Fin n)) (t : Fin n) :
    ((lpSepRatNetwork G E_l F A_avail x C_t t).cutCapacity U : ℝ) =
      (commonDen x : ℝ) * cutWeight (sepAuxCap G E_l F A_avail (fun e ↦ (x e : ℝ)) C_t) U := by
  unfold Network.cutCapacity cutWeight lpSepRatNetwork sepAuxCap
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h4 : (commonDen x : ℝ) * (if h : (u, v) ∈ A_avail then (x ⟨(u, v), h⟩ : ℝ) else 0) =
      ((if h : (u, v) ∈ A_avail then (x ⟨(u, v), h⟩ * (commonDen x : ℚ)).num.toNat else 0 : ℕ) :
        ℝ) := by
    by_cases h : (u, v) ∈ A_avail
    · simp only [h, ↓reduceDIte]
      exact commonDen_mul_rat_eq_nat x hx ⟨(u, v), h⟩
    · simp [h]
  have h1 : (commonDen x : ℝ) * (if (u, v) ∈ E_l then (1 : ℝ) else 0) =
      (commonDen x : ℝ) * ((if (u, v) ∈ E_l then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    split_ifs <;> simp
  have h2 : (commonDen x : ℝ) * (if (u, v) ∈ F then (1 : ℝ) else 0) =
      (commonDen x : ℝ) * ((if (u, v) ∈ F then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    split_ifs <;> simp
  have h3 : (commonDen x : ℝ) * (if u = G.root ∧ v ∈ G.terminals \ C_t then (1 : ℝ) else 0) =
      (commonDen x : ℝ) * ((if u = G.root ∧ v ∈ G.terminals \ C_t then (1 : ℕ) else 0 : ℕ) :
        ℝ) := by
    split_ifs <;> simp
  linarith

/-- Computable boolean test for whether `C_t` has no proper subset `C_s` among `{C_s : s ∈ T}`. -/
def isMinAmongComputed {n : ℕ} (G : KDSTInstance (Fin n)) (E_l F : Finset (Fin n × Fin n))
    (l : ℕ) (C_t : Finset (Fin n)) : Bool :=
  (List.finRange n).all fun s ↦
    if s ∈ G.terminals then
      match computeMinTightSet G E_l F l s with
      | none => true
      | some C_s => !decide (C_s ⊂ C_t)
    else true

/-- Computable test for whether `C_t` (computed via `computeMinTightSet`) is inclusion-minimal
among all `{C_s : s ∈ T}` (Proposition `prop:minSets`, `main.tex:701, 818`). -/
def isComputedMinimal {n : ℕ} (G : KDSTInstance (Fin n)) (E_l F : Finset (Fin n × Fin n))
    (l : ℕ) (t : Fin n) : Option (Finset (Fin n)) :=
  match computeMinTightSet G E_l F l t with
  | none => none
  | some C_t => if isMinAmongComputed G E_l F l C_t then some C_t else none

/-- Characterization of `isMinAmongComputed = true`. -/
private theorem isMinAmongComputed_eq_true_iff {n : ℕ} (G : KDSTInstance (Fin n))
    (E_l F : Finset (Fin n × Fin n)) (l : ℕ) (C_t : Finset (Fin n)) :
    isMinAmongComputed G E_l F l C_t = true ↔
      ∀ s ∈ G.terminals, ∀ C_s, computeMinTightSet G E_l F l s = some C_s → ¬ (C_s ⊂ C_t) := by
  unfold isMinAmongComputed
  rw [List.all_eq_true]
  constructor
  · intro h s hs C_s hcs
    have hs' := h s (List.mem_finRange s)
    simp only [hs, ↓reduceIte, hcs, Bool.not_eq_true', decide_eq_false_iff_not] at hs'
    exact hs'
  · intro h s _
    by_cases hs : s ∈ G.terminals
    · simp only [hs, ↓reduceIte]
      cases hcs : computeMinTightSet G E_l F l s with
      | none => rfl
      | some C_s =>
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact h s hs C_s hcs
    · simp [hs]

/-- `isComputedMinimal` agrees exactly with `minSetContaining ℱ t ∈ minimalElements ℱ`. -/
theorem isComputedMinimal_spec {n : ℕ} (G : KDSTInstance (Fin n))
    {E_l F : Finset (Fin n × Fin n)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hF : F ⊆ G.edges \ E_l) {t : Fin n} (ht : t ∈ G.terminals) :
    let ℱ := residualTightFamily G E_l l F
    (minSetContaining ℱ t ∈ minimalElements ℱ ↔
      isComputedMinimal G E_l F l t = some (minSetContaining ℱ t)) ∧
    (minSetContaining ℱ t ∉ minimalElements ℱ ↔ isComputedMinimal G E_l F l t = none) := by
  intro ℱ
  have h𝒢 := residualTightFamily_isTIntersecting G hEl F
  have hcomp_t := computeMinTightSet_spec G hEl hF ht
  have hiff : minSetContaining ℱ t ∈ minimalElements ℱ ↔
      isComputedMinimal G E_l F l t = some (minSetContaining ℱ t) := by
    constructor
    · intro hmin
      have hex_t : ∃ X ∈ ℱ, t ∈ X :=
        h𝒢.exists_mem_of_minSetContaining_mem (minimalElements_subset _ hmin)
      have hsome_t := hcomp_t.2.1.mp hex_t
      unfold isComputedMinimal
      rw [hsome_t]
      have hok : isMinAmongComputed G E_l F l (minSetContaining ℱ t) = true := by
        rw [isMinAmongComputed_eq_true_iff]
        intro s hs C_s hcs
        have hcomp_s := computeMinTightSet_spec G hEl hF hs
        have hexs : ∃ X ∈ ℱ, s ∈ X := by
          by_contra hno
          have hn := hcomp_s.2.2.mp hno
          rw [hcs] at hn
          cases hn
        have hCs_eq : C_s = minSetContaining ℱ s := by
          have hs' := hcomp_s.2.1.mp hexs
          rw [hcs] at hs'
          exact Option.some.inj hs'
        subst hCs_eq
        intro hssub
        have hCs_mem := (h𝒢.minSetContaining_spec hs hexs).1
        have heq := (mem_minimalElements.mp hmin).2 _ hCs_mem hssub.1
        exact hssub.2 (heq ▸ le_rfl)
      dsimp only
      rw [hok]
      rfl
    · intro hsome
      unfold isComputedMinimal at hsome
      cases hct : computeMinTightSet G E_l F l t with
      | none => rw [hct] at hsome; cases hsome
      | some C_t =>
        rw [hct] at hsome
        dsimp only at hsome
        cases hok : isMinAmongComputed G E_l F l C_t with
        | false => rw [hok] at hsome; simp at hsome
        | true =>
          rw [hok] at hsome
          simp only [↓reduceIte, Option.some.injEq] at hsome
          subst hsome
          have hex_t : ∃ X ∈ ℱ, t ∈ X := hcomp_t.2.1.mpr hct
          have hCt_mem := (h𝒢.minSetContaining_spec ht hex_t).1
          have hcond := (isMinAmongComputed_eq_true_iff G E_l F l _).mp hok
          refine mem_minimalElements.mpr ⟨hCt_mem, fun Y hY hYsub ↦ ?_⟩
          by_contra hne
          have hYssub : Y ⊂ minSetContaining ℱ t :=
            ⟨hYsub, fun h ↦ hne (Finset.Subset.antisymm hYsub h)⟩
          obtain ⟨s, hs⟩ := h𝒢.nonempty_inter Y hY
          rw [Finset.mem_inter] at hs
          have hexs : ∃ X ∈ ℱ, s ∈ X := ⟨Y, hY, hs.1⟩
          have hcs := (computeMinTightSet_spec G hEl hF hs.2).2.1.mp hexs
          have hCs_sub_Y : minSetContaining ℱ s ⊆ Y :=
            (h𝒢.minSetContaining_spec hs.2 hexs).2.2 Y hY hs.1
          have hCs_ssub : minSetContaining ℱ s ⊂ minSetContaining ℱ t :=
            lt_of_le_of_lt hCs_sub_Y hYssub
          exact hcond s hs.2 _ hcs hCs_ssub
  refine ⟨hiff, ?_⟩
  constructor
  · intro hnot
    unfold isComputedMinimal
    cases hct : computeMinTightSet G E_l F l t with
    | none => rfl
    | some C_t =>
      have hex_t : ∃ X ∈ ℱ, t ∈ X := by
        by_contra hno
        have hn := hcomp_t.2.2.mp hno
        rw [hct] at hn
        cases hn
      have hCt_eq : C_t = minSetContaining ℱ t := by
        have hs' := hcomp_t.2.1.mp hex_t
        rw [hct] at hs'
        exact Option.some.inj hs'
      subst hCt_eq
      cases hok : isMinAmongComputed G E_l F l (minSetContaining ℱ t) with
      | false =>
        dsimp only
        rw [hok]
        rfl
      | true =>
        exfalso
        apply hnot
        apply hiff.mpr
        unfold isComputedMinimal
        rw [hct]
        dsimp only
        rw [hok]
        simp
  · intro hnone hmin
    have hsome := hiff.mp hmin
    rw [hnone] at hsome
    cases hsome

/-- **Computable polynomial-time rational separation oracle (`lpSepOracleRat`)** on `Fin n`:
uses `isComputedMinimal` (`edmondsKarpDense`) and `edmondsKarpDense` on `lpSepRatNetwork` for each
terminal `t ∈ G.terminals` (`main.tex:792-816`). -/
def lpSepOracleRat {n : ℕ} (G : KDSTInstance (Fin n)) (E_l F A_avail : Finset (Fin n × Fin n))
    (l : ℕ) (x : A_avail → ℚ) : Option (Finset A_avail) :=
  (List.finRange n).findSome? fun t ↦
    if t ∈ G.terminals then
      match isComputedMinimal G E_l F l t with
      | none => none
      | some C_t =>
        let out := edmondsKarpDense (lpSepRatNetwork G E_l F A_avail x C_t t)
        if out.flow.value < ((commonDen x * (l + 1) : ℕ) : ℤ) then
          some (enteringSub A_avail (Finset.univ \ out.cut))
        else none
    else none

/-- **Correctness and polynomial Edmonds–Karp work bound of `lpSepOracleRat`**:
on any non-negative rational vector `x : A_avail → ℚ`, `lpSepOracleRat` returns `none` iff
`lpSepOracle` returns `none`, returns a violated strict-core constraint whenever `some U_e`,
and executes at most `n * posArcs.card` Edmonds–Karp augmentations per terminal. -/
theorem lpSepOracleRat_spec {n : ℕ} (G : KDSTInstance (Fin n)) (F : Finset (Fin n × Fin n))
    {E_l A_avail : Finset (Fin n × Fin n)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hF : F ⊆ G.edges \ E_l) (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star)
    (hsub : G.edges \ E_l ⊆ A_avail) (w : Fin n × Fin n → ℝ) (hw : ∀ e ∈ A_avail, 0 ≤ w e)
    {x : A_avail → ℚ} (hx : ∀ e, 0 ≤ x e) :
    let H := strictCoreHSInstance G F hEl hfeas hsub w hw
    (∀ t ∈ G.terminals, ∀ C_t,
      (edmondsKarpDense (lpSepRatNetwork G E_l F A_avail x C_t t)).augmentations ≤
        n * (lpSepRatNetwork G E_l F A_avail x C_t t).posArcs.card) ∧
    (lpSepOracleRat G E_l F A_avail l x = none → H.IsLPFeasible (fun e ↦ (x e : ℝ))) ∧
    (∀ U_e, lpSepOracleRat G E_l F A_avail l x = some U_e →
      U_e ∈ H.sets ∧ ∑ e ∈ U_e, (x e : ℝ) < 1) := by
  intro H
  have hxr_nn : ∀ e : A_avail, 0 ≤ (x e : ℝ) := fun e ↦ Rat.cast_nonneg.mpr (hx e)
  have hDpos : (0 : ℝ) < (commonDen x : ℝ) := Nat.cast_pos.mpr (commonDen_pos x)
  have haug_all : ∀ t ∈ G.terminals, ∀ C_t,
      (edmondsKarpDense (lpSepRatNetwork G E_l F A_avail x C_t t)).augmentations ≤
        n * (lpSepRatNetwork G E_l F A_avail x C_t t).posArcs.card := by
    intro t ht C_t
    have hrt : G.root ≠ t := fun h ↦ G.root_not_mem_terminals (h ▸ ht)
    have hrtN : (lpSepRatNetwork G E_l F A_avail x C_t t).s ≠
        (lpSepRatNetwork G E_l F A_avail x C_t t).t := hrt
    exact (edmondsKarpDense_correct (N := lpSepRatNetwork G E_l F A_avail x C_t t) hrtN).2.2.2.2.2
  have hval_eq : ∀ t ∈ G.terminals, ∀ C_t,
      let out := edmondsKarpDense (lpSepRatNetwork G E_l F A_avail x C_t t)
      (out.flow.value : ℝ) =
        (commonDen x : ℝ) *
          minRealCutBetween (sepAuxCap G E_l F A_avail (fun e ↦ (x e : ℝ)) C_t) G.root t ∧
      G.root ∈ out.cut ∧ t ∉ out.cut ∧
      cutWeight (sepAuxCap G E_l F A_avail (fun e ↦ (x e : ℝ)) C_t) out.cut =
        minRealCutBetween (sepAuxCap G E_l F A_avail (fun e ↦ (x e : ℝ)) C_t) G.root t := by
    intro t ht C_t
    have hrt : G.root ≠ t := fun h ↦ G.root_not_mem_terminals (h ▸ ht)
    have hrtN : (lpSepRatNetwork G E_l F A_avail x C_t t).s ≠
        (lpSepRatNetwork G E_l F A_avail x C_t t).t := hrt
    have hEK := edmondsKarpDense_correct (N := lpSepRatNetwork G E_l F A_avail x C_t t) hrtN
    set out := edmondsKarpDense (lpSepRatNetwork G E_l F A_avail x C_t t)
    have hr_out : G.root ∈ out.cut := hEK.2.1.1.1
    have ht_out : t ∉ out.cut := hEK.2.1.1.2
    have hcut_eq : (out.flow.value : ℝ) =
        (commonDen x : ℝ) *
          cutWeight (sepAuxCap G E_l F A_avail (fun e ↦ (x e : ℝ)) C_t) out.cut := by
      have h1 : (out.flow.value : ℝ) =
          ((lpSepRatNetwork G E_l F A_avail x C_t t).cutCapacity out.cut : ℝ) := by
        exact_mod_cast hEK.2.2.1
      rw [h1, cutCapacity_lpSepRatNetwork G E_l F A_avail hx C_t out.cut t]
    have hmin_eq : cutWeight (sepAuxCap G E_l F A_avail (fun e ↦ (x e : ℝ)) C_t) out.cut =
        minRealCutBetween (sepAuxCap G E_l F A_avail (fun e ↦ (x e : ℝ)) C_t) G.root t := by
      refine le_antisymm ?_ (minRealCutBetween_le_cutWeight _ hr_out ht_out)
      obtain ⟨U, hrU, htU, hUeq⟩ := exists_cutWeight_eq_minRealCutBetween
        (sepAuxCap G E_l F A_avail (fun e ↦ (x e : ℝ)) C_t) hrt
      rw [← hUeq]
      have hUcut : (lpSepRatNetwork G E_l F A_avail x C_t t).IsCut U := ⟨hrU, htU⟩
      have hcap_le : (lpSepRatNetwork G E_l F A_avail x C_t t).cutCapacity out.cut ≤
          (lpSepRatNetwork G E_l F A_avail x C_t t).cutCapacity U := hEK.2.1.2 U hUcut
      have hcap_leR : ((lpSepRatNetwork G E_l F A_avail x C_t t).cutCapacity out.cut : ℝ) ≤
          ((lpSepRatNetwork G E_l F A_avail x C_t t).cutCapacity U : ℝ) := by
        exact_mod_cast hcap_le
      rw [cutCapacity_lpSepRatNetwork G E_l F A_avail hx C_t out.cut t,
        cutCapacity_lpSepRatNetwork G E_l F A_avail hx C_t U t] at hcap_leR
      exact le_of_mul_le_mul_left hcap_leR hDpos
    exact ⟨by rw [hcut_eq, hmin_eq], hr_out, ht_out, hmin_eq⟩
  refine ⟨haug_all, ?_, ?_⟩
  · intro hnone
    refine lpSepOracle_mem_of_eq_none G F hEl hfeas hsub w hw hxr_nn ?_
    unfold lpSepOracle
    rw [dite_eq_right]
    rintro ⟨t, htT, hCt_min, hlt⟩
    have hstep_none : (if t ∈ G.terminals then
        match isComputedMinimal G E_l F l t with
        | none => none
        | some C_t =>
          let out := edmondsKarpDense (lpSepRatNetwork G E_l F A_avail x C_t t)
          if out.flow.value < ((commonDen x * (l + 1) : ℕ) : ℤ) then
            some (enteringSub A_avail (Finset.univ \ out.cut))
          else none
      else none) = none :=
      List.findSome?_eq_none_iff.mp hnone t (List.mem_finRange t)
    have hcm := (isComputedMinimal_spec G hEl hF htT).1.mp hCt_min
    simp only [htT, ↓reduceIte, hcm] at hstep_none
    have hv := (hval_eq t htT (minSetContaining (residualTightFamily G E_l l F) t)).1
    have hlt_int : (edmondsKarpDense (lpSepRatNetwork G E_l F A_avail x
        (minSetContaining (residualTightFamily G E_l l F) t) t)).flow.value <
        ((commonDen x * (l + 1) : ℕ) : ℤ) := by
      have hltR : ((edmondsKarpDense (lpSepRatNetwork G E_l F A_avail x
          (minSetContaining (residualTightFamily G E_l l F) t) t)).flow.value : ℝ) <
          (((commonDen x * (l + 1) : ℕ) : ℤ) : ℝ) := by
        rw [hv]
        push_cast
        exact mul_lt_mul_of_pos_left hlt hDpos
      exact_mod_cast hltR
    rw [ite_eq_left hlt_int] at hstep_none
    cases hstep_none
  · intro U_e hsome
    obtain ⟨t, _, ht_some⟩ := List.exists_of_findSome?_eq_some hsome
    by_cases htT : t ∈ G.terminals
    · simp only [htT, ↓reduceIte] at ht_some
      cases hcm : isComputedMinimal G E_l F l t with
      | none => rw [hcm] at ht_some; cases ht_some
      | some C_t =>
        rw [hcm] at ht_some
        have hCt_min : minSetContaining (residualTightFamily G E_l l F) t ∈
            minimalElements (residualTightFamily G E_l l F) := by
          by_contra hnot
          have hn := (isComputedMinimal_spec G hEl hF htT).2.mp hnot
          rw [hcm] at hn
          cases hn
        have hCt_eq : C_t = minSetContaining (residualTightFamily G E_l l F) t := by
          have hs' := (isComputedMinimal_spec G hEl hF htT).1.mp hCt_min
          rw [hcm] at hs'
          exact Option.some.inj hs'
        subst hCt_eq
        dsimp only at ht_some
        set out := edmondsKarpDense (lpSepRatNetwork G E_l F A_avail x
          (minSetContaining (residualTightFamily G E_l l F) t) t)
        by_cases hlt : out.flow.value < ((commonDen x * (l + 1) : ℕ) : ℤ)
        · rw [ite_eq_left hlt] at ht_some
          have hUe_eq : enteringSub A_avail (Finset.univ \ out.cut) = U_e :=
            Option.some.inj ht_some
          rw [← hUe_eq]
          have hv := hval_eq t htT (minSetContaining (residualTightFamily G E_l l F) t)
          have hltR : (out.flow.value : ℝ) < (commonDen x : ℝ) * ((l : ℝ) + 1) := by
            have h1 : (out.flow.value : ℝ) < (((commonDen x * (l + 1) : ℕ) : ℤ) : ℝ) := by
              exact_mod_cast hlt
            push_cast at h1
            exact h1
          have hmin_lt : minRealCutBetween (sepAuxCap G E_l F A_avail (fun e ↦ (x e : ℝ))
              (minSetContaining (residualTightFamily G E_l l F) t)) G.root t < (l : ℝ) + 1 := by
            rw [hv.1] at hltR
            exact lt_of_mul_lt_mul_left hltR hDpos.le
          obtain ⟨hXstrict, hsum_lt⟩ := violated_strictCore_of_cutWeight_lt G hEl hxr_nn htT
            hCt_min hv.2.1 hv.2.2.1 (hv.2.2.2.symm ▸ hmin_lt)
          exact ⟨Finset.mem_image.mpr ⟨_, hXstrict, rfl⟩, hsum_lt⟩
        · rw [ite_eq_right hlt] at ht_some
          cases ht_some
    · simp only [htT, ↓reduceIte] at ht_some
      cases ht_some

end ComputableRationalOracle

section LemmaStrictAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Generic HSRR instantiation for Lemma `l:strictAlgorithm` (`main.tex:543-545, 849-852`)**:
applies `hsrrPMF` with `lpSepOracle` on the repaired auxiliary graph `auxGraphEdges G E_l l F`
weighted by `metricWeight G E_l l F`. -/
noncomputable def strictCoreHSRRPMF (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg)
    (F : Finset (V × V)) {E_l : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star) : PMF (Finset (V × V) × ℕ) :=
  let H := strictCoreHSInstance G F hEl hfeas (sdiff_subset_auxGraphEdges G hT E_l F l)
    (metricWeight G E_l l F) (fun e _ ↦ metricWeight_nonneg G E_l F l e)
  let hsep := lpSepOracle_isCoverSepOracle G F hEl hfeas (sdiff_subset_auxGraphEdges G hT E_l F l)
    (metricWeight G E_l l F) (fun e _ ↦ metricWeight_nonneg G E_l F l e)
  PMF.map (fun res ↦ (liftEdges res.1, res.2)) (hsrrPMF H hsep)

/-- **Generic HSRR approximation bound (`main.tex:849-852`)**: every `(A, k)` in the support of
`strictCoreHSRRPMF` satisfies $A \subseteq E(G^F)$, covers all $\mathcal{F}^F$-cores, and has
$w^1(A) \le 16 (\lceil \ln(4 \cdot 2^{|S|} |T|) \rceil + 1) \cdot \mathrm{opt}_{\mathrm{aug}}$
(which is $O(|S| + \log |T|) \cdot \mathrm{opt}_{\mathrm{aug}}$, and $O(|S|) \cdot
\mathrm{opt}_{\mathrm{aug}}$ whenever $\log_2 |T| \le |S|$). -/
theorem strictCoreHSRR_support_spec (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg)
    {E_l F : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l) (hF : F ⊆ G.edges \ E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star)
    {res : Finset (V × V) × ℕ} (hres : res ∈ (strictCoreHSRRPMF G hT F hEl hfeas).support) :
    res.1 ⊆ auxGraphEdges G E_l l F ∧
      CoversFamily res.1 (coreFamily (residualTightFamily G E_l l F)) ∧
      edgeWeight (metricWeight G E_l l F) res.1 ≤
        16 * ((Nat.ceil (Real.log (4 * ((2 ^ G.steinerNodes.card * G.terminals.card : ℕ) : ℝ))) +
          1 : ℕ) : ℝ) * optAug G E_l l := by
  set H := strictCoreHSInstance G F hEl hfeas (sdiff_subset_auxGraphEdges G hT E_l F l)
    (metricWeight G E_l l F) (fun e _ ↦ metricWeight_nonneg G E_l F l e)
  set hsep := lpSepOracle_isCoverSepOracle G F hEl hfeas (sdiff_subset_auxGraphEdges G hT E_l F l)
    (metricWeight G E_l l F) (fun e _ ↦ metricWeight_nonneg G E_l F l e)
  unfold strictCoreHSRRPMF at hres
  rcases (PMF.mem_support_map_iff _ _ _).mp hres with ⟨⟨B, k⟩, hBk, heq⟩
  cases heq
  obtain ⟨hBfeas, hBwt⟩ := hsrr_support_spec H hsep hBk
  have hcov_strict :=
    (strictCoreHSInstance_isFeasible_iff G F hEl hfeas _ _ _ B).mp hBfeas
  have hcov_core := (coversCores_iff_coversStrictCores G hT hEl hF (liftEdges B)).mpr hcov_strict
  refine ⟨liftEdges_subset B, hcov_core, ?_⟩
  rw [strictCoreHSInstance_setWeight] at hBwt
  obtain ⟨A_opt, hAsub, hAcov, hAwt⟩ := exists_auxGraph_coreCover_le_optAug G hT hEl hfeas
  have hBopt_feas : H.IsFeasible (restrictEdges (auxGraphEdges G E_l l F) A_opt) := by
    rw [strictCoreHSInstance_isFeasible_iff, liftEdges_restrictEdges hAsub]
    exact (coversCores_iff_coversStrictCores G hT hEl hF A_opt).mp hAcov
  have hopt_le : H.optHittingSet ≤ optAug G E_l l := by
    calc H.optHittingSet
        ≤ H.setWeight (restrictEdges (auxGraphEdges G E_l l F) A_opt) :=
          H.optHittingSet_le hBopt_feas
      _ = edgeWeight (metricWeight G E_l l F) A_opt := by
          rw [strictCoreHSInstance_setWeight, liftEdges_restrictEdges hAsub]
      _ ≤ optAug G E_l l := hAwt
  have hcard_le : H.sets.card ≤ 2 ^ G.steinerNodes.card * G.terminals.card := by
    calc H.sets.card
        ≤ (strictCoreFamily G.terminals (residualTightFamily G E_l l F)).card :=
          Finset.card_image_le
      _ ≤ 2 ^ G.steinerNodes.card * G.terminals.card := card_strictCoreFamily_le G hEl F
  have hrounds_le : hsrrRounds H ≤
      Nat.ceil (Real.log (4 * ((2 ^ G.steinerNodes.card * G.terminals.card : ℕ) : ℝ))) + 1 := by
    rw [hsrrRounds_eq]
    by_cases h0 : H.sets.card = 0
    · simp only [h0, Nat.cast_zero, mul_zero, Real.log_zero, Nat.ceil_zero]
      omega
    · have hpos : (0 : ℝ) < 4 * (H.sets.card : ℝ) := by
        have : (0 : ℝ) < H.sets.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        positivity
      have hleR : 4 * (H.sets.card : ℝ) ≤
          4 * ((2 ^ G.steinerNodes.card * G.terminals.card : ℕ) : ℝ) := by
        have : (H.sets.card : ℝ) ≤ ((2 ^ G.steinerNodes.card * G.terminals.card : ℕ) : ℝ) := by
          exact_mod_cast hcard_le
        linarith
      have hlog := Real.log_le_log hpos hleR
      exact Nat.add_le_add_right (Nat.ceil_mono hlog) 1
  have hroundsR : (hsrrRounds H : ℝ) ≤
      ((Nat.ceil (Real.log (4 * ((2 ^ G.steinerNodes.card * G.terminals.card : ℕ) : ℝ))) + 1 :
        ℕ) : ℝ) := by exact_mod_cast hrounds_le
  have hopt_nn : 0 ≤ H.optHittingSet := by
    obtain ⟨B₀, _, hB₀⟩ := H.exists_optHittingSet
    rw [← hB₀]
    exact H.setWeight_nonneg B₀
  have hoptAug_nn : 0 ≤ optAug G E_l l := hopt_nn.trans hopt_le
  calc edgeWeight (metricWeight G E_l l F) (liftEdges B)
      ≤ 16 * (hsrrRounds H : ℝ) * H.optHittingSet := hBwt
    _ ≤ 16 * ((Nat.ceil (Real.log (4 * ((2 ^ G.steinerNodes.card * G.terminals.card : ℕ) : ℝ))) +
          1 : ℕ) : ℝ) * optAug G E_l l := by
        have hr_nn : (0 : ℝ) ≤ hsrrRounds H := Nat.cast_nonneg _
        nlinarith

/-- **Generic HSRR runtime tail bound**: `strictCoreHSRRPMF` terminates with `< M` failed trials
with probability at least `1 - (1 / 2) ^ M`. -/
theorem strictCoreHSRR_prob_lt (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg)
    (F : Finset (V × V)) {E_l : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star) (M : ℕ) :
    1 - (1 / 2 : ℝ) ^ M ≤
      pmfProb (strictCoreHSRRPMF G hT F hEl hfeas) (fun res ↦ res.2 < M) := by
  unfold strictCoreHSRRPMF
  rw [pmfProb_map]
  exact hsrr_prob_lt _ _ M

/-- Steiner-headed edges inside `G.edges \ E_l`, used as `E_top` in split rounding. -/
def steinerHeadEdges (G : KDSTInstance V) (E_l : Finset (V × V)) :
    Finset { e : V × V // e ∈ G.edges \ E_l } :=
  Finset.univ.filter fun e ↦ e.1.2 ∈ G.steinerNodes

/-- Under `TerminalsZeroOutDeg`, every strict core's entering arc set in `G.edges \ E_l` contains
at most `|S| + 1` non-Steiner-headed arcs (all heading into its unique terminal from `{r} ∪ S`). -/
private theorem strictCore_card_sdiff_steinerHead_le (G : KDSTInstance V)
    (hT : G.TerminalsZeroOutDeg) {E_l F : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hF : F ⊆ G.edges \ E_l) {X : Finset V}
    (hX : X ∈ strictCoreFamily G.terminals (residualTightFamily G E_l l F)) :
    (enteringSub (G.edges \ E_l) X \ steinerHeadEdges G E_l).card ≤
      G.steinerNodes.card + 1 := by
  rcases mem_strictCoreFamily_iff.mp hX with ⟨hXres, C, hCmin, hXT_eq⟩
  have hCT1 : (C ∩ G.terminals).card = 1 := card_minimal_inter_terminals_eq_one G hT hEl hF hCmin
  rw [← hXT_eq, Finset.card_eq_one] at hCT1
  obtain ⟨t₀, ht₀⟩ := hCT1
  have hrX : G.root ∉ X :=
    (mem_targetFamily.mp (mem_tightFamily.mp (mem_residualTightFamily.mp hXres).1).1).1
  have hcard_ins : (insert G.root G.steinerNodes).card ≤ G.steinerNodes.card + 1 :=
    Finset.card_insert_le G.root G.steinerNodes
  refine le_trans ?_ hcard_ins
  refine Finset.card_le_card_of_injOn (fun e ↦ e.1.1) ?_ ?_
  · intro e he
    rw [Finset.mem_coe, Finset.mem_sdiff, mem_enteringSub] at he
    have heG : e.1 ∈ G.edges := (Finset.mem_sdiff.mp e.2).1
    have huT : e.1.1 ∉ G.terminals := hT.not_mem heG
    by_cases hur : e.1.1 = G.root
    · simp [hur]
    · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (mem_steinerNodes.mpr ⟨hur, huT⟩))
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_sdiff, mem_enteringSub] at ha hb
    have ha_t : a.1.2 = t₀ := by
      have haS : a.1.2 ∉ G.steinerNodes := by
        intro hS
        exact ha.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)
      have haR : a.1.2 ≠ G.root := fun h ↦ hrX (h ▸ ha.1.2)
      have haT : a.1.2 ∈ G.terminals := by
        by_contra hnot
        exact haS (mem_steinerNodes.mpr ⟨haR, hnot⟩)
      have hmem : a.1.2 ∈ ({t₀} : Finset V) := ht₀ ▸ Finset.mem_inter.mpr ⟨ha.1.2, haT⟩
      exact Finset.mem_singleton.mp hmem
    have hb_t : b.1.2 = t₀ := by
      have hbS : b.1.2 ∉ G.steinerNodes := by
        intro hS
        exact hb.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)
      have hbR : b.1.2 ≠ G.root := fun h ↦ hrX (h ▸ hb.1.2)
      have hbT : b.1.2 ∈ G.terminals := by
        by_contra hnot
        exact hbS (mem_steinerNodes.mpr ⟨hbR, hnot⟩)
      have hmem : b.1.2 ∈ ({t₀} : Finset V) := ht₀ ▸ Finset.mem_inter.mpr ⟨hb.1.2, hbT⟩
      exact Finset.mem_singleton.mp hmem
    exact Subtype.ext (Prod.ext hab (ha_t.trans hb_t.symm))

/-- Under `TerminalsZeroOutDeg`, the projection `U ↦ U ∩ steinerHeadEdges` of the strict-core
hitting-set family depends only on `X ∩ S`, hence has cardinality at most `2 ^ |S|`. -/
private theorem strictCore_card_inter_steinerHead_le (G : KDSTInstance V)
    (hT : G.TerminalsZeroOutDeg) (F : Finset (V × V)) {E_l : Finset (V × V)} {l : ℕ}
    (hEl : G.IsOutconnected l E_l) (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star) :
    let H := strictCoreHSInstance G F hEl hfeas (Finset.Subset.refl _) G.weight
      (fun e he ↦ G.weight_nonneg e (Finset.mem_sdiff.mp he).1)
    (H.sets.image (fun U ↦ U ∩ steinerHeadEdges G E_l)).card ≤ 2 ^ G.steinerNodes.card := by
  intro H
  let φ : Finset V → Finset { e : V × V // e ∈ G.edges \ E_l } :=
    fun Y ↦ (steinerHeadEdges G E_l).filter fun e ↦ e.1.1 ∉ Y ∧ e.1.2 ∈ Y
  have hsub : H.sets.image (fun U ↦ U ∩ steinerHeadEdges G E_l) ⊆
      G.steinerNodes.powerset.image φ := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨U, hU, rfl⟩
    rcases Finset.mem_image.mp hU with ⟨X, hX, rfl⟩
    refine Finset.mem_image.mpr ⟨X ∩ G.steinerNodes,
      Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
    have hXres := (mem_strictCoreFamily_iff.mp hX).mem
    have hrX : G.root ∉ X :=
      (mem_targetFamily.mp (mem_tightFamily.mp (mem_residualTightFamily.mp hXres).1).1).1
    ext e
    simp only [φ, Finset.mem_filter, Finset.mem_inter, mem_enteringSub]
    constructor
    · rintro ⟨heTop, hu, hv⟩
      have huX : e.1.1 ∉ X := by
        intro huX'
        have heG : e.1 ∈ G.edges := (Finset.mem_sdiff.mp e.2).1
        have huT : e.1.1 ∉ G.terminals := hT.not_mem heG
        have huR : e.1.1 ≠ G.root := fun h ↦ hrX (h ▸ huX')
        exact hu ⟨huX', mem_steinerNodes.mpr ⟨huR, huT⟩⟩
      exact ⟨⟨huX, hv.1⟩, heTop⟩
    · rintro ⟨⟨huX, hvX⟩, heTop⟩
      have hvS : e.1.2 ∈ G.steinerNodes := (Finset.mem_filter.mp heTop).2
      exact ⟨heTop, fun h ↦ huX h.1, ⟨hvX, hvS⟩⟩
  calc (H.sets.image (fun U ↦ U ∩ steinerHeadEdges G E_l)).card
      ≤ (G.steinerNodes.powerset.image φ).card := Finset.card_le_card hsub
    _ ≤ G.steinerNodes.powerset.card := Finset.card_image_le
    _ = 2 ^ G.steinerNodes.card := Finset.card_powerset G.steinerNodes

/-- **Unconditional $O(|S|)$ Las Vegas core-cover algorithm (`strictCoreCoverPMF`)**:
applies `splitRoundLasVegasPMF` with separation oracle `lpSepOracle` on `G.edges \ E_l`
(subset of repaired `auxGraphEdges`), achieving a `32 * (|S| + 2) * optAug` core cover for ALL
$|S|, |T|$ without requiring $|S| = \Omega(\log |T|)$. -/
noncomputable def strictCoreCoverPMF (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg)
    {E_l F : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l) (hF : F ⊆ G.edges \ E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star) : PMF (Finset (V × V) × ℕ) :=
  let hw : ∀ e ∈ G.edges \ E_l, 0 ≤ G.weight e := fun e he ↦
    G.weight_nonneg e (Finset.mem_sdiff.mp he).1
  let H := strictCoreHSInstance G F hEl hfeas (Finset.Subset.refl _) G.weight hw
  let hsep := lpSepOracle_isCoverSepOracle G F hEl hfeas (Finset.Subset.refl _) G.weight hw
  let hcard_term : ∀ U ∈ H.sets, (U \ steinerHeadEdges G E_l).card ≤ G.steinerNodes.card + 1 := by
    intro U hU
    rcases Finset.mem_image.mp hU with ⟨X, hX, rfl⟩
    exact strictCore_card_sdiff_steinerHead_le G hT hEl hF hX
  let hcard_top : (H.sets.image (fun U ↦ U ∩ steinerHeadEdges G E_l)).card ≤
      2 ^ G.steinerNodes.card :=
    strictCore_card_inter_steinerHead_le G hT F hEl hfeas
  PMF.map (fun res ↦ (liftEdges res.1, res.2))
    (splitRoundLasVegasPMF H (steinerHeadEdges G E_l) G.steinerNodes.card hsep hcard_term hcard_top)

/-- **Unconditional Lemma `l:strictAlgorithm` (`main.tex:543-545`, Part 1 — zero-error guarantee)**:
every `(A, k)` in the support of `strictCoreCoverPMF` satisfies `A ⊆ G.edges \ E_l` (hence
`A ⊆ auxGraphEdges G E_l l F`), covers all $\mathcal{F}^F$-cores, and has
$w^1(A) \le w(A) \le 32 (|S| + 2) \cdot \mathrm{opt}_{\mathrm{aug}}(G, E_\ell)$. -/
theorem strictCoreCover_support_spec (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg)
    {E_l F : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l) (hF : F ⊆ G.edges \ E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star)
    {res : Finset (V × V) × ℕ} (hres : res ∈ (strictCoreCoverPMF G hT hEl hF hfeas).support) :
    res.1 ⊆ G.edges \ E_l ∧
      res.1 ⊆ auxGraphEdges G E_l l F ∧
      CoversFamily res.1 (coreFamily (residualTightFamily G E_l l F)) ∧
      edgeWeight G.weight res.1 ≤ 32 * ((G.steinerNodes.card : ℝ) + 2) * optAug G E_l l ∧
      edgeWeight (metricWeight G E_l l F) res.1 ≤
        32 * ((G.steinerNodes.card : ℝ) + 2) * optAug G E_l l := by
  let hw : ∀ e ∈ G.edges \ E_l, 0 ≤ G.weight e := fun e he ↦
    G.weight_nonneg e (Finset.mem_sdiff.mp he).1
  set H := strictCoreHSInstance G F hEl hfeas (Finset.Subset.refl _) G.weight hw
  unfold strictCoreCoverPMF at hres
  rcases (PMF.mem_support_map_iff _ _ _).mp hres with ⟨⟨B, k⟩, hBk, heq⟩
  cases heq
  obtain ⟨hBfeas, hBwt⟩ := splitRoundLasVegas_support_spec H _ _ _ _ _ hBk
  have hsub_sdiff : liftEdges B ⊆ G.edges \ E_l := liftEdges_subset B
  have hsub_aux : liftEdges B ⊆ auxGraphEdges G E_l l F :=
    hsub_sdiff.trans (sdiff_subset_auxGraphEdges G hT E_l F l)
  have hcov_strict :=
    (strictCoreHSInstance_isFeasible_iff G F hEl hfeas (Finset.Subset.refl _) G.weight hw B).mp
      hBfeas
  have hcov_core := (coversCores_iff_coversStrictCores G hT hEl hF (liftEdges B)).mpr hcov_strict
  rw [strictCoreHSInstance_setWeight] at hBwt
  obtain ⟨F_opt, hFopt, hopt_eq⟩ := exists_optAug hfeas
  have hFaug := (isFeasibleAug_iff_forall_tightCut G hEl F_opt).mp hFopt
  have hFopt_feas : H.IsFeasible (restrictEdges (G.edges \ E_l) F_opt) := by
    rw [strictCoreHSInstance_isFeasible_iff, liftEdges_restrictEdges hFaug.1, coversFamily_iff]
    intro X hX
    have hXres := (mem_strictCoreFamily_iff.mp hX).mem
    exact hFaug.2.covers (residualTightFamily_subset_tightFamily G E_l l F hXres)
  have hopt_le : H.optHittingSet ≤ optAug G E_l l := by
    calc H.optHittingSet
        ≤ H.setWeight (restrictEdges (G.edges \ E_l) F_opt) := H.optHittingSet_le hFopt_feas
      _ = edgeWeight G.weight F_opt := by
          rw [strictCoreHSInstance_setWeight, liftEdges_restrictEdges hFaug.1]
      _ = optAug G E_l l := hopt_eq
  have hwt_le : edgeWeight G.weight (liftEdges B) ≤
      32 * ((G.steinerNodes.card : ℝ) + 2) * optAug G E_l l := by
    calc edgeWeight G.weight (liftEdges B)
        ≤ 32 * ((G.steinerNodes.card : ℝ) + 2) * H.optHittingSet := hBwt
      _ ≤ 32 * ((G.steinerNodes.card : ℝ) + 2) * optAug G E_l l :=
          mul_le_mul_of_nonneg_left hopt_le (by positivity)
  have hmetric_le : edgeWeight (metricWeight G E_l l F) (liftEdges B) ≤
      edgeWeight G.weight (liftEdges B) :=
    edgeWeight_le_of_pointwise fun e he ↦ (mem_metricEdges_of_mem_sdiff (hsub_sdiff he)).2
  exact ⟨hsub_sdiff, hsub_aux, hcov_core, hwt_le, hmetric_le.trans hwt_le⟩

/-- **Unconditional Lemma `l:strictAlgorithm` (`main.tex:543-545`, Part 2 — runtime tail bound)**:
for any trial budget `M : ℕ` (including `M = G.edges.card` giving `1 - 2^{-|E|}` and
`M = G.edges.card + 1` giving `1 - 2^{-(|E|+1)}`), `strictCoreCoverPMF` terminates with fewer than
`M` failed trials with probability at least `1 - (1 / 2) ^ M`. -/
theorem strictCoreCover_prob_lt (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg)
    {E_l F : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l) (hF : F ⊆ G.edges \ E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star) (M : ℕ) :
    1 - (1 / 2 : ℝ) ^ M ≤
      pmfProb (strictCoreCoverPMF G hT hEl hF hfeas) (fun res ↦ res.2 < M) := by
  unfold strictCoreCoverPMF
  rw [pmfProb_map]
  exact splitRoundLasVegas_prob_lt _ _ _ _ _ _ M

end LemmaStrictAlgorithm

end Papers.arxiv_2407_07543
