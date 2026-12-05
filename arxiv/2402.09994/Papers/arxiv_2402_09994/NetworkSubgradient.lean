module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Yixin Tao, László A. Végh,
   "Approximating Competitive Equilibrium by Nash Welfare", arXiv:2402.09994 (v3),
   https://arxiv.org/abs/2402.09994v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2402_09994.NetworkUtility
public import PaperLib.Optimization.LinearProgramming.ParametricSubgradient

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Parametric LP Supergradients and Network Fitting Pairs (`arxiv-2402.09994`, Appendix D)

Parametric linear programming supergradient characterization (`lem:lp-subgradient`), primal-dual
fitting pairs (`IsFittingPair`) for generalized flow networks, orthant supergradient
characterization of network utilities (`lem:genflow-subgradient`), and the Gale demand KKT
characterization (`lem::gale-kkt-flow`).

## Main declarations

- **Parametric LP supergradient (`lem:lp-subgradient`)**: `paramLP_supergrad_iff`.
- **Fitting pairs**: `IsFittingPair`, `IsFittingPair.netFlow_sink_le`, `IsFittingPair.utility_eq`,
  `IsFittingPair.convex`, `exists_isFittingPair`.
- **Network supergradient & Gale KKT (`lem:genflow-subgradient`, `lem::gale-kkt-flow`)**:
  `mem_orthantSupergrad_networkUtility_iff`,
  `mem_orthantSupergrad_networkUtility_eq_iff_of_no_in_supply`,
  `mem_galeDemandSet_networkUtility_iff`.

## Source correspondence

- `network-utilities.tex`, Appendix D:
  Lemma D.1 (`\label{lem:lp-subgradient}`, lines 7--57: `paramLP_supergrad_iff`),
  Lemma D.2 (`\label{lem:genflow-subgradient}`, lines 62--78:
  `mem_orthantSupergrad_networkUtility_iff`,
  `mem_orthantSupergrad_networkUtility_eq_iff_of_no_in_supply`), and
  Lemma D.6 (`\label{lem::gale-kkt-flow}`, lines 120--128: `mem_galeDemandSet_networkUtility_iff`).

## Formalization notes

- `network-utilities.tex` (`arXiv:2402.09994v3`, Lemma D.2 `\label{lem:genflow-subgradient}`,
  lines 62--78): over $\mathbb{R}_{\ge 0}^{\mathcal{M}}$, boundary supergradients at $x_j = 0$
  satisfy $\pi_j \le g_j$ (with equality when $x_j > 0$ or when no arc enters supply nodes),
  captured in `mem_orthantSupergrad_networkUtility_iff`,
  `mem_orthantSupergrad_networkUtility_eq_iff_of_no_in_supply`, and counterexample
  `exists_orthantSupergrad_ne_fittingPair`.
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2402_09994

/-! ### 3. Lemma D.1, Fitting Pairs, Lemma D.2, and Lemma D.6 (`lem::gale-kkt-flow`) -/
section FittingPairsAndKKT
/-- Parametric LP supergradient characterization on `ParamLPDomain`. -/
theorem paramLP_supergrad_iff {k l m : Type*} [Fintype k] [Fintype l] [Fintype m]
    {A : Matrix k l ℝ} {B : Matrix k m ℝ} {b : k → ℝ} {c : l → ℝ} {x g : m → ℝ}
    (hx : x ∈ LinearProgramming.ParamLPDomain A B b c) :
    g ∈ supergradOn (dotProductBilin m) (LinearProgramming.ParamLPDomain A B b c)
        (LinearProgramming.paramLPValue A B b c) x ↔
      ∃ pi : k → ℝ, LinearProgramming.ParamLPDualOptimal A B b c x pi ∧ Bᵀ *ᵥ pi = g := by
  rw [mem_supergradOn_iff, and_iff_right hx]; simp only [dotProductBilin_apply]
  exact LinearProgramming.mem_supergrad_paramLPValue_iff hx
section FittingPairDefs
variable {M V E : Type*} [Fintype E] [DecidableEq V]
/-- Flow `f : E → ℝ` and potential `pi : V → ℝ` form a fitting pair at `x : M → ℝ`. -/
def IsFittingPair (GN : GeneralizedNetwork M V E) (x : M → ℝ) (f : E → ℝ) (pi : V → ℝ) :
    Prop := GN.IsFeasible x f ∧ (∀ v, 0 ≤ pi v) ∧ pi GN.net.sink = 1 ∧
  (∀ v, v ≠ GN.net.sink → -GN.supplyVec x v < GeneralizedFlow.netFlow GN.net f v → pi v = 0) ∧
  (∀ e, f e < GN.net.cap e → GN.net.gain e * pi (GN.net.dst e) - pi (GN.net.src e) ≤ 0) ∧
  (∀ e, 0 < f e → 0 ≤ GN.net.gain e * pi (GN.net.dst e) - pi (GN.net.src e))
theorem isFittingPair_def (GN : GeneralizedNetwork M V E) (x : M → ℝ) (f : E → ℝ)
    (pi : V → ℝ) : IsFittingPair GN x f pi =
      (GN.IsFeasible x f ∧ (∀ v, 0 ≤ pi v) ∧ pi GN.net.sink = 1 ∧
      (∀ v, v ≠ GN.net.sink → -GN.supplyVec x v < GeneralizedFlow.netFlow GN.net f v → pi v = 0) ∧
      (∀ e, f e < GN.net.cap e → GN.net.gain e * pi (GN.net.dst e) - pi (GN.net.src e) ≤ 0) ∧
      (∀ e, 0 < f e → 0 ≤ GN.net.gain e * pi (GN.net.dst e) - pi (GN.net.src e))) := rfl
@[simp, grind =] theorem isFittingPair_iff (GN : GeneralizedNetwork M V E) (x : M → ℝ) (f : E → ℝ)
    (pi : V → ℝ) : IsFittingPair GN x f pi ↔
      GN.IsFeasible x f ∧ (∀ v, 0 ≤ pi v) ∧ pi GN.net.sink = 1 ∧
      (∀ v, v ≠ GN.net.sink → -GN.supplyVec x v < GeneralizedFlow.netFlow GN.net f v → pi v = 0) ∧
      (∀ e, f e < GN.net.cap e → GN.net.gain e * pi (GN.net.dst e) - pi (GN.net.src e) ≤ 0) ∧
      (∀ e, 0 < f e → 0 ≤ GN.net.gain e * pi (GN.net.dst e) - pi (GN.net.src e)) := Iff.rfl
theorem IsFittingPair.isFeasible {GN : GeneralizedNetwork M V E} {x : M → ℝ} {f : E → ℝ}
    {pi : V → ℝ} (h : IsFittingPair GN x f pi) : GN.IsFeasible x f := h.1
theorem IsFittingPair.nonneg {GN : GeneralizedNetwork M V E} {x : M → ℝ} {f : E → ℝ}
    {pi : V → ℝ} (h : IsFittingPair GN x f pi) (v : V) : 0 ≤ pi v := h.2.1 v
theorem IsFittingPair.sink_eq_one {GN : GeneralizedNetwork M V E} {x : M → ℝ} {f : E → ℝ}
    {pi : V → ℝ} (h : IsFittingPair GN x f pi) : pi GN.net.sink = 1 := h.2.2.1
theorem IsFittingPair.eq_zero_of_lt_netFlow {GN : GeneralizedNetwork M V E} {x : M → ℝ}
    {f : E → ℝ} {pi : V → ℝ} (h : IsFittingPair GN x f pi) {v : V} (hvt : v ≠ GN.net.sink)
    (hlt : -GN.supplyVec x v < GeneralizedFlow.netFlow GN.net f v) : pi v = 0 :=
  h.2.2.2.1 v hvt hlt
theorem IsFittingPair.reducedGain_nonpos {GN : GeneralizedNetwork M V E} {x : M → ℝ}
    {f : E → ℝ} {pi : V → ℝ} (h : IsFittingPair GN x f pi) {e : E} (hlt : f e < GN.net.cap e) :
    GN.net.gain e * pi (GN.net.dst e) - pi (GN.net.src e) ≤ 0 := h.2.2.2.2.1 e hlt
theorem IsFittingPair.reducedGain_nonneg {GN : GeneralizedNetwork M V E} {x : M → ℝ}
    {f : E → ℝ} {pi : V → ℝ} (h : IsFittingPair GN x f pi) {e : E} (hpos : 0 < f e) :
    0 ≤ GN.net.gain e * pi (GN.net.dst e) - pi (GN.net.src e) := h.2.2.2.2.2 e hpos
end FittingPairDefs
/-- Weak-duality sink-flow comparison for a fitting pair `(f, pi)` against any feasible
`(y, f')`. -/
theorem IsFittingPair.netFlow_sink_le {M V E : Type*} [Fintype M] [Finite V] [Fintype E]
    [DecidableEq V] {GN : GeneralizedNetwork M V E} {x y : M → ℝ} {f f' : E → ℝ} {pi : V → ℝ}
    (hfit : IsFittingPair GN x f pi) (hf' : GN.IsFeasible y f') :
    GeneralizedFlow.netFlow GN.net f' GN.net.sink ≤
      GeneralizedFlow.netFlow GN.net f GN.net.sink +
        ∑ j : M, pi (GN.supplyVertex j) * (y j - x j) := by
  classical
  cases nonempty_fintype V; have hadj := GeneralizedFlow.sum_mul_netFlow GN.net (f' - f) pi
  simp only [Pi.sub_apply] at hadj
  have hrhs : (∑ e : E, (GN.net.gain e * pi (GN.net.dst e) - pi (GN.net.src e)) *
      (f' e - f e)) ≤ 0 := Finset.sum_nonpos fun e _ ↦ by
    rcases (hfit.isFeasible.le_cap e).eq_or_lt with hcap | hlt
    · rcases (hfit.isFeasible.nonneg e).eq_or_lt with hf0 | hf_pos
      · have hf'0 : f' e = 0 := le_antisymm (by linarith [hf'.le_cap e]) (hf'.nonneg e)
        rw [← hf0, hf'0, sub_zero, mul_zero]
      · exact mul_nonpos_of_nonneg_of_nonpos (hfit.reducedGain_nonneg hf_pos)
          (sub_nonpos.mpr (hcap ▸ hf'.le_cap e))
    · rcases (hfit.isFeasible.nonneg e).eq_or_lt with hf0 | hf_pos
      · rw [← hf0, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (hfit.reducedGain_nonpos hlt) (hf'.nonneg e)
      · rw [le_antisymm (hfit.reducedGain_nonpos hlt) (hfit.reducedGain_nonneg hf_pos), zero_mul]
  have hterm : ∀ v ∈ Finset.univ.erase GN.net.sink,
      -(if v ∈ GN.supplySet then pi v * GN.supplyVec (y - x) v else 0) ≤
        pi v * GeneralizedFlow.netFlow GN.net (f' - f) v := fun v hv ↦ by
    have hvt := (Finset.mem_erase.mp hv).1; rw [GeneralizedFlow.netFlow_sub]
    rcases (hfit.nonneg v).eq_or_lt with hpiv0 | hpiv_pos
    · by_cases hvS : v ∈ GN.supplySet <;> simp [hvS, ← hpiv0]
    · have hle_f := not_lt.mp fun hlt ↦ hpiv_pos.ne' (hfit.eq_zero_of_lt_netFlow hvt hlt)
      have hge_f' : -GN.supplyVec y v ≤ GeneralizedFlow.netFlow GN.net f' v := by
        by_cases hvS : v ∈ GN.supplySet
        · exact hf'.to_isFeasibleFlow.supply_le_netFlow hvS
        · rw [GN.supplyVec_apply_of_notMem y hvS, neg_zero]; exact hf'.zero_le_netFlow hvS hvt
      have hmul := mul_le_mul_of_nonneg_left (sub_le_sub hge_f' hle_f) hpiv_pos.le
      by_cases hvS : v ∈ GN.supplySet
      · rcases hvS with ⟨j, rfl⟩; simp only [GN.supplyVertex_mem_supplySet, ↓reduceIte,
          GN.supplyVec_apply_supplyVertex, Pi.sub_apply] at hmul ⊢; linarith
      · simp only [hvS, ↓reduceIte, GN.supplyVec_apply_of_notMem _ hvS, neg_zero,
          sub_self, mul_zero] at hmul ⊢; exact hmul
  have hsup_sum : (∑ v ∈ Finset.univ.erase GN.net.sink,
      if v ∈ GN.supplySet then pi v * GN.supplyVec (y - x) v else 0) =
      ∑ j : M, pi (GN.supplyVertex j) * (y j - x j) := by
    have h1 := GN.sum_ite_supplySet_mul (fun j ↦ pi (GN.supplyVertex j) * (y j - x j)) 1
    simp only [Pi.one_apply, mul_one] at h1
    rw [← h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ GN.net.sink),
      ite_eq_right_iff.mpr (fun h ↦ absurd h GN.sink_notMem_supplySet), zero_add]
    exact Finset.sum_congr rfl fun v _ ↦ by
      by_cases hvS : v ∈ GN.supplySet <;> [obtain ⟨j, rfl⟩ := hvS; skip] <;> [simp; simp [hvS]]
  have hsum_v := Finset.sum_le_sum hterm; rw [Finset.sum_neg_distrib, hsup_sum] at hsum_v
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ GN.net.sink),
    hfit.sink_eq_one, one_mul, GeneralizedFlow.netFlow_sub] at hadj; linarith
/-- For any fitting pair `(f, pi)` with respect to `x`, `f` attains `GN.utility x`. -/
theorem IsFittingPair.utility_eq {M V E : Type*} [Finite M] [Finite V] [Fintype E] [DecidableEq V]
    {GN : GeneralizedNetwork M V E} {x : M → ℝ} {f : E → ℝ} {pi : V → ℝ}
    (hfit : IsFittingPair GN x f pi) :
    GN.utility x = GeneralizedFlow.netFlow GN.net f GN.net.sink := by
  cases nonempty_fintype M
  refine le_antisymm (csSup_le ⟨_, f, hfit.isFeasible, rfl⟩ ?_)
    (GN.netFlow_sink_le_utility hfit.isFeasible)
  rintro _ ⟨f', hf', rfl⟩; simpa using hfit.netFlow_sink_le hf'
/-- For fixed node potentials `pi`, convex combinations preserve `IsFittingPair`. -/
theorem IsFittingPair.convex {M V E : Type*} [Fintype E] [DecidableEq V]
    {GN : GeneralizedNetwork M V E} {x₁ x₂ : M → ℝ} {f₁ f₂ : E → ℝ} {pi : V → ℝ} {a b : ℝ}
    (h₁ : IsFittingPair GN x₁ f₁ pi) (h₂ : IsFittingPair GN x₂ f₂ pi)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsFittingPair GN (a • x₁ + b • x₂) (a • f₁ + b • f₂) pi := by
  refine ⟨h₁.isFeasible.convex h₂.isFeasible ha hb hab, h₁.nonneg, h₁.sink_eq_one,
    fun v hvt hlt ↦ ?_, fun e hlt ↦ ?_, fun e hpos ↦ ?_⟩
  · have hsup (x₀ f₀) (hf₀ : GN.IsFeasible x₀ f₀) :
        -GN.supplyVec x₀ v ≤ GeneralizedFlow.netFlow GN.net f₀ v := by
      by_cases hvS : v ∈ GN.supplySet
      · exact hf₀.to_isFeasibleFlow.supply_le_netFlow hvS
      · rw [GN.supplyVec_apply_of_notMem x₀ hvS, neg_zero]; exact hf₀.zero_le_netFlow hvS hvt
    rw [GN.supplyVec_add, GN.supplyVec_smul, GN.supplyVec_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, GeneralizedFlow.netFlow_add,
      GeneralizedFlow.netFlow_smul, GeneralizedFlow.netFlow_smul] at hlt
    by_cases h1 : -GN.supplyVec x₁ v < GeneralizedFlow.netFlow GN.net f₁ v
    · exact h₁.eq_zero_of_lt_netFlow hvt h1
    · exact h₂.eq_zero_of_lt_netFlow hvt <| by
        by_contra h2'; nlinarith [hsup x₁ f₁ h₁.isFeasible, hsup x₂ f₂ h₂.isFeasible]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlt; by_cases h1 : f₁ e < GN.net.cap e
    · exact h₁.reducedGain_nonpos h1
    · refine h₂.reducedGain_nonpos ?_; by_contra h2'
      have hlt' : a * f₁ e + b * f₂ e < (a + b) * GN.net.cap e := by rw [hab, one_mul]; exact hlt
      nlinarith [h₁.isFeasible.le_cap e, h₂.isFeasible.le_cap e]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpos; by_cases h1 : 0 < f₁ e
    · exact h₁.reducedGain_nonneg h1
    · refine h₂.reducedGain_nonneg ?_; by_contra h2'
      nlinarith [h₁.isFeasible.nonneg e, h₂.isFeasible.nonneg e]
section NetworkLP
variable {M V E : Type*}
private noncomputable def netCoeff [DecidableEq V] (GN : GeneralizedNetwork M V E)
    (v : V) (e : E) : ℝ :=
  (if GN.net.dst e = v then GN.net.gain e else 0) - (if GN.net.src e = v then 1 else 0)
private lemma netCoeff_dotProduct [Fintype E] [DecidableEq V] (GN : GeneralizedNetwork M V E)
    (v : V) (f : E → ℝ) : netCoeff GN v ⬝ᵥ f = GeneralizedFlow.netFlow GN.net f v := by
  simp only [netCoeff, dotProduct, sub_mul, Finset.sum_sub_distrib, GeneralizedFlow.netFlow_def]
  congr 1 <;> exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
private noncomputable def netLPA [DecidableEq V] [DecidableEq E]
    (GN : GeneralizedNetwork M V E) : Matrix (E ⊕ V ⊕ M) E ℝ := Matrix.of fun r e ↦ match r with
    | .inl e' => if e' = e then 1 else 0
    | .inr (.inl v) => if v = GN.net.sink then 0 else -netCoeff GN v e
    | .inr (.inr _) => 0
private noncomputable def netLPB [DecidableEq M] [DecidableEq V]
    (GN : GeneralizedNetwork M V E) : Matrix (E ⊕ V ⊕ M) M ℝ := Matrix.of fun r j ↦ match r with
    | .inl _ => 0
    | .inr (.inl v) => if GN.supplyVertex j = v then 1 else 0
    | .inr (.inr j') => if j' = j then 1 else 0
private noncomputable def netLPb (GN : GeneralizedNetwork M V E) : E ⊕ V ⊕ M → ℝ :=
  fun r ↦ match r with | .inl e => GN.net.cap e | _ => 0
private lemma netLP_mulVec [Fintype M] [Fintype E] [DecidableEq M] [DecidableEq V] [DecidableEq E]
    (GN : GeneralizedNetwork M V E) (x : M → ℝ) (f : E → ℝ) :
    (∀ e', (netLPA GN *ᵥ f) (.inl e') = f e') ∧ (∀ v, (netLPA GN *ᵥ f) (.inr (.inl v)) =
      if v = GN.net.sink then 0 else -GeneralizedFlow.netFlow GN.net f v) ∧
    (∀ j', (netLPA GN *ᵥ f) (.inr (.inr j')) = 0) ∧ (∀ e', (netLPB GN *ᵥ x) (.inl e') = 0) ∧
    (∀ v, (netLPB GN *ᵥ x) (.inr (.inl v)) = GN.supplyVec x v) ∧
    (∀ j', (netLPB GN *ᵥ x) (.inr (.inr j')) = x j') := by
  refine ⟨fun _ ↦ by simp [netLPA, Matrix.mulVec, dotProduct], fun v ↦ ?_,
    fun _ ↦ by simp [netLPA, Matrix.mulVec, dotProduct],
    fun _ ↦ by simp [netLPB, Matrix.mulVec, dotProduct], fun v ↦ ?_,
    fun _ ↦ by simp [netLPB, Matrix.mulVec, dotProduct]⟩
  · simp only [netLPA, Matrix.mulVec, dotProduct, Matrix.of_apply]; by_cases hvt : v = GN.net.sink
    · simp [hvt]
    · simp only [hvt, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]
      rw [← dotProduct, netCoeff_dotProduct]
  · simp only [netLPB, Matrix.mulVec, dotProduct, Matrix.of_apply]; by_cases hv : v ∈ GN.supplySet
    · rcases hv with ⟨j, rfl⟩
      simp [GN.supplyVertex.injective.eq_iff, GN.supplyVec_apply_supplyVertex]
    · rw [GN.supplyVec_apply_of_notMem x hv]; exact Finset.sum_eq_zero fun j _ ↦ by
        simp [show GN.supplyVertex j ≠ v from fun h ↦ hv ⟨j, h⟩]
private lemma netLP_primalFeas_iff [Fintype M] [Finite V] [Fintype E]
    [DecidableEq M] [DecidableEq V] [DecidableEq E]
    (GN : GeneralizedNetwork M V E) (x : M → ℝ) (f : E → ℝ) :
    LinearProgramming.ParamLPPrimalFeasible (netLPA GN) (netLPB GN) (netLPb GN) x f ↔
      x ∈ nonnegOrthant M ∧ GN.IsFeasible x f := by
  cases nonempty_fintype V
  obtain ⟨hA1, hA2, hA3, hB1, hB2, hB3⟩ := netLP_mulVec GN x f
  rw [LinearProgramming.paramLPPrimalFeasible_iff, GN.isFeasible_iff, mem_nonnegOrthant_iff]
  constructor
  · rintro ⟨hrow, hf0⟩; refine ⟨fun j ↦ ?_, fun e ↦ ⟨hf0 e, ?_⟩, fun j ↦ ?_, fun v hvS hvt ↦ ?_⟩
    · have h := hrow (.inr (.inr j)); rw [hA3, Pi.add_apply, hB3] at h; simpa [netLPb] using h
    · have h := hrow (.inl e); rw [hA1, Pi.add_apply, hB1] at h; simpa [netLPb] using h
    · have h := hrow (.inr (.inl (GN.supplyVertex j))); rw [hA2, Pi.add_apply, hB2] at h
      simp only [GN.disjoint_sink j, ↓reduceIte, GN.supplyVec_apply_supplyVertex,
        netLPb, add_zero] at h; linarith
    · have h := hrow (.inr (.inl v)); rw [hA2, Pi.add_apply, hB2] at h
      simp only [hvt, ↓reduceIte, GN.supplyVec_apply_of_notMem x hvS, netLPb, add_zero] at h
      linarith
  · rintro ⟨hx, hcap, hsup, hcons⟩; refine ⟨fun r ↦ ?_, fun e ↦ (hcap e).1⟩
    rcases r with e | v | j
    · rw [hA1, Pi.add_apply, hB1]; simpa [netLPb] using (hcap e).2
    · rw [hA2, Pi.add_apply, hB2]; simp only [netLPb, add_zero]; by_cases hvt : v = GN.net.sink
      · subst hvt; simp [GN.supplyVec_apply_sink]
      · by_cases hvS : v ∈ GN.supplySet
        · rcases hvS with ⟨j, rfl⟩
          simp only [hvt, ↓reduceIte, GN.supplyVec_apply_supplyVertex]; linarith [hsup j]
        · simp only [hvt, ↓reduceIte, GN.supplyVec_apply_of_notMem x hvS]
          linarith [hcons v hvS hvt]
    · rw [hA3, Pi.add_apply, hB3]; simpa [netLPb] using hx j
private lemma netLP_domain_and_value [Fintype M] [Finite V] [Fintype E]
    [DecidableEq M] [DecidableEq V] [DecidableEq E] (GN : GeneralizedNetwork M V E) :
    LinearProgramming.ParamLPDomain (netLPA GN) (netLPB GN) (netLPb GN)
        (netCoeff GN GN.net.sink) = nonnegOrthant M ∧ ∀ x ∈ nonnegOrthant M,
        LinearProgramming.paramLPValue (netLPA GN) (netLPB GN) (netLPb GN)
          (netCoeff GN GN.net.sink) x = GN.utility x := by
  cases nonempty_fintype V
  have hdom : LinearProgramming.ParamLPDomain (netLPA GN) (netLPB GN) (netLPb GN)
      (netCoeff GN GN.net.sink) = nonnegOrthant M := by
    ext x; rw [LinearProgramming.mem_paramLPDomain_iff]; constructor
    · rintro ⟨⟨f, hf⟩, _⟩; exact ((netLP_primalFeas_iff GN x f).mp hf).1
    · intro hx; refine ⟨⟨0, (netLP_primalFeas_iff GN x 0).mpr ⟨hx, GN.isFeasible_zero hx⟩⟩,
        ⟨∑ e, GN.net.gain e * GN.net.cap e, ?_⟩⟩
      rintro _ ⟨f, hf, rfl⟩; dsimp only; rw [netCoeff_dotProduct]
      exact
        ((netLP_primalFeas_iff GN x f).mp hf).2.to_isFeasibleFlow.netFlow_sink_le_sum_gain_mul_cap
  refine ⟨hdom, fun x hx ↦ ?_⟩
  rw [LinearProgramming.paramLPValue_def, GN.utility_eq_sSup]; congr 1; ext val; constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, ((netLP_primalFeas_iff GN x f).mp hf).2, (netCoeff_dotProduct GN _ f).symm⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, (netLP_primalFeas_iff GN x f).mpr ⟨hx, hf⟩, netCoeff_dotProduct GN _ f⟩
private lemma fittingPair_of_netLPDualOptimal [Fintype M] [Fintype V] [Fintype E]
    [DecidableEq M] [DecidableEq V] [DecidableEq E] (GN : GeneralizedNetwork M V E)
    {x g : M → ℝ} (hx : x ∈ nonnegOrthant M) {f : E → ℝ} (hf : GN.IsFeasible x f)
    (hval : GeneralizedFlow.netFlow GN.net f GN.net.sink = GN.utility x)
    {μ : E ⊕ V ⊕ M → ℝ}
    (hμ : LinearProgramming.ParamLPDualOptimal (netLPA GN) (netLPB GN) (netLPb GN)
      (netCoeff GN GN.net.sink) x μ) (hg : (netLPB GN)ᵀ *ᵥ μ = g) :
    ∃ pi : V → ℝ, IsFittingPair GN x f pi ∧
      (∀ j, pi (GN.supplyVertex j) ≤ g j) ∧ (∀ j, 0 < x j → pi (GN.supplyVertex j) = g j) := by
  classical
  have hz := (netLP_primalFeas_iff GN x f).mpr ⟨hx, hf⟩
  have heq_val : (netLPB GN *ᵥ x + netLPb GN) ⬝ᵥ μ = netCoeff GN GN.net.sink ⬝ᵥ f := by
    rw [hμ.dotProduct_eq_paramLPValue, (netLP_domain_and_value GN).2 x hx, ← hval,
      netCoeff_dotProduct]
  obtain ⟨hcs₁, hcs₂⟩ :=
    (LinearProgramming.paramLP_complementary_slackness_iff hz hμ.isParamLPDualFeasible).mp heq_val
  let pi : V → ℝ := fun v ↦ if v = GN.net.sink then 1 else μ (.inr (.inl v))
  have hBt (j) : pi (GN.supplyVertex j) + μ (.inr (.inr j)) = g j := by
    have hmul : ((netLPB GN)ᵀ *ᵥ μ) j =
        μ (.inr (.inl (GN.supplyVertex j))) + μ (.inr (.inr j)) := by
      simp [netLPB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hpi : pi (GN.supplyVertex j) = μ (.inr (.inl (GN.supplyVertex j))) := by
      simp [pi, GN.disjoint_sink j]
    rw [hpi, ← hmul, hg]
  have hAt_e (e) : ((netLPA GN)ᵀ *ᵥ μ) e - netCoeff GN GN.net.sink e =
      μ (.inl e) - (GN.net.gain e * pi (GN.net.dst e) - pi (GN.net.src e)) := by
    have hmul : ((netLPA GN)ᵀ *ᵥ μ) e = μ (.inl e) +
        ∑ v : V, (if v = GN.net.sink then 0 else -netCoeff GN v e) * μ (.inr (.inl v)) := by
      simp [netLPA, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type]
    have h1 : (∑ v : V, (if v = GN.net.sink then 0 else -netCoeff GN v e) * μ (.inr (.inl v))) =
        -∑ v ∈ Finset.univ.erase GN.net.sink, pi v * netCoeff GN v e := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ GN.net.sink),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_mul, zero_add, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v hv ↦ by simp [pi, (Finset.mem_erase.mp hv).1, mul_comm]
    have h2 := Finset.add_sum_erase Finset.univ (fun v ↦ pi v * netCoeff GN v e)
      (Finset.mem_univ GN.net.sink)
    simp only [pi, ↓reduceIte, one_mul] at h2; have hgain : (∑ v : V, pi v * netCoeff GN v e) =
        GN.net.gain e * pi (GN.net.dst e) - pi (GN.net.src e) := by
      simp only [netCoeff, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, mul_one,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
    rw [hmul]; linarith
  obtain ⟨hA1, hA2, hA3, hB1, hB2, hB3⟩ := netLP_mulVec GN x f
  refine ⟨pi, ⟨hf, fun v ↦ ?_, by simp [pi], fun v hvt hlt ↦ ?_, fun e hlt ↦ ?_, fun e hpos ↦ ?_⟩,
      fun j ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hv : v = GN.net.sink <;> simp [pi, hv, hμ.isParamLPDualFeasible.nonneg]
  · have h := hcs₁ (.inr (.inl v))
    rw [Pi.add_apply, hB2, hA2, ite_eq_right_iff.mpr (fun h ↦ absurd h hvt)] at h
    have hμ0 : μ (.inr (.inl v)) = 0 :=
      (mul_eq_zero.mp h).resolve_left (by simp [netLPb]; linarith)
    simp [pi, hvt, hμ0]
  · have h := hcs₁ (.inl e); rw [Pi.add_apply, hB1, hA1] at h
    have hμe0 : μ (.inl e) = 0 := (mul_eq_zero.mp h).resolve_left (by simp [netLPb]; linarith)
    have hdual := hμ.isParamLPDualFeasible.le_transpose_mulVec e
    rw [← sub_nonneg, hAt_e e, hμe0, zero_sub, neg_nonneg] at hdual; exact hdual
  · have heq0 := (mul_eq_zero.mp (hcs₂ e)).resolve_right hpos.ne'
    rw [hAt_e e, sub_eq_zero] at heq0; rw [← heq0]; exact hμ.isParamLPDualFeasible.nonneg (.inl e)
  · linarith [hBt j, hμ.isParamLPDualFeasible.nonneg (.inr (.inr j))]
  · have h := hcs₁ (.inr (.inr j)); rw [Pi.add_apply, hB3, hA3] at h
    have hγ0 : μ (.inr (.inr j)) = 0 :=
      (mul_eq_zero.mp h).resolve_left (by simp [netLPb]; linarith)
    linarith [hBt j]
end NetworkLP
/-- Supergradient characterization for generalized network utility functions on `nonnegOrthant M`.
-/
theorem mem_orthantSupergrad_networkUtility_iff
    {M V E : Type*} [Fintype M] [Finite V] [Fintype E] [DecidableEq V]
    (GN : GeneralizedNetwork M V E) {x g : M → ℝ} (hx : x ∈ nonnegOrthant M) :
    g ∈ orthantSupergrad GN.utility x ↔ ∃ f pi, IsFittingPair GN x f pi ∧
        (∀ j, pi (GN.supplyVertex j) ≤ g j) ∧
        (∀ j, 0 < x j → pi (GN.supplyVertex j) = g j) := by
  classical
  cases nonempty_fintype V; constructor
  · intro hg; obtain ⟨hdom, hval_eq⟩ := netLP_domain_and_value GN
    obtain ⟨μ, hμ, hBμ⟩ := (LinearProgramming.mem_orthantSupergrad_paramLPValue_iff
      (hDom := hdom) hx).mp fun t ht ↦ by rw [hval_eq t ht, hval_eq x hx]; exact hg.2 t ht
    obtain ⟨f, hf, hval⟩ := GN.exists_optimalFlow hx
    exact ⟨f, fittingPair_of_netLPDualOptimal GN hx hf hval hμ hBμ⟩
  · rintro ⟨f, pi, hfit, hle, heq⟩; refine mem_orthantSupergrad_iff.mpr ⟨hx, fun y hy ↦ ?_⟩
    obtain ⟨f', hf', hval'⟩ := GN.exists_optimalFlow hy
    have h1 := hfit.netFlow_sink_le hf'; rw [hval', ← hfit.utility_eq] at h1
    have h2 : (∑ j : M, pi (GN.supplyVertex j) * (y j - x j)) ≤ g ⬝ᵥ (y - x) :=
      Finset.sum_le_sum fun j _ ↦ by
        rcases (hx j).eq_or_lt with hx0 | hx_pos
        · rw [← hx0, sub_zero, Pi.sub_apply, ← hx0, sub_zero]
          exact mul_le_mul_of_nonneg_right (hle j) (hy j)
        · rw [heq j hx_pos, Pi.sub_apply]
    linarith
/-- When no arc enters any supply node, orthant supergradients coincide with restrictions of
fitting-pair potentials to `supplyVertex`. -/
theorem mem_orthantSupergrad_networkUtility_eq_iff_of_no_in_supply
    {M V E : Type*} [Fintype M] [Finite V] [Fintype E] [DecidableEq V]
    (GN : GeneralizedNetwork M V E) (hno : ∀ e, GN.net.dst e ∉ GN.supplySet)
    {x g : M → ℝ} (hx : x ∈ nonnegOrthant M) :
    g ∈ orthantSupergrad GN.utility x ↔
      ∃ f pi, IsFittingPair GN x f pi ∧ ∀ j, pi (GN.supplyVertex j) = g j := by
  classical
  constructor
  · intro hg
    obtain ⟨f, pi, hfit, hle, heq⟩ := (mem_orthantSupergrad_networkUtility_iff GN hx).mp hg
    have hg0 (j) : 0 ≤ g j := by
      let y : M → ℝ := x + Pi.single j 1
      have hy : y ∈ nonnegOrthant M := fun i ↦ by
        by_cases hi : i = j <;> simp [y, hi, hx i]; linarith [hx j]
      have hsup := hg.2 y hy
      rw [show y - x = Pi.single j 1 from by ext i; simp [y], dotProduct_single, mul_one] at hsup
      linarith [GN.utility_mono hx (y := y) fun i ↦ by by_cases hi : i = j <;> simp [y, hi]]
    let pi' : V → ℝ := Function.extend GN.supplyVertex g pi
    have hpi'_sup (j) : pi' (GN.supplyVertex j) = g j :=
      GN.supplyVertex.injective.extend_apply g pi j
    have hpi'_not {v : V} (hv : v ∉ GN.supplySet) : pi' v = pi v :=
      Function.extend_apply' g pi v fun ⟨j, hj⟩ ↦ hv ⟨j, hj⟩
    have hdst0 (j) : (∑ e, if GN.net.dst e = GN.supplyVertex j then
        GN.net.gain e * f e else 0) = 0 := Finset.sum_eq_zero fun e _ ↦ by
      simp [show GN.net.dst e ≠ GN.supplyVertex j from
        fun h ↦ hno e (h ▸ GN.supplyVertex_mem_supplySet j)]
    refine ⟨f, pi', ⟨hfit.isFeasible, fun v ↦ ?_, ?_, fun v hvt hlt ↦ ?_,
        fun e hlt ↦ ?_, fun e hpos ↦ ?_⟩, hpi'_sup⟩
    · by_cases hv : v ∈ GN.supplySet
      · obtain ⟨j, rfl⟩ := hv; exact (hpi'_sup j).symm ▸ hg0 j
      · exact (hpi'_not hv).symm ▸ hfit.nonneg v
    · rw [hpi'_not GN.sink_notMem_supplySet]; exact hfit.sink_eq_one
    · by_cases hv : v ∈ GN.supplySet
      · obtain ⟨j, rfl⟩ := hv
        have hnet_le0 : GeneralizedFlow.netFlow GN.net f (GN.supplyVertex j) ≤ 0 := by
          rw [GeneralizedFlow.netFlow_def, hdst0 j, zero_sub]
          exact neg_nonpos.mpr (Finset.sum_nonneg fun e _ ↦ by
            split_ifs <;> [exact hfit.isFeasible.nonneg e; exact le_rfl])
        have hxj_pos : 0 < x j := by
          by_contra hx0; have hxj0 := le_antisymm (not_lt.mp hx0) (hx j)
          simp only [GN.supplyVec_apply_supplyVertex, hxj0, neg_zero] at hlt; linarith
        rw [hpi'_sup j, ← heq j hxj_pos]; exact hfit.eq_zero_of_lt_netFlow hvt hlt
      · rw [hpi'_not hv]; exact hfit.eq_zero_of_lt_netFlow hvt hlt
    · have hsrc_le : pi (GN.net.src e) ≤ pi' (GN.net.src e) := by
        by_cases hs : GN.net.src e ∈ GN.supplySet
        · obtain ⟨j, hj⟩ := hs; rw [← hj, hpi'_sup j]; exact hle j
        · rw [hpi'_not hs]
      rw [hpi'_not (hno e)]; linarith [hfit.reducedGain_nonpos hlt]
    · have hsrc_eq : pi' (GN.net.src e) = pi (GN.net.src e) := by
        by_cases hs : GN.net.src e ∈ GN.supplySet
        · obtain ⟨j, hj⟩ := hs; have hxj_pos : 0 < x j := by
            have hnet_le : GeneralizedFlow.netFlow GN.net f (GN.supplyVertex j) ≤ -f e := by
              rw [GeneralizedFlow.netFlow_def, hdst0 j, zero_sub]
              have hle_sum : f e ≤ ∑ e', if GN.net.src e' = GN.supplyVertex j then f e' else 0 :=
                (Finset.single_le_sum (fun e' _ ↦ by
                  split_ifs <;> [exact hfit.isFeasible.nonneg e'; exact le_rfl])
                  (Finset.mem_univ e)).trans_eq' (by simp [hj])
              linarith
            linarith [hfit.isFeasible.supply_le_netFlow j]
          rw [← hj, hpi'_sup j, heq j hxj_pos]
        · rw [hpi'_not hs]
      rw [hpi'_not (hno e), hsrc_eq]; exact hfit.reducedGain_nonneg hpos
  · rintro ⟨f, pi, hfit, hg⟩; exact (mem_orthantSupergrad_networkUtility_iff GN hx).mpr
      ⟨f, pi, hfit, fun j ↦ (hg j).le, fun j _ ↦ hg j⟩
/-- For every `x ∈ nonnegOrthant M`, there exists a fitting pair `(f, pi)` with respect to `x`. -/
theorem exists_isFittingPair {M V E : Type*} [Finite M] [Finite V] [Fintype E] [DecidableEq V]
    (GN : GeneralizedNetwork M V E) {x : M → ℝ} (hx : x ∈ nonnegOrthant M) :
    ∃ f pi, IsFittingPair GN x f pi := by
  classical
  cases nonempty_fintype M; cases nonempty_fintype V
  have hx_dom : x ∈ LinearProgramming.ParamLPDomain (netLPA GN) (netLPB GN) (netLPb GN)
      (netCoeff GN GN.net.sink) := (netLP_domain_and_value GN).1.symm ▸ hx
  obtain ⟨_, μ, _, hμ, _⟩ :=
    LinearProgramming.exists_paramLPPrimalOptimal_and_dualOptimal_of_mem_domain hx_dom
  obtain ⟨f, hf, hval⟩ := GN.exists_optimalFlow hx
  obtain ⟨pi, hfit, _⟩ := fittingPair_of_netLPDualOptimal GN hx hf hval hμ rfl
  exact ⟨f, pi, hfit⟩

/-- Counterexample showing that on `nonnegOrthant M`, an orthant supergradient `g` of a generalized
network utility at a boundary point `x j = 0` need not equal `pi (GN.supplyVertex j)` for any
fitting pair `(f, pi)` when an arc enters supply vertex `j`. -/
theorem exists_orthantSupergrad_ne_fittingPair :
    let GN : GeneralizedNetwork (Fin 2) (Fin 3) (Fin 2) :=
      { net :=
          { src := fun e ↦ if e = 0 then 0 else 1
            dst := fun e ↦ if e = 0 then 2 else 0
            sink := 2
            cap := fun _ ↦ 2
            gain := fun _ ↦ 1
            cap_nonneg := fun _ ↦ by norm_num
            gain_pos := fun _ ↦ zero_lt_one }
        supplyVertex := Fin.castSuccEmb
        disjoint_sink := fun j h ↦ by fin_cases j <;> cases h }
    IsGeneralizedNetworkUtility GN.utility ∧
      (![2, 1] : Fin 2 → ℝ) ∈ orthantSupergrad GN.utility ![0, 1] ∧
      ¬ ∃ f pi, IsFittingPair GN ![0, 1] f pi ∧ ∀ j, pi (GN.supplyVertex j) = ![2, 1] j := by
  intro GN
  have hnet_f (f : Fin 2 → ℝ) : GeneralizedFlow.netFlow GN.net f 0 = f 1 - f 0 ∧
      GeneralizedFlow.netFlow GN.net f 1 = -f 1 ∧
      GeneralizedFlow.netFlow GN.net f 2 = f 0 := by
    simp only [GeneralizedFlow.netFlow_def, Fin.sum_univ_two, GN]; norm_num
  have hutil_le {y : Fin 2 → ℝ} (hy : y ∈ nonnegOrthant (Fin 2)) :
      GN.utility y ≤ y 0 + y 1 := by
    rw [GN.utility_eq_sSup]
    refine csSup_le ⟨0, 0, GN.isFeasible_zero hy, by simp⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    have hf0 := hf.supply_le_netFlow 0; have hf1 := hf.supply_le_netFlow 1
    change -y 0 ≤ GeneralizedFlow.netFlow GN.net f 0 at hf0
    change -y 1 ≤ GeneralizedFlow.netFlow GN.net f 1 at hf1
    rw [(hnet_f f).1] at hf0; rw [(hnet_f f).2.1] at hf1; rw [(hnet_f f).2.2]; linarith
  have hzero : GN.utility 0 = 0 :=
    le_antisymm (by simpa using hutil_le (y := 0) (zero_mem_nonnegOrthant _))
      (GN.utility_nonneg (zero_mem_nonnegOrthant _))
  have hpos_x (z : Fin 2 → ℝ) (hz : z ∈ nonnegOrthant (Fin 2)) (hz_sum : z 0 + z 1 ≤ 2) :
      z 0 + z 1 ≤ GN.utility z := by
    let f : Fin 2 → ℝ := ![z 0 + z 1, z 1]
    have hf : GN.IsFeasible z f := (GN.isFeasible_iff z f).mpr
      ⟨fun e ↦ by
         fin_cases e
         · exact ⟨add_nonneg (hz 0) (hz 1), hz_sum⟩
         · exact ⟨hz 1, by dsimp [GN, f]; linarith [hz 0]⟩,
       fun j ↦ by
         fin_cases j
         · change -z 0 ≤ GeneralizedFlow.netFlow GN.net f 0
           rw [(hnet_f f).1]; norm_num [f]
         · change -z 1 ≤ GeneralizedFlow.netFlow GN.net f 1
           rw [(hnet_f f).2.1]; norm_num [f],
       fun v hvS hvt ↦ by
         fin_cases v
         · exact False.elim (hvS ⟨0, rfl⟩)
         · exact False.elim (hvS ⟨1, rfl⟩)
         · exact False.elim (hvt rfl)⟩
    have hsink := GN.netFlow_sink_le_utility hf
    change GeneralizedFlow.netFlow GN.net f 2 ≤ GN.utility z at hsink
    rw [(hnet_f f).2.2] at hsink; simpa [f] using hsink
  have hx10_ge := hpos_x ![1, 0] (fun j ↦ by fin_cases j <;> norm_num) (by norm_num)
  have hux_pos : 0 < GN.utility ![1, 0] := by simp at hx10_ge; linarith
  have hx01_ge := hpos_x ![0, 1] (fun j ↦ by fin_cases j <;> norm_num) (by norm_num)
  have hx01_le := hutil_le (y := ![0, 1]) (fun j ↦ by fin_cases j <;> norm_num)
  have hux01 : GN.utility ![0, 1] = 1 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx01_ge hx01_le; linarith
  refine ⟨GN.isGeneralizedNetworkUtility hzero ⟨![1, 0], fun j ↦ by fin_cases j <;> norm_num,
      hux_pos⟩, mem_orthantSupergrad_iff.mpr ⟨fun j ↦ by fin_cases j <;> norm_num, fun y hy ↦ ?_⟩,
    ?_⟩
  · have hle := hutil_le hy; rw [hux01]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith [hy 0]
  · rintro ⟨f, pi, hfit, hg⟩
    have hf0 : f 0 = 1 := by
      have hu := hfit.utility_eq; rw [hux01, (hnet_f f).2.2] at hu; exact hu.symm
    have hrg1 := hfit.reducedGain_nonpos (e := 0) (by norm_num [hf0, GN])
    have hrg2 := hfit.reducedGain_nonneg (e := 0) (by norm_num [hf0])
    have hs := hfit.sink_eq_one; have hg0 := hg 0
    simp only [GN, ↓reduceIte, one_mul, Fin.castSuccEmb_apply, Fin.castSucc_zero,
      Matrix.cons_val_zero] at hrg1 hrg2 hs hg0
    linarith

/-- KKT fitting-pair characterization of the Gale demand set for a generalized network utility
function. -/
theorem mem_galeDemandSet_networkUtility_iff
    {M V E : Type*} [Fintype M] [Finite V] [Fintype E] [DecidableEq V]
    (GN : GeneralizedNetwork M V E) {x q : M → ℝ} {b : ℝ}
    (hx : x ∈ nonnegOrthant M) (hb : 0 < b) (_hq : q ∈ galePriceDomain GN.utility) :
    x ∈ galeDemandSet GN.utility q b ↔ 0 < GN.utility x ∧ ∃ f pi, IsFittingPair GN x f pi ∧
          (∀ j, pi (GN.supplyVertex j) ≤ (q j / b) * GN.utility x) ∧
          (∀ j, 0 < x j → pi (GN.supplyVertex j) = (q j / b) * GN.utility x) := by
  let g : M → ℝ := fun j ↦ (q j / b) * GN.utility x
  have hdot (z) : g ⬝ᵥ (z - x) = (GN.utility x / b) * (q ⬝ᵥ z - q ⬝ᵥ x) := by
    simp only [g, dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  constructor
  · intro hx_dem
    rcases mem_galeDemandSet_iff.mp hx_dem with ⟨_, huy, hx_max⟩
    refine ⟨huy, (mem_orthantSupergrad_networkUtility_iff GN hx).mp
      (mem_orthantSupergrad_iff.mpr ⟨hx, fun z hz_nn ↦ ?_⟩)⟩
    let φ : ℝ → ℝ := fun t ↦ Real.log (GN.utility x + t * (GN.utility z - GN.utility x))
    have hbound (t) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : b * ((φ t - φ 0) / t) ≤ q ⬝ᵥ z - q ⬝ᵥ x := by
      let w : M → ℝ := (1 - t) • x + t • z
      have hconc : (1 - t) * GN.utility x + t * GN.utility z ≤ GN.utility w := by
        simpa only [smul_eq_mul] using
          GN.concaveOn_utility.2 hx hz_nn (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hlin : GN.utility x + t * (GN.utility z - GN.utility x) =
          (1 - t) * GN.utility x + t * GN.utility z := by ring
      have hpos : 0 < GN.utility x + t * (GN.utility z - GN.utility x) := by
        rw [hlin]
        linarith [mul_pos (sub_pos.mpr ht.2) huy, mul_nonneg ht.1.le (GN.utility_nonneg hz_nn)]
      have hobj := hx_max w (convex_nonnegOrthant M hx hz_nn (sub_nonneg.mpr ht.2.le) ht.1.le
        (sub_add_cancel 1 t)) (lt_of_lt_of_le hpos (hlin ▸ hconc))
      have hqw : q ⬝ᵥ w = q ⬝ᵥ x + t * (q ⬝ᵥ z - q ⬝ᵥ x) := by
        simp only [w, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      have hφ0 : φ 0 = Real.log (GN.utility x) := by simp [φ]
      rw [galeObj_def, galeObj_def, hqw] at hobj
      have hbφ := mul_le_mul_of_nonneg_left (Real.log_le_log hpos (hlin ▸ hconc)) hb.le
      rw [mul_div_assoc', div_le_iff₀ ht.1]; rw [hφ0] at *; linarith
    have hφ_deriv : HasDerivAt φ ((GN.utility x)⁻¹ * (GN.utility z - GN.utility x)) 0 := by
      change HasDerivAt (Real.log ∘ fun t : ℝ ↦ GN.utility x + t * (GN.utility z - GN.utility x))
        ((GN.utility x)⁻¹ * (GN.utility z - GN.utility x)) 0
      exact (by simpa using Real.hasDerivAt_log huy.ne' : HasDerivAt Real.log (GN.utility x)⁻¹
        (GN.utility x + 0 * (GN.utility z - GN.utility x))).comp 0
        (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          (GN.utility z - GN.utility x)).const_add (GN.utility x))
    have htend : Tendsto (fun t ↦ (φ t - φ 0) / t) (𝓝[>] (0 : ℝ))
        (𝓝 ((GN.utility z - GN.utility x) / GN.utility x)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
      have h2 : slope φ 0 = fun t ↦ (φ t - φ 0) / t := by ext t; simp [slope_def_field]
      rwa [h2, inv_mul_eq_div] at h1
    have hdir := le_of_tendsto (htend.const_mul b)
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hbound)
    have hmul := mul_le_mul_of_nonneg_left hdir (div_pos huy hb).le
    have hcancel : (GN.utility x / b) * (b * ((GN.utility z - GN.utility x) / GN.utility x)) =
        GN.utility z - GN.utility x := by field_simp [hb.ne', huy.ne']
    rw [hcancel] at hmul
    rw [hdot z]
    linarith only [hmul]
  · rintro ⟨huy, f, pi, hfit, hle, heq⟩
    have hg := (mem_orthantSupergrad_networkUtility_iff GN hx).mpr ⟨f, pi, hfit, hle, heq⟩
    refine mem_galeDemandSet_iff.mpr ⟨hx, huy, fun z hz_nn hz_pos ↦ ?_⟩
    have hdiv : GN.utility z / GN.utility x ≤ 1 + (q ⬝ᵥ z - q ⬝ᵥ x) / b := by
      rw [div_le_iff₀ huy]
      calc GN.utility z ≤ GN.utility x + g ⬝ᵥ (z - x) := hg.2 z hz_nn
        _ = (1 + (q ⬝ᵥ z - q ⬝ᵥ x) / b) * GN.utility x := by rw [hdot z]; ring
    have hlog : Real.log (GN.utility z / GN.utility x) ≤ (q ⬝ᵥ z - q ⬝ᵥ x) / b :=
      (Real.log_le_sub_one_of_pos (div_pos hz_pos huy)).trans (sub_le_iff_le_add'.mpr hdiv)
    rw [Real.log_div hz_pos.ne' huy.ne'] at hlog
    have hmul := (mul_le_mul_iff_right₀ hb).mpr hlog
    rw [mul_div_cancel₀ (q ⬝ᵥ z - q ⬝ᵥ x) hb.ne'] at hmul
    rw [galeObj_def, galeObj_def]
    linarith only [hmul]
end FittingPairsAndKKT

end Papers.arxiv_2402_09994
