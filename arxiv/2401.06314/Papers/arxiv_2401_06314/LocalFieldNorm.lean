module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aihua Fan, Shilei Fan, Yahia Mwanis, Yuefei
   Wang, "$p$-adic rational maps having empty Fatou set", arXiv:2401.06314,
   https://arxiv.org/abs/2401.06314. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.Uniformizer

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.RamificationIndex
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Local Field Spectral Norms, Ramification-Inertia Identities, and Uniformizers

This module sets up the canonical spectral normed-field structure `spectralNormedField`, the
extended $p$-adic absolute value `padicAbs` ($|\cdot|_p$), and the additive valuation
`padicLogValuation` ($v_p(x) = -\log_p |x|_p$, $v_p(0) = \infty$) on any finite algebraic
extension $K / \mathbb{Q}_p$. It proves $e \cdot f = [K : \mathbb{Q}_p]$ and $f = d / e$,
computes $|p|_p = p^{-1}$, $|\pi|_p = p^{-1/e}$ ($v_p(\pi) = 1/e$, with full `↔` characterizations
of uniformizers), $|K^\times|_p = p^{\mathbb{Z}/e}$, $v_p(K^\times) = \frac{1}{e}\mathbb{Z}$, and
$v_\pi(x) = e \cdot v_p(x) \in \mathbb{Z}$, and relates the maximal-ideal filtration
$\mathfrak{m}_K^k$ to norm balls.

## Main declarations

- `Papers.arxiv_2401_06314.finitePadicExtensionSelf`: explicit self-extension package for
  $\mathbb{Q}_p / \mathbb{Q}_p$.
- `Papers.arxiv_2401_06314.spectralNormedField`,
  `Papers.arxiv_2401_06314.spectralNormedField_isUltrametricDist`,
  `Papers.arxiv_2401_06314.spectralNormedField_topology_eq`: canonical spectral normed field on
  $K / \mathbb{Q}_p$ and compatibility with the local-field topology.
- `Papers.arxiv_2401_06314.padicAbs`, `Papers.arxiv_2401_06314.padicLogValuation`,
  `Papers.arxiv_2401_06314.normalizedPiValuation`: the extended $p$-adic absolute value
  $|\cdot|_p$, additive valuation $v_p$, and normalized valuation $v_\pi = e \cdot v_p$ on $K$.
- `Papers.arxiv_2401_06314.absoluteRamificationIndex_mul_inertiaDegree`,
  `Papers.arxiv_2401_06314.absoluteRamificationIndex_dvd_finrank`,
  `Papers.arxiv_2401_06314.inertiaDegree_eq_finrank_div_ramificationIndex`: $e \cdot f = d$,
  $e \mid d$, and $f = d / e$.
- `Papers.arxiv_2401_06314.padicAbs_natCast_prime`: $|p|_p = p^{-1}$ in $K$.
- `Papers.arxiv_2401_06314.padicAbs_uniformizer`,
  `Papers.arxiv_2401_06314.padicAbs_uniformizer_pos_lt_one`,
  `Papers.arxiv_2401_06314.padicAbs_irreducible`,
  `Papers.arxiv_2401_06314.isUniformizer_iff_padicAbs_eq`,
  `Papers.arxiv_2401_06314.isUniformizer_iff_neg_logb_padicAbs_eq`,
  `Papers.arxiv_2401_06314.isUniformizer_iff_padicLogValuation_eq`,
  `Papers.arxiv_2401_06314.padicLogValuation_eq_inv_ramificationIndex_iff`,
  `Papers.arxiv_2401_06314.range_padicAbs_units`,
  `Papers.arxiv_2401_06314.range_neg_logb_padicAbs_units`,
  `Papers.arxiv_2401_06314.range_padicLogValuation_units`,
  `Papers.arxiv_2401_06314.range_normalizedPiValuation_units`,
  `Papers.arxiv_2401_06314.ramificationIndex_mul_neg_logb_padicAbs_mem_range_intCast`:
  $|\pi|_p = p^{-1/e}$, $v_p(\pi) = 1/e$, $|K^\times|_p = p^{\mathbb{Z}/e}$,
  $v_p(K^\times) = \frac{1}{e}\mathbb{Z}$, and $v_\pi(K^\times) = \mathbb{Z}$.
- `Papers.arxiv_2401_06314.mem_maximalIdeal_pow_iff_padicAbs_le`,
  `Papers.arxiv_2401_06314.mem_maximalIdeal_pow_succ_iff_padicAbs_lt`,
  `Papers.arxiv_2401_06314.mem_maximalIdeal_pow_iff_padicAbs_le_of_isUniformizer`,
  `Papers.arxiv_2401_06314.mem_maximalIdeal_pow_succ_iff_padicAbs_lt_of_isUniformizer`:
  filtration equivalences.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.06314`), Section 1
(`main.tex:101`) and Section 2 (`\label{sec2}`, `main.tex:128-151`):
- Degree, ramification index, and inertia degree (`main.tex:101, 128-151`):
  `absoluteRamificationIndex_mul_inertiaDegree`, `absoluteRamificationIndex_dvd_finrank`,
  `inertiaDegree_eq_finrank_div_ramificationIndex`, `natCard_residueField_eq`.
- Extended $p$-adic absolute value, additive valuation $v_p$ and $v_\pi$, value group, and
  uniformizers (`main.tex:131-148`):
  `spectralNormedField`, `padicAbs`, `padicLogValuation`, `normalizedPiValuation`,
  `padicAbs_natCast_prime`, `padicAbs_irreducible`, `padicAbs_uniformizer`,
  `padicAbs_uniformizer_pos_lt_one`, `padicAbs_inv_uniformizer`,
  `isUniformizer_iff_padicAbs_eq`, `isUniformizer_iff_neg_logb_padicAbs_eq`,
  `isUniformizer_iff_padicLogValuation_eq`, `padicLogValuation_eq_inv_ramificationIndex_iff`,
  `exists_padicAbs_eq_uniformizer_zpow`, `range_padicAbs_units`,
  `range_neg_logb_padicAbs_units`, `range_padicLogValuation_units`,
  `range_normalizedPiValuation_units`,
  `ramificationIndex_mul_neg_logb_padicAbs_mem_range_intCast`,
  `mem_integerRing_iff_padicAbs_le_one`, `mem_maximalIdeal_iff_padicAbs_lt_one`,
  `mem_maximalIdeal_pow_iff_padicAbs_le`, `mem_maximalIdeal_pow_succ_iff_padicAbs_lt`,
  `mem_maximalIdeal_pow_iff_padicAbs_le_of_isUniformizer`,
  `mem_maximalIdeal_pow_succ_iff_padicAbs_lt_of_isUniformizer`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_06314

open IsLocalRing ValuativeRel IsNonarchimedeanLocalField

section PadicAbsSetup

/-- Canonical `TauCeti.FinitePadicExtension ℚ_[p] p` instance on $\mathbb{Q}_p$ itself, kept as
a named definition rather than a global instance to avoid `ofInstances`/`toAlgebra` loops. -/
@[instance_reducible]
noncomputable def finitePadicExtensionSelf (p : ℕ) [Fact p.Prime] :
    TauCeti.FinitePadicExtension ℚ_[p] p where
  algebra := Algebra.id ℚ_[p]
  toModuleFinite := Module.Finite.self ℚ_[p]
  toValuativeExtension := inferInstance

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]

/-- The canonical spectral normed-field structure on a finite algebraic extension
$K / \mathbb{Q}_p$, extending the $p$-adic norm on $\mathbb{Q}_p$. -/
@[implicit_reducible]
noncomputable def spectralNormedField : NormedField K :=
  have _instNontriv : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have _instAlg : Algebra.IsAlgebraic ℚ_[p] K := Algebra.IsAlgebraic.of_finite ℚ_[p] K
  TauCeti.algebraicExtensionNormedField ℚ_[p] K

/-- The spectral normed field `spectralNormedField p K` is ultrametric. -/
theorem spectralNormedField_isUltrametricDist :
    let _instNF := spectralNormedField p K
    IsUltrametricDist K := by
  have _instNontriv : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have _instAlg : Algebra.IsAlgebraic ℚ_[p] K := Algebra.IsAlgebraic.of_finite ℚ_[p] K
  exact TauCeti.algebraicExtensionNormedField_isUltrametricDist ℚ_[p] K

/-- The norm topology induced by `spectralNormedField p K` agrees with the local-field topology on
$K$. -/
theorem spectralNormedField_topology_eq :
    (spectralNormedField p K).toUniformSpace.toTopologicalSpace = ‹TopologicalSpace K› := by
  have _instNontriv : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have _instAlg : Algebra.IsAlgebraic ℚ_[p] K := Algebra.IsAlgebraic.of_finite ℚ_[p] K
  exact TauCeti.algebraicExtensionNormedFieldTopology_eq ℚ_[p] K

/-- The extended $p$-adic absolute value $|\cdot|_p$ on a finite extension $K / \mathbb{Q}_p$,
given by the spectral norm extending the canonical norm on $\mathbb{Q}_p$. -/
noncomputable def padicAbs (x : K) : ℝ :=
  @norm K (spectralNormedField p K).toNorm x

/-- Definitional unfolding of `padicAbs`. -/
lemma padicAbs_def (x : K) :
    padicAbs p K x = @norm K (spectralNormedField p K).toNorm x := rfl

/-- Additive $p$-adic valuation $v_p : K \to \mathbb{R} \cup \{\infty\}$ defined by
$v_p(0) = \infty$ (`⊤`) and $v_p(x) = -\log_p(|x|_p)$ for $x \ne 0$. -/
noncomputable def padicLogValuation (x : K) : WithTop ℝ := by
  classical
  exact if x = 0 then ⊤ else ↑(-Real.logb p (padicAbs p K x))

/-- Convention $v_p(0) = \infty$. -/
@[simp]
lemma padicLogValuation_zero : padicLogValuation p K 0 = ⊤ := by
  classical
  simp [padicLogValuation]

/-- Formula $v_p(x) = -\log_p(|x|_p)$ for $x \ne 0$. -/
lemma padicLogValuation_of_ne_zero {x : K} (hx : x ≠ 0) :
    padicLogValuation p K x = ↑(-Real.logb p (padicAbs p K x)) := by
  classical
  simp [padicLogValuation, hx]

/-- Normalized additive valuation $v_\pi : K \to \mathbb{R} \cup \{\infty\}$ defined by
$v_\pi(0) = \infty$ (`⊤`) and $v_\pi(x) = e \cdot (-\log_p |x|_p)$ for $x \ne 0$. -/
noncomputable def normalizedPiValuation (x : K) : WithTop ℝ := by
  classical
  exact if x = 0 then ⊤
    else ↑((TauCeti.absoluteRamificationIndex K p : ℝ) * (-Real.logb p (padicAbs p K x)))

/-- Convention $v_\pi(0) = \infty$. -/
@[simp]
lemma normalizedPiValuation_zero : normalizedPiValuation p K 0 = ⊤ := by
  classical
  simp [normalizedPiValuation]

/-- Formula $v_\pi(x) = e \cdot (-\log_p |x|_p)$ for $x \ne 0$. -/
lemma normalizedPiValuation_of_ne_zero {x : K} (hx : x ≠ 0) :
    normalizedPiValuation p K x =
      ↑((TauCeti.absoluteRamificationIndex K p : ℝ) * (-Real.logb p (padicAbs p K x))) := by
  classical
  simp [normalizedPiValuation, hx]

/-- Fundamental identity $e \cdot f = [K : \mathbb{Q}_p]$ relating the absolute ramification index,
inertia degree, and vector-space dimension of $K$ over $\mathbb{Q}_p$. -/
theorem absoluteRamificationIndex_mul_inertiaDegree :
    TauCeti.absoluteRamificationIndex K p * TauCeti.inertiaDegree ℚ_[p] K =
      Module.finrank ℚ_[p] K := by
  let _instSelf := finitePadicExtensionSelf p
  have he : TauCeti.absoluteRamificationIndex K p = TauCeti.ramificationIndex ℚ_[p] K := by
    rw [TauCeti.absoluteRamificationIndex_tower (K := ℚ_[p]) (p := p) K,
      TauCeti.absoluteRamificationIndex_padic, mul_one]
  rw [he, TauCeti.ramificationIndex_mul_inertiaDegree ℚ_[p] K]

/-- The absolute ramification index $e$ divides the extension degree $d = [K : \mathbb{Q}_p]$. -/
theorem absoluteRamificationIndex_dvd_finrank :
    TauCeti.absoluteRamificationIndex K p ∣ Module.finrank ℚ_[p] K :=
  ⟨TauCeti.inertiaDegree ℚ_[p] K, (absoluteRamificationIndex_mul_inertiaDegree p K).symm⟩

/-- The inertia degree $f$ equals $d / e = [K : \mathbb{Q}_p] / e(K / \mathbb{Q}_p)$. -/
theorem inertiaDegree_eq_finrank_div_ramificationIndex :
    TauCeti.inertiaDegree ℚ_[p] K =
      Module.finrank ℚ_[p] K / TauCeti.absoluteRamificationIndex K p := by
  rw [← absoluteRamificationIndex_mul_inertiaDegree p K,
    Nat.mul_div_right _ (TauCeti.absoluteRamificationIndex_pos K p)]

/-- The residue field of $K$ has cardinality $p^f$, where $f = f(K/\mathbb{Q}_p)$ is the inertia
degree. -/
theorem natCard_residueField_eq :
    Nat.card 𝓀[K] = p ^ TauCeti.inertiaDegree ℚ_[p] K := by
  rw [TauCeti.natCard_residueField ℚ_[p] K, Padic.natCard_residueField]

/-- In any finite extension $K / \mathbb{Q}_p$, the residue-field cardinality $p^f$ satisfies
$2 \le p^f$. -/
theorem two_le_prime_pow_inertiaDegree :
    2 ≤ p ^ TauCeti.inertiaDegree ℚ_[p] K := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hf : 1 ≤ TauCeti.inertiaDegree ℚ_[p] K := TauCeti.inertiaDegree_pos
  calc 2 ≤ p ^ 1 := by simpa using hp
    _ ≤ p ^ TauCeti.inertiaDegree ℚ_[p] K := Nat.pow_le_pow_right (by omega) hf

end PadicAbsSetup

section PadicAbsProperties

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]

@[simp]
theorem padicAbs_nonneg (x : K) : 0 ≤ padicAbs p K x := by
  let _instNF := spectralNormedField p K
  exact norm_nonneg x

@[simp]
theorem padicAbs_zero : padicAbs p K 0 = 0 := by
  let _instNF := spectralNormedField p K
  exact norm_zero

@[simp]
theorem padicAbs_one : padicAbs p K 1 = 1 := by
  let _instNF := spectralNormedField p K
  exact norm_one

@[simp]
theorem padicAbs_eq_zero_iff {x : K} : padicAbs p K x = 0 ↔ x = 0 := by
  let _instNF := spectralNormedField p K
  exact norm_eq_zero

theorem padicAbs_pos_iff {x : K} : 0 < padicAbs p K x ↔ x ≠ 0 := by
  let _instNF := spectralNormedField p K
  exact norm_pos_iff

@[simp]
theorem padicAbs_neg (x : K) : padicAbs p K (-x) = padicAbs p K x := by
  let _instNF := spectralNormedField p K
  exact norm_neg x

@[simp]
theorem padicAbs_mul (x y : K) :
    padicAbs p K (x * y) = padicAbs p K x * padicAbs p K y := by
  let _instNF := spectralNormedField p K
  exact norm_mul x y

@[simp]
theorem padicAbs_div (x y : K) :
    padicAbs p K (x / y) = padicAbs p K x / padicAbs p K y := by
  let _instNF := spectralNormedField p K
  exact norm_div x y

@[simp]
theorem padicAbs_inv (x : K) : padicAbs p K x⁻¹ = (padicAbs p K x)⁻¹ := by
  let _instNF := spectralNormedField p K
  exact norm_inv x

@[simp]
theorem padicAbs_pow (x : K) (n : ℕ) : padicAbs p K (x ^ n) = padicAbs p K x ^ n := by
  let _instNF := spectralNormedField p K
  exact norm_pow x n

/-- Ultrametric strong triangle inequality for `padicAbs`. -/
theorem padicAbs_add_le_max (x y : K) :
    padicAbs p K (x + y) ≤ max (padicAbs p K x) (padicAbs p K y) := by
  let _instNF := spectralNormedField p K
  have _instUltra := spectralNormedField_isUltrametricDist p K
  exact IsUltrametricDist.isNonarchimedean_norm x y

/-- Ultrametric strong triangle inequality for differences in `padicAbs`. -/
theorem padicAbs_sub_le_max (x y : K) :
    padicAbs p K (x - y) ≤ max (padicAbs p K x) (padicAbs p K y) := by
  rw [sub_eq_add_neg]
  exact (padicAbs_add_le_max (p := p) x (-y)).trans (by rw [padicAbs_neg])

/-- Ultrametric isosceles principle for addition: when $|x|_p \neq |y|_p$,
$|x + y|_p = \max(|x|_p, |y|_p)$. -/
theorem padicAbs_add_eq_max_of_ne {x y : K} (h : padicAbs p K x ≠ padicAbs p K y) :
    padicAbs p K (x + y) = max (padicAbs p K x) (padicAbs p K y) := by
  let _instNF := spectralNormedField p K
  have _instUltra := spectralNormedField_isUltrametricDist p K
  exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h

/-- Ultrametric isosceles principle for subtraction: when $|x|_p \neq |y|_p$,
$|x - y|_p = \max(|x|_p, |y|_p)$. -/
theorem padicAbs_sub_eq_max_of_ne {x y : K} (h : padicAbs p K x ≠ padicAbs p K y) :
    padicAbs p K (x - y) = max (padicAbs p K x) (padicAbs p K y) := by
  rw [sub_eq_add_neg]
  have hneg : padicAbs p K x ≠ padicAbs p K (-y) := by rwa [padicAbs_neg]
  rw [padicAbs_add_eq_max_of_ne (p := p) hneg, padicAbs_neg]

/-- When $|y|_p < |x|_p$, $|x + y|_p = |x|_p$. -/
theorem padicAbs_add_eq_left_of_lt {x y : K} (h : padicAbs p K y < padicAbs p K x) :
    padicAbs p K (x + y) = padicAbs p K x := by
  rw [padicAbs_add_eq_max_of_ne (p := p) h.ne', max_eq_left h.le]

/-- When $|y|_p < |x|_p$, $|x - y|_p = |x|_p$. -/
theorem padicAbs_sub_eq_left_of_lt {x y : K} (h : padicAbs p K y < padicAbs p K x) :
    padicAbs p K (x - y) = padicAbs p K x := by
  rw [padicAbs_sub_eq_max_of_ne (p := p) h.ne', max_eq_left h.le]

/-- Finite-sum ultrametric bound: if every summand satisfies $|f(i)|_p \le r$ (with $0 \le r$),
then $|\sum_{i \in s} f(i)|_p \le r$. -/
theorem padicAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → K) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ i ∈ s, padicAbs p K (f i) ≤ r) :
    padicAbs p K (∑ i ∈ s, f i) ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (padicAbs_add_le_max _ _).trans (max_le (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

/-- Order comparison between `padicAbs` and `ValuativeRel.valuation`. -/
theorem padicAbs_le_iff_valuation_le (x y : K) :
    padicAbs p K x ≤ padicAbs p K y ↔ valuation K x ≤ valuation K y := by
  have _instNontriv : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have _instAlg : Algebra.IsAlgebraic ℚ_[p] K := Algebra.IsAlgebraic.of_finite ℚ_[p] K
  rw [padicAbs_def, padicAbs_def, spectralNormedField, ← (valuation K).vle_iff_le]
  exact (TauCeti.vle_iff_algebraicExtensionNormedField_norm_le ℚ_[p] x y).symm

/-- Strict order comparison between `padicAbs` and `ValuativeRel.valuation`. -/
theorem padicAbs_lt_iff_valuation_lt (x y : K) :
    padicAbs p K x < padicAbs p K y ↔ valuation K x < valuation K y := by
  rw [← not_le, ← not_le, padicAbs_le_iff_valuation_le (p := p)]

/-- Equality of `padicAbs` agrees with equality of `ValuativeRel.valuation`. -/
theorem padicAbs_eq_iff_valuation_eq (x y : K) :
    padicAbs p K x = padicAbs p K y ↔ valuation K x = valuation K y := by
  simp only [le_antisymm_iff, padicAbs_le_iff_valuation_le (p := p)]

/-- Membership in $\mathcal{O}_K$ is equivalent to $|x|_p \le 1$. -/
theorem mem_integerRing_iff_padicAbs_le_one (x : K) :
    x ∈ 𝒪[K] ↔ padicAbs p K x ≤ 1 := by
  rw [Valuation.mem_integer_iff, ← map_one (valuation K),
    ← padicAbs_le_iff_valuation_le (p := p), padicAbs_one]

/-- Membership of $x \in \mathcal{O}_K$ in $\mathfrak{m}_K$ is equivalent to $|x|_p < 1$. -/
theorem mem_maximalIdeal_iff_padicAbs_lt_one (x : 𝒪[K]) :
    x ∈ 𝓂[K] ↔ padicAbs p K (x : K) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one, ← map_one (valuation K),
    ← padicAbs_lt_iff_valuation_lt (p := p), padicAbs_one]

/-- On $\mathbb{Q}_p$, `padicAbs` coincides with Mathlib's norm. -/
theorem padicAbs_padic_eq_norm (x : ℚ_[p]) :
    @padicAbs p _ ℚ_[p] _ _ _ _ (finitePadicExtensionSelf p) x = ‖x‖ := by
  let _instSelf := finitePadicExtensionSelf p
  have _instNontriv : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have _instAlg : Algebra.IsAlgebraic ℚ_[p] ℚ_[p] := Algebra.IsAlgebraic.of_finite ℚ_[p] ℚ_[p]
  have h1 : @norm ℚ_[p] (TauCeti.algebraicExtensionNormedField ℚ_[p] ℚ_[p]).toNorm
      (algebraMap ℚ_[p] ℚ_[p] x) = (TauCeti.normalizedAbsoluteValue ℚ_[p] x : ℝ) :=
    TauCeti.algebraicExtensionNormedField_norm_algebraMap (K := ℚ_[p]) (M := ℚ_[p]) x
  have h2 : ((TauCeti.normalizedAbsoluteValue ℚ_[p] x : ℚ≥0) : ℝ) = ‖x‖ := by
    exact_mod_cast (congrArg NNReal.toReal (Padic.normalizedAbsoluteValue_eq_nnnorm p x)).trans
      (coe_nnNorm x)
  rw [padicAbs_def, spectralNormedField]
  exact h1.trans h2

/-- In any finite extension $K / \mathbb{Q}_p$, the norm of $p$ is $|p|_p = p^{-1}$. -/
@[simp]
theorem padicAbs_natCast_prime :
    padicAbs p K (p : K) = (p : ℝ)⁻¹ := by
  have _instNontriv : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have _instAlg : Algebra.IsAlgebraic ℚ_[p] K := Algebra.IsAlgebraic.of_finite ℚ_[p] K
  have hcast : (p : K) = algebraMap ℚ_[p] K (p : ℚ_[p]) := by simp
  rw [padicAbs_def, spectralNormedField, hcast,
    TauCeti.algebraicExtensionNormedField_norm_algebraMap]
  have h2 : ((TauCeti.normalizedAbsoluteValue ℚ_[p] (p : ℚ_[p]) : ℚ≥0) : ℝ) =
      (p : ℝ)⁻¹ := by
    exact_mod_cast ((congrArg NNReal.toReal
      (Padic.normalizedAbsoluteValue_eq_nnnorm p (p : ℚ_[p]))).trans (coe_nnNorm _)).trans
      Padic.norm_p
  exact h2

/-- For an irreducible element $\pi \in \mathcal{O}_K$ (uniformizer), $|\pi|_p^e = p^{-1}$. -/
theorem padicAbs_irreducible_pow_ramificationIndex {π : 𝒪[K]} (hπ : Irreducible π) :
    padicAbs p K (π : K) ^ TauCeti.absoluteRamificationIndex K p = (p : ℝ)⁻¹ := by
  have hp_ne : (p : K) ≠ 0 := by
    have := TauCeti.FinitePadicExtension.charZero K p
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hval : valuation K (p : K) =
      valuation K ((π : K) ^ TauCeti.absoluteRamificationIndex K p) := by
    rw [map_pow, TauCeti.valuation_natCast_eq_pow hπ p hp_ne,
      TauCeti.absoluteRamificationIndex_eq_natCastValuation]
  rw [← padicAbs_pow, ← (padicAbs_eq_iff_valuation_eq (p := p) _ _).mpr hval,
    padicAbs_natCast_prime]

/-- For an irreducible element $\pi \in \mathcal{O}_K$, $0 < |\pi|_p < 1$. -/
theorem padicAbs_irreducible_pos_lt_one {π : 𝒪[K]} (hπ : Irreducible π) :
    0 < padicAbs p K (π : K) ∧ padicAbs p K (π : K) < 1 := by
  have hpos : 0 < padicAbs p K (π : K) :=
    (padicAbs_pos_iff (p := p)).mpr fun h ↦ hπ.ne_zero (Subtype.ext h)
  have hlt1 : padicAbs p K (π : K) < 1 := by
    rw [← mem_maximalIdeal_iff_padicAbs_lt_one (p := p)]
    exact hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π
  exact ⟨hpos, hlt1⟩

/-- For an irreducible element $\pi \in \mathcal{O}_K$, $|\pi|_p = p^{-1/e}$. -/
theorem padicAbs_irreducible {π : 𝒪[K]} (hπ : Irreducible π) :
    padicAbs p K (π : K) = (p : ℝ) ^ (-(1 : ℝ) / TauCeti.absoluteRamificationIndex K p) := by
  set e : ℕ := TauCeti.absoluteRamificationIndex K p
  have he_pos : 0 < e := TauCeti.absoluteRamificationIndex_pos K p
  have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hrhs_pow : ((p : ℝ) ^ (-(1 : ℝ) / e)) ^ e = (p : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, div_mul_cancel₀ _ he_ne,
      Real.rpow_neg_one]
  have hpow_eq : padicAbs p K (π : K) ^ e = ((p : ℝ) ^ (-(1 : ℝ) / e)) ^ e :=
    (padicAbs_irreducible_pow_ramificationIndex (p := p) hπ).trans hrhs_pow.symm
  exact (pow_left_inj₀ (padicAbs_nonneg _) (Real.rpow_nonneg hp_pos.le _) he_pos.ne').mp hpow_eq

/-- For a uniformizer $\pi \in K^\times$ in the sense of `TauCeti.IsUniformizer`,
$|\pi|_p = p^{-1/e}$. -/
theorem padicAbs_uniformizer {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) :
    padicAbs p K (π : K) = (p : ℝ) ^ (-(1 : ℝ) / TauCeti.absoluteRamificationIndex K p) := by
  obtain ⟨ϖ, hϖ, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible K π).mp hπ
  rw [← hϖπ]
  exact padicAbs_irreducible hϖ

/-- For any uniformizer $\pi \in K^\times$, $0 < |\pi|_p < 1$. -/
theorem padicAbs_uniformizer_pos_lt_one {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) :
    0 < padicAbs p K (π : K) ∧ padicAbs p K (π : K) < 1 := by
  obtain ⟨ϖ, hϖ, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible K π).mp hπ
  simpa only [hϖπ] using padicAbs_irreducible_pos_lt_one (p := p) hϖ

/-- For a uniformizer $\pi \in K^\times$, $|\pi^{-1}|_p = p^{1/e}$. -/
theorem padicAbs_inv_uniformizer {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) :
    padicAbs p K (π : K)⁻¹ = (p : ℝ) ^ ((1 : ℝ) / TauCeti.absoluteRamificationIndex K p) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [padicAbs_inv, padicAbs_uniformizer (p := p) hπ, ← Real.rpow_neg hp_pos.le, neg_div, neg_neg]

/-- An integer $x \in \mathcal{O}_K$ belongs to $\mathfrak{m}_K^k$ if and only if
$|x|_p \le |\pi|_p^k$ for a fixed irreducible $\pi \in \mathcal{O}_K$. -/
theorem mem_maximalIdeal_pow_iff_padicAbs_le {π x : 𝒪[K]} (hπ : Irreducible π) (k : ℕ) :
    x ∈ 𝓂[K] ^ k ↔ padicAbs p K (x : K) ≤ padicAbs p K (π : K) ^ k := by
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hπ_pos : 0 < padicAbs p K (π : K) := (padicAbs_irreducible_pos_lt_one (p := p) hπ).1
  constructor
  · rintro ⟨y, rfl⟩
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, padicAbs_mul, padicAbs_pow]
    exact mul_le_of_le_one_right (pow_nonneg hπ_pos.le k)
      ((mem_integerRing_iff_padicAbs_le_one (p := p) (y : K)).mp y.2)
  · intro hle
    have hdiv_mem : (x : K) / (π : K) ^ k ∈ 𝒪[K] := by
      rw [mem_integerRing_iff_padicAbs_le_one (p := p), padicAbs_div, padicAbs_pow]
      exact (div_le_one (pow_pos hπ_pos k)).mpr hle
    refine ⟨⟨(x : K) / (π : K) ^ k, hdiv_mem⟩, Subtype.ext ?_⟩
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    exact (mul_div_cancel₀ (x : K) (pow_ne_zero k ((padicAbs_pos_iff (p := p)).mp hπ_pos))).symm

private lemma padicAbs_coe_integerUnit_eq_one (u : 𝒪[K]ˣ) :
    padicAbs p K ((u : 𝒪[K]) : K) = 1 := by
  have h1 : padicAbs p K ((u : 𝒪[K]) : K) ≤ 1 :=
    (mem_integerRing_iff_padicAbs_le_one (p := p) _).mp (u : 𝒪[K]).2
  have h2 : padicAbs p K (((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) : K) ≤ 1 :=
    (mem_integerRing_iff_padicAbs_le_one (p := p) _).mp ((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]).2
  have hmul : padicAbs p K ((u : 𝒪[K]) : K) *
      padicAbs p K (((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) : K) = 1 := by
    rw [← padicAbs_mul, ← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one, padicAbs_one]
  nlinarith [padicAbs_nonneg (p := p) ((u : 𝒪[K]) : K),
    padicAbs_nonneg (p := p) (((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) : K)]

/-- Integer-power multiplicativity of `padicAbs`. -/
@[simp]
theorem padicAbs_zpow (x : K) (k : ℤ) : padicAbs p K (x ^ k) = padicAbs p K x ^ k := by
  let _instNF := spectralNormedField p K
  exact norm_zpow x k

/-- An integer $x \in \mathcal{O}_K$ belongs to $\mathfrak{m}_K^{k+1}$ if and only if
$|x|_p < |\pi|_p^k$ for a fixed irreducible $\pi \in \mathcal{O}_K$. -/
theorem mem_maximalIdeal_pow_succ_iff_padicAbs_lt {π x : 𝒪[K]} (hπ : Irreducible π) (k : ℕ) :
    x ∈ 𝓂[K] ^ (k + 1) ↔ padicAbs p K (x : K) < padicAbs p K (π : K) ^ k := by
  obtain ⟨hπ_pos, hπ_lt⟩ := padicAbs_irreducible_pos_lt_one (p := p) hπ
  constructor
  · intro hx
    have hle := (mem_maximalIdeal_pow_iff_padicAbs_le (p := p) hπ (k + 1)).mp hx
    exact hle.trans_lt (by rw [pow_succ]; exact mul_lt_of_lt_one_right (pow_pos hπ_pos k) hπ_lt)
  · intro hlt
    rw [mem_maximalIdeal_pow_iff_padicAbs_le (p := p) hπ (k + 1)]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · obtain ⟨j, u, rfl⟩ := _root_.IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
      have hx_eq : padicAbs p K (((u : 𝒪[K]) * π ^ j : 𝒪[K]) : K) =
          padicAbs p K (π : K) ^ j := by
        rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, padicAbs_mul, padicAbs_pow,
          padicAbs_coe_integerUnit_eq_one u, one_mul]
      rw [hx_eq] at hlt ⊢
      have hkj : k < j := (pow_lt_pow_iff_right_of_lt_one₀ hπ_pos hπ_lt).mp hlt
      exact pow_le_pow_of_le_one hπ_pos.le hπ_lt.le hkj

/-- Uniformizer-unit version of `mem_maximalIdeal_pow_succ_iff_padicAbs_lt`. -/
theorem mem_maximalIdeal_pow_succ_iff_padicAbs_lt_of_isUniformizer {π : Kˣ}
    (hπ : TauCeti.IsUniformizer K π) (x : 𝒪[K]) (k : ℕ) :
    x ∈ 𝓂[K] ^ (k + 1) ↔ padicAbs p K (x : K) < padicAbs p K (π : K) ^ k := by
  obtain ⟨ϖ, hϖ, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible K π).mp hπ
  simpa [hϖπ] using mem_maximalIdeal_pow_succ_iff_padicAbs_lt (p := p) hϖ k

/-- Uniformizer-unit version of `mem_maximalIdeal_pow_iff_padicAbs_le`. -/
theorem mem_maximalIdeal_pow_iff_padicAbs_le_of_isUniformizer {π : Kˣ}
    (hπ : TauCeti.IsUniformizer K π) (x : 𝒪[K]) (k : ℕ) :
    x ∈ 𝓂[K] ^ k ↔ padicAbs p K (x : K) ≤ padicAbs p K (π : K) ^ k := by
  obtain ⟨ϖ, hϖ, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible K π).mp hπ
  simpa [hϖπ] using mem_maximalIdeal_pow_iff_padicAbs_le (p := p) hϖ k

/-- A unit $\pi \in K^\times$ is a uniformizer of $K$ if and only if
$|\pi|_p = p^{-1/e}$ (equivalently $v_p(\pi) = 1/e$). -/
theorem isUniformizer_iff_padicAbs_eq {π : Kˣ} :
    TauCeti.IsUniformizer K π ↔
      padicAbs p K (π : K) = (p : ℝ) ^ (-(1 : ℝ) / TauCeti.absoluteRamificationIndex K p) := by
  refine ⟨padicAbs_uniformizer (p := p), fun h_abs ↦ ?_⟩
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hϖ_abs : padicAbs p K (ϖ : K) =
      (p : ℝ) ^ (-(1 : ℝ) / TauCeti.absoluteRamificationIndex K p) :=
    padicAbs_irreducible (p := p) hϖ
  have hval_eq : valuation K (π : K) = valuation K (ϖ : K) :=
    (padicAbs_eq_iff_valuation_eq (p := p) (π : K) (ϖ : K)).mp (h_abs.trans hϖ_abs.symm)
  have hπ_mem : (π : K) ∈ 𝒪[K] := by
    rw [Valuation.mem_integer_iff, hval_eq, ← Valuation.mem_integer_iff]
    exact ϖ.2
  exact (TauCeti.isUniformizer_iff_exists_irreducible K π).mpr
    ⟨⟨(π : K), hπ_mem⟩, TauCeti.irreducible_of_valuation_eq hϖ hval_eq, rfl⟩

/-- The image of $K^\times$ under $|\cdot|_p$ equals $p^{\mathbb{Z}/e} = \{p^{k/e} \mid k \in
\mathbb{Z}\}$. -/
theorem range_padicAbs_units :
    Set.range (fun u : Kˣ ↦ padicAbs p K (u : K)) =
      Set.range (fun k : ℤ ↦
        (p : ℝ) ^ ((k : ℝ) / TauCeti.absoluteRamificationIndex K p)) := by
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hϖ_ne : (ϖ : K) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
  let π₀ : Kˣ := Units.mk0 (ϖ : K) hϖ_ne
  have hϖ_abs : padicAbs p K (ϖ : K) =
      (p : ℝ) ^ (-(1 : ℝ) / TauCeti.absoluteRamificationIndex K p) :=
    padicAbs_irreducible (p := p) hϖ
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpow_z : ∀ k : ℤ,
      padicAbs p K ((π₀ ^ (-k) : Kˣ) : K) =
        (p : ℝ) ^ ((k : ℝ) / TauCeti.absoluteRamificationIndex K p) := fun k ↦ by
    rw [Units.val_zpow_eq_zpow_val, padicAbs_zpow, show (π₀ : K) = (ϖ : K) from rfl, hϖ_abs,
      ← Real.rpow_intCast, ← Real.rpow_mul hp_pos.le]
    congr 1
    push_cast
    ring
  ext r
  simp only [Set.mem_range]
  constructor
  · rintro ⟨u, rfl⟩
    by_cases hu_mem : (u : K) ∈ 𝒪[K]
    · have hu0 : (⟨(u : K), hu_mem⟩ : 𝒪[K]) ≠ 0 := fun h ↦ u.ne_zero (congrArg Subtype.val h)
      obtain ⟨j, v, hjv⟩ := _root_.IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hu0 hϖ
      refine ⟨-(j : ℤ), ?_⟩
      have hcoe := congrArg (Subtype.val : 𝒪[K] → K) hjv
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow] at hcoe
      rw [hcoe, padicAbs_mul, padicAbs_pow, padicAbs_coe_integerUnit_eq_one v, one_mul, hϖ_abs,
        ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      congr 1
      push_cast
      ring
    · have hinv_mem : ((u⁻¹ : Kˣ) : K) ∈ 𝒪[K] := by
        rw [mem_integerRing_iff_padicAbs_le_one (p := p)] at hu_mem ⊢
        have hgt : 1 < padicAbs p K (u : K) := lt_of_not_ge hu_mem
        rw [Units.val_inv_eq_inv_val, padicAbs_inv]
        exact inv_le_one_of_one_le₀ hgt.le
      have hu0 : (⟨((u⁻¹ : Kˣ) : K), hinv_mem⟩ : 𝒪[K]) ≠ 0 :=
        fun h ↦ (u⁻¹).ne_zero (congrArg Subtype.val h)
      obtain ⟨j, v, hjv⟩ := _root_.IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hu0 hϖ
      refine ⟨(j : ℤ), ?_⟩
      have hcoe := congrArg (Subtype.val : 𝒪[K] → K) hjv
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, Units.val_inv_eq_inv_val] at hcoe
      have hinv_abs : (padicAbs p K (u : K))⁻¹ = padicAbs p K (ϖ : K) ^ j := by
        rw [← padicAbs_inv, hcoe, padicAbs_mul, padicAbs_pow, padicAbs_coe_integerUnit_eq_one v,
          one_mul]
      have hu_abs : padicAbs p K (u : K) = (padicAbs p K (ϖ : K) ^ j)⁻¹ :=
        inv_eq_iff_eq_inv.mp hinv_abs
      rw [hu_abs, hϖ_abs, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_neg hp_pos.le]
      congr 1
      push_cast
      ring
  · rintro ⟨k, rfl⟩
    exact ⟨π₀ ^ (-k), hpow_z k⟩

/-- Every nonzero element $x \in K$ has $p$-adic absolute value $|\pi|_p^{i_0}$ for some
$i_0 \in \mathbb{Z}$, where $\pi \in K^\times$ is any uniformizer. -/
theorem exists_padicAbs_eq_uniformizer_zpow {π : Kˣ} (hπ : TauCeti.IsUniformizer K π)
    {x : K} (hx : x ≠ 0) :
    ∃ i₀ : ℤ, padicAbs p K x = padicAbs p K (π : K) ^ i₀ := by
  have hmem : padicAbs p K ((Units.mk0 x hx : Kˣ) : K) ∈
      Set.range (fun u : Kˣ ↦ padicAbs p K (u : K)) := ⟨Units.mk0 x hx, rfl⟩
  rw [range_padicAbs_units (p := p) (K := K)] at hmem
  obtain ⟨k, hk⟩ := hmem
  change (p : ℝ) ^ ((k : ℝ) / TauCeti.absoluteRamificationIndex K p) = padicAbs p K x at hk
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine ⟨-k, ?_⟩
  rw [← hk, padicAbs_uniformizer (p := p) hπ, ← Real.rpow_intCast, ← Real.rpow_mul hp_pos.le]
  congr 1
  push_cast
  ring

/-- The additive valuation image $v_p(K^\times) = \{-\log_p |u|_p \mid u \in K^\times\}$ equals
$\frac{1}{e}\mathbb{Z} = \{k / e \mid k \in \mathbb{Z}\}$. -/
theorem range_neg_logb_padicAbs_units :
    Set.range (fun u : Kˣ ↦ -Real.logb p (padicAbs p K (u : K))) =
      Set.range (fun k : ℤ ↦ (k : ℝ) / TauCeti.absoluteRamificationIndex K p) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ne1 : (p : ℝ) ≠ 1 := Nat.cast_ne_one.mpr (Fact.out : p.Prime).ne_one
  ext v
  simp only [Set.mem_range]
  constructor
  · rintro ⟨u, rfl⟩
    have hmem : padicAbs p K (u : K) ∈ Set.range (fun w : Kˣ ↦ padicAbs p K (w : K)) := ⟨u, rfl⟩
    rw [range_padicAbs_units (p := p) (K := K)] at hmem
    obtain ⟨k, hk⟩ := hmem
    refine ⟨-k, ?_⟩
    rw [← hk, Real.logb_rpow hp_pos hp_ne1]
    push_cast
    ring
  · rintro ⟨k, rfl⟩
    have hmem : (p : ℝ) ^ ((-(k : ℝ)) / TauCeti.absoluteRamificationIndex K p) ∈
        Set.range (fun u : Kˣ ↦ padicAbs p K (u : K)) := by
      rw [range_padicAbs_units (p := p) (K := K)]
      exact ⟨-k, by push_cast; rfl⟩
    obtain ⟨u, hu⟩ := hmem
    dsimp only at hu
    refine ⟨u, ?_⟩
    rw [hu, Real.logb_rpow hp_pos hp_ne1]
    ring

/-- A unit $\pi \in K^\times$ is a uniformizer of $K$ if and only if
$-\log_p(|\pi|_p) = 1 / e$. -/
theorem isUniformizer_iff_neg_logb_padicAbs_eq {π : Kˣ} :
    TauCeti.IsUniformizer K π ↔
      -Real.logb p (padicAbs p K (π : K)) =
        (1 : ℝ) / TauCeti.absoluteRamificationIndex K p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hπ_pos : 0 < padicAbs p K (π : K) := (padicAbs_pos_iff (p := p)).mpr π.ne_zero
  rw [isUniformizer_iff_padicAbs_eq (p := p)]
  constructor
  · intro h
    rw [h, Real.logb_rpow hp_pos hp_gt1.ne']
    ring
  · intro h
    have hlog : Real.logb p (padicAbs p K (π : K)) =
        -(1 : ℝ) / TauCeti.absoluteRamificationIndex K p := by linear_combination -h
    rw [← hlog, Real.rpow_logb hp_pos hp_gt1.ne' hπ_pos]

/-- Normalized $\pi$-valuation integrality: for every $u \in K^\times$,
$v_\pi(u) := e \cdot (-\log_p |u|_p)$ lies in $\mathbb{Z}$. -/
theorem ramificationIndex_mul_neg_logb_padicAbs_mem_range_intCast (u : Kˣ) :
    (TauCeti.absoluteRamificationIndex K p : ℝ) * (-Real.logb p (padicAbs p K (u : K))) ∈
      Set.range (Int.cast : ℤ → ℝ) := by
  have hmem : -Real.logb p (padicAbs p K (u : K)) ∈
      Set.range (fun w : Kˣ ↦ -Real.logb p (padicAbs p K (w : K))) := ⟨u, rfl⟩
  rw [range_neg_logb_padicAbs_units (p := p) (K := K)] at hmem
  obtain ⟨k, hk⟩ := hmem
  have he_ne : (TauCeti.absoluteRamificationIndex K p : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.absoluteRamificationIndex_pos K p).ne'
  refine ⟨k, ?_⟩
  rw [← hk, mul_div_cancel₀ _ he_ne]

/-- A unit $\pi \in K^\times$ is a uniformizer of $K$ if and only if
$v_p(\pi) = 1 / e$ (`padicLogValuation p K π = ↑(1 / e)`). -/
theorem isUniformizer_iff_padicLogValuation_eq {π : Kˣ} :
    TauCeti.IsUniformizer K π ↔
      padicLogValuation p K (π : K) =
        (((1 : ℝ) / TauCeti.absoluteRamificationIndex K p : ℝ) : WithTop ℝ) := by
  rw [padicLogValuation_of_ne_zero p K π.ne_zero, WithTop.coe_eq_coe,
    isUniformizer_iff_neg_logb_padicAbs_eq (p := p)]

/-- An element $\pi \in K$ satisfies $v_p(\pi) = 1 / e$ (`padicLogValuation p K π = ↑(1 / e)`) if
and only if $\pi$ is a uniformizer unit of $K$. -/
theorem padicLogValuation_eq_inv_ramificationIndex_iff {π : K} :
    padicLogValuation p K π =
      (((1 : ℝ) / TauCeti.absoluteRamificationIndex K p : ℝ) : WithTop ℝ) ↔
      ∃ u : Kˣ, (u : K) = π ∧ TauCeti.IsUniformizer K u := by
  by_cases h0 : π = 0
  · subst h0
    simp only [padicLogValuation_zero, WithTop.top_ne_coe, false_iff]
    rintro ⟨u, hu, _⟩
    exact u.ne_zero hu
  · refine ⟨fun h ↦ ⟨Units.mk0 π h0, rfl, ?_⟩, ?_⟩
    · exact (isUniformizer_iff_padicLogValuation_eq (p := p)).mpr h
    · rintro ⟨u, rfl, hu⟩
      exact (isUniformizer_iff_padicLogValuation_eq (p := p)).mp hu

/-- The additive valuation image $v_p(K^\times)$ in `WithTop ℝ` equals
$\frac{1}{e}\mathbb{Z}$. -/
theorem range_padicLogValuation_units :
    Set.range (fun u : Kˣ ↦ padicLogValuation p K (u : K)) =
      Set.range (fun k : ℤ ↦
        (((k : ℝ) / TauCeti.absoluteRamificationIndex K p : ℝ) : WithTop ℝ)) := by
  ext z
  simp only [Set.mem_range]
  constructor
  · rintro ⟨u, rfl⟩
    rw [padicLogValuation_of_ne_zero p K u.ne_zero]
    have hmem : -Real.logb p (padicAbs p K (u : K)) ∈
        Set.range (fun w : Kˣ ↦ -Real.logb p (padicAbs p K (w : K))) := ⟨u, rfl⟩
    rw [range_neg_logb_padicAbs_units (p := p) (K := K)] at hmem
    obtain ⟨k, hk⟩ := hmem
    exact ⟨k, congrArg WithTop.some hk⟩
  · rintro ⟨k, rfl⟩
    have hmem : (k : ℝ) / TauCeti.absoluteRamificationIndex K p ∈
        Set.range (fun u : Kˣ ↦ -Real.logb p (padicAbs p K (u : K))) := by
      rw [range_neg_logb_padicAbs_units (p := p) (K := K)]
      exact ⟨k, rfl⟩
    obtain ⟨u, hu⟩ := hmem
    dsimp only at hu
    refine ⟨u, ?_⟩
    rw [padicLogValuation_of_ne_zero p K u.ne_zero, hu]

/-- The normalized valuation image $v_\pi(K^\times)$ in `WithTop ℝ` equals $\mathbb{Z}$. -/
theorem range_normalizedPiValuation_units :
    Set.range (fun u : Kˣ ↦ normalizedPiValuation p K (u : K)) =
      Set.range (fun k : ℤ ↦ ((k : ℝ) : WithTop ℝ)) := by
  ext z
  simp only [Set.mem_range]
  have he_ne : (TauCeti.absoluteRamificationIndex K p : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.absoluteRamificationIndex_pos K p).ne'
  constructor
  · rintro ⟨u, rfl⟩
    rw [normalizedPiValuation_of_ne_zero p K u.ne_zero]
    obtain ⟨k, hk⟩ := ramificationIndex_mul_neg_logb_padicAbs_mem_range_intCast (p := p) u
    exact ⟨k, congrArg WithTop.some hk⟩
  · rintro ⟨k, rfl⟩
    have hmem : (k : ℝ) / TauCeti.absoluteRamificationIndex K p ∈
        Set.range (fun u : Kˣ ↦ -Real.logb p (padicAbs p K (u : K))) := by
      rw [range_neg_logb_padicAbs_units (p := p) (K := K)]
      exact ⟨k, rfl⟩
    obtain ⟨u, hu⟩ := hmem
    dsimp only at hu
    refine ⟨u, ?_⟩
    rw [normalizedPiValuation_of_ne_zero p K u.ne_zero, hu, mul_div_cancel₀ _ he_ne]

end PadicAbsProperties

end Papers.arxiv_2401_06314
