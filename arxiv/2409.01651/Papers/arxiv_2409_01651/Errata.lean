module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Real.RealDessin.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.ComputeDegree

/-!
# Counterexamples for Source Statement Discrepancies

Self-contained genuine-carrier counterexamples documenting statement discrepancies in the compiled
source `arXiv:2409.01651v1` (`trinomial_t-nomial.tex`), proved under standard Lean axioms:

1. **Identically-vanishing two-term equations and constant ratio $\phi_{\bm{p}} \equiv 1$**:
   Without excluding $x^\alpha (1 - x)^\beta P(x) \equiv Q(x)$ on $]0, 1[$, both the degree-zero
   witness $(P, Q, \alpha, \beta) = (1, 1, 0, 0)$ and the coprime positive-degree witness
   $(P, Q, \alpha, \beta) = (1, X - X^2, 1, 1)$ have solution set equal to all of $]0, 1[$, whose
   cardinality exceeds $\deg P + \deg Q + 2$. Likewise, at $r = s = 0$, the parameter tuple
   $\bm{p} = (1, 1, 0, 0) \in M_{0, 0}$ gives $\phi_{\bm{p}}(x) \equiv 1$ on $]0, 1[$, whereas
   Rolle's theorem forces $\{x \in ]0, 1[ \mid \phi_{\bm{q}}(x) - 1 = 0\}$ to have at most $2$
   elements for every rational tuple $\bm{q} = (a_0, b_0, \alpha, \beta) \in \mathbb{Q}^4 \cap
   M_{0, 0}$ whose exponents $\alpha, \beta$ have odd numerators and odd denominators.

2. **Disconnectedness of $\Gamma = \varphi^{-1}(\mathbb{RP}^1)$ for non-real poles**:
   For $P(X) = 100(X^2 + 1) + (1 - X)$, $Q(X) = 100(X^2 + 1)$, $A(X) = X(1 - X)P(X)$, and
   $B(X) = Q(X)$ (coprime in $\mathbb{R}[X]$ and of the odd-exponent form
   $X^a(1 - X)^b P(X)^m / Q(X)^m$ with $a = b = m = 1$), the projective extension
   $\widehat{\varphi} : \mathbb{CP}^1 \to \mathbb{CP}^1$ maps the circle
   $\{|z - i| = 1 / 5\}$ strictly into the open upper half-plane
   ($\mathrm{Im}(A(z) / B(z)) \ge 149 / 750 > 0$). Consequently, the circle separates the pole
   $i \in \Gamma$ from $\mathbb{RP}^1 \subseteq \Gamma$, so $\Gamma$ is disconnected and the
   connected component of $\mathbb{CP}^1 \setminus \Gamma$ containing $\{|z - i| = 1 / 5\}$ has
   disconnected complement in $\mathbb{CP}^1$.

## Main declarations

* Two-term equation and constant-ratio counterexamples:
  `twoTermZeroSet`, `twoTermZeroSet_one_one_zero_zero`, `degenerate_twoTerm_counterexample`,
  `posDegPolyP`, `posDegPolyQ`, `isCoprime_posDegPolyP_posDegPolyQ`, `twoTermZeroSet_posDeg`,
  `posDeg_twoTerm_counterexample`, `phiOneSet`, `HasOddNumDen`,
  `hasOddNumDen_iff_odd_num_odd_den`, `phiOneSet_const_one`, `finite_phiOneSet_const_of_ne_zero`,
  `analytic_to_rational_deg_zero_counterexample`, `not_exists_odd_rational_phiOneSet_ge`
* Disconnected real-preimage locus counterexample:
  `disconnectedDessinP`, `disconnectedDessinQ`, `disconnectedDessinA`, `disconnectedDessinB`,
  `isCoprime_disconnectedDessinP_Q`, `isCoprime_disconnectedDessinA_B`, `disconnectedDessinProj`,
  `continuous_disconnectedDessinProj`, `conjProj_disconnectedDessinProj`,
  `disconnectedDessinSet`, `realProjLine_subset_disconnectedDessinSet`,
  `coe_I_mem_disconnectedDessinSet`, `upperSeparatingCircle`,
  `disjoint_upperSeparatingCircle_disconnectedDessinSet`,
  `not_isPreconnected_disconnectedDessinSet`, `not_isConnected_disconnectedDessinSet`,
  `connectedComponentIn_I_ne_infty_disconnectedDessinSet`, `annularComplementComponent`,
  `upperSeparatingCircle_subset_annularComplementComponent`,
  `not_isPreconnected_compl_annularComplementComponent`,
  `not_isConnected_compl_annularComplementComponent`,
  `connectedComponentIn_compl_annularComplementComponent_ne`

## Source correspondence

* `trinomial_t-nomial.tex` (`arXiv:2409.01651v1`):
  - `\label{Main.Th}` (lines 191–194) -> `degenerate_twoTerm_counterexample`,
    `posDeg_twoTerm_counterexample`
  - `\label{prp:analytic_to_rational}` (lines 427–439) ->
    `analytic_to_rational_deg_zero_counterexample`, `not_exists_odd_rational_phiOneSet_ge`
  - `\label{sec:dessins}` (lines 297–302, 328) ->
    `not_isConnected_disconnectedDessinSet`,
    `not_isConnected_compl_annularComplementComponent`

## Formalization Notes

* `\label{Main.Th}` (`trinomial_t-nomial.tex:191–194`) and `\label{prp:analytic_to_rational}`
  (`trinomial_t-nomial.tex:433–439`) omit the non-degeneracy hypothesis
  $x^\alpha (1 - x)^\beta P(x) \not\equiv Q(x)$ (equivalently $\phi_{\bm{p}} \not\equiv 1$) on
  $]0, 1[$.
* `\label{sec:dessins}` (`trinomial_t-nomial.tex:301–302, 328`) treats $\Gamma =
  \varphi^{-1}(\mathbb{RP}^1)$ for arbitrary coprime $A, B \in \mathbb{R}[X]$ as a connected graph
  whose complement components in $\mathbb{CP}^1$ are topological open disks; when $B$ has complex
  conjugate non-real roots with small perturbation, $\Gamma$ can acquire isolated oval components
  around non-real poles and annular complement components.
-/

public section

open Filter Set Topology
open scoped ComplexConjugate OnePoint Polynomial

namespace Papers.arxiv_2409_01651

/-! ### Uniform finite-subset constructor on $]0, 1[$ -/

private noncomputable def iooSampleMap (n : ℕ) (k : Fin n) : ℝ :=
  ((k.1 : ℝ) + 1) / ((n : ℝ) + 1)

private lemma iooSampleMap_injective (n : ℕ) : Function.Injective (iooSampleMap n) := by
  intro i j hij
  have hden : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hval : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 :=
    (div_left_inj₀ hden).mp hij
  have hnat : i.1 = j.1 := by exact_mod_cast add_right_cancel hval
  exact Fin.ext hnat

private lemma iooSampleMap_mem_Ioo (n : ℕ) (k : Fin n) :
    iooSampleMap n k ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr ?_⟩
  exact_mod_cast Nat.add_lt_add_right k.2 1

private noncomputable def iooSampleFinset (n : ℕ) : Finset ℝ :=
  Finset.univ.image (iooSampleMap n)

private lemma card_iooSampleFinset (n : ℕ) : (iooSampleFinset n).card = n := by
  rw [iooSampleFinset, Finset.card_image_of_injective _ (iooSampleMap_injective n),
    Finset.card_fin]

private lemma coe_iooSampleFinset_subset_Ioo (n : ℕ) :
    (iooSampleFinset n : Set ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro x hx
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨k, -, rfl⟩
  exact iooSampleMap_mem_Ioo n k

/-! ### Counterexample 1A: Identically-vanishing two-term equations on $]0, 1[$ -/

/-- Solution set in $]0, 1[$ of the two-term equation $x^\alpha (1 - x)^\beta P(x) - Q(x) = 0$. -/
def twoTermZeroSet (P Q : ℝ[X]) (α β : ℝ) : Set ℝ :=
  {x ∈ Set.Ioo (0 : ℝ) 1 | x ^ α * (1 - x) ^ β * P.eval x - Q.eval x = 0}

lemma twoTermZeroSet_def (P Q : ℝ[X]) (α β : ℝ) :
    twoTermZeroSet P Q α β =
      {x ∈ Set.Ioo (0 : ℝ) 1 | x ^ α * (1 - x) ^ β * P.eval x - Q.eval x = 0} := (rfl)

@[simp, grind =] lemma mem_twoTermZeroSet_iff (P Q : ℝ[X]) (α β x : ℝ) :
    x ∈ twoTermZeroSet P Q α β ↔
      x ∈ Set.Ioo (0 : ℝ) 1 ∧ x ^ α * (1 - x) ^ β * P.eval x - Q.eval x = 0 := Iff.rfl

/-- For $(P, Q, \alpha, \beta) = (1, 1, 0, 0)$, the solution set in $]0, 1[$ is all of $]0, 1[$. -/
theorem twoTermZeroSet_one_one_zero_zero :
    twoTermZeroSet 1 1 0 0 = Set.Ioo (0 : ℝ) 1 := by
  ext x
  simp [twoTermZeroSet_def]

/-- Degree-zero witness $(P, Q, \alpha, \beta) = (1, 1, 0, 0)$ showing that without a
non-identically-zero hypothesis, $x^\alpha (1 - x)^\beta P(x) - Q(x) = 0$ has infinitely many
solutions in $]0, 1[$ and admits a finite subset of $\deg P + \deg Q + 3 = 3$ solutions. -/
theorem degenerate_twoTerm_counterexample :
    (1 : ℝ[X]) ≠ 0 ∧ (1 : ℝ[X]).natDegree = 0 ∧
      (twoTermZeroSet 1 1 0 0).Infinite ∧
      (twoTermZeroSet 1 1 0 0).encard = ⊤ ∧
      (((1 : ℝ[X]).natDegree + (1 : ℝ[X]).natDegree + 2 : ℕ) : ℕ∞) <
        (twoTermZeroSet 1 1 0 0).encard ∧
      ∃ S : Finset ℝ, (S : Set ℝ) ⊆ twoTermZeroSet 1 1 0 0 ∧
        S.card = (1 : ℝ[X]).natDegree + (1 : ℝ[X]).natDegree + 3 := by
  have hinf : (twoTermZeroSet 1 1 0 0).Infinite := by
    rw [twoTermZeroSet_one_one_zero_zero]
    exact Set.Ioo_infinite zero_lt_one
  have henc : (twoTermZeroSet 1 1 0 0).encard = ⊤ := hinf.encard_eq
  refine ⟨one_ne_zero, Polynomial.natDegree_one, hinf, henc, ?_, ⟨iooSampleFinset 3, ?_, ?_⟩⟩
  · rw [henc]
    exact ENat.natCast_lt_top _
  · rw [twoTermZeroSet_one_one_zero_zero]
    exact coe_iooSampleFinset_subset_Ioo 3
  · simp [card_iooSampleFinset]

/-- First polynomial $P(X) = 1$ in the coprime positive-degree two-term counterexample. -/
noncomputable def posDegPolyP : ℝ[X] := 1

lemma posDegPolyP_def : posDegPolyP = (1 : ℝ[X]) := (rfl)

@[simp, grind =] lemma eval_posDegPolyP (x : ℝ) : posDegPolyP.eval x = 1 := by
  simp [posDegPolyP_def]

@[simp] lemma natDegree_posDegPolyP : posDegPolyP.natDegree = 0 := by
  simp [posDegPolyP_def]

/-- The polynomial `posDegPolyP` is nonzero. -/
theorem posDegPolyP_ne_zero : posDegPolyP ≠ 0 := by
  rw [posDegPolyP_def]
  exact one_ne_zero

/-- Second polynomial $Q(X) = X - X^2$ in the coprime positive-degree two-term counterexample. -/
noncomputable def posDegPolyQ : ℝ[X] := Polynomial.X - Polynomial.X ^ 2

lemma posDegPolyQ_def : posDegPolyQ = Polynomial.X - Polynomial.X ^ 2 := (rfl)

@[simp, grind =] lemma eval_posDegPolyQ (x : ℝ) : posDegPolyQ.eval x = x - x ^ 2 := by
  simp [posDegPolyQ_def]

@[simp] lemma natDegree_posDegPolyQ : posDegPolyQ.natDegree = 2 := by
  rw [posDegPolyQ_def]
  compute_degree!

/-- The polynomial `posDegPolyQ` is nonzero. -/
theorem posDegPolyQ_ne_zero : posDegPolyQ ≠ 0 := by
  intro h0
  have hev := congr_arg (Polynomial.eval (1 / 2 : ℝ)) h0
  rw [eval_posDegPolyQ, Polynomial.eval_zero] at hev
  norm_num at hev

/-- The polynomials `posDegPolyP` and `posDegPolyQ` are coprime in $\mathbb{R}[X]$. -/
theorem isCoprime_posDegPolyP_posDegPolyQ : IsCoprime posDegPolyP posDegPolyQ := by
  rw [posDegPolyP_def]
  exact isCoprime_one_left

/-- For $P = 1$, $Q = X - X^2$, and $\alpha = \beta = 1$, every point of $]0, 1[$ solves
$x^\alpha (1 - x)^\beta P(x) - Q(x) = 0$. -/
theorem twoTermZeroSet_posDeg :
    twoTermZeroSet posDegPolyP posDegPolyQ 1 1 = Set.Ioo (0 : ℝ) 1 := by
  ext x
  simp only [mem_twoTermZeroSet_iff, Real.rpow_one, eval_posDegPolyP, eval_posDegPolyQ,
    and_iff_left_iff_imp]
  intro _
  ring

/-- Non-degenerate positive-degree witness $(P, Q, \alpha, \beta) = (1, X - X^2, 1, 1)$ with
$P \neq 0$, $Q \neq 0$, $\gcd(P, Q) = 1$, $\deg Q = 2 > 0$, and $\alpha = \beta = 1 \neq 0$ whose
solution set in $]0, 1[$ is infinite and contains a finite subset of
$\deg P + \deg Q + 3 = 5$ distinct points. -/
theorem posDeg_twoTerm_counterexample :
    posDegPolyP ≠ 0 ∧ posDegPolyQ ≠ 0 ∧ IsCoprime posDegPolyP posDegPolyQ ∧
      posDegPolyP.natDegree = 0 ∧ posDegPolyQ.natDegree = 2 ∧ (1 : ℝ) ≠ 0 ∧
      (twoTermZeroSet posDegPolyP posDegPolyQ 1 1).Infinite ∧
      (twoTermZeroSet posDegPolyP posDegPolyQ 1 1).encard = ⊤ ∧
      ((posDegPolyP.natDegree + posDegPolyQ.natDegree + 2 : ℕ) : ℕ∞) <
        (twoTermZeroSet posDegPolyP posDegPolyQ 1 1).encard ∧
      ∃ S : Finset ℝ, (S : Set ℝ) ⊆ twoTermZeroSet posDegPolyP posDegPolyQ 1 1 ∧
        S.card = posDegPolyP.natDegree + posDegPolyQ.natDegree + 3 := by
  have hinf : (twoTermZeroSet posDegPolyP posDegPolyQ 1 1).Infinite := by
    rw [twoTermZeroSet_posDeg]
    exact Set.Ioo_infinite zero_lt_one
  have henc : (twoTermZeroSet posDegPolyP posDegPolyQ 1 1).encard = ⊤ := hinf.encard_eq
  refine ⟨posDegPolyP_ne_zero, posDegPolyQ_ne_zero, isCoprime_posDegPolyP_posDegPolyQ,
    natDegree_posDegPolyP, natDegree_posDegPolyQ, one_ne_zero, hinf, henc, ?_,
    ⟨iooSampleFinset 5, ?_, ?_⟩⟩
  · rw [henc]
    exact ENat.natCast_lt_top _
  · rw [twoTermZeroSet_posDeg]
    exact coe_iooSampleFinset_subset_Ioo 5
  · simp [card_iooSampleFinset]

/-! ### Counterexample 1B: Constant ratio $\phi_{\bm{p}} \equiv 1$ vs odd-parity rationals -/

/-- Level-$1$ fiber in $]0, 1[$ of the function $\phi(x) = x^\alpha (1 - x)^\beta P(x) / Q(x)$. -/
def phiOneSet (P Q : ℝ[X]) (α β : ℝ) : Set ℝ :=
  {x ∈ Set.Ioo (0 : ℝ) 1 | x ^ α * (1 - x) ^ β * P.eval x / Q.eval x - 1 = 0}

lemma phiOneSet_def (P Q : ℝ[X]) (α β : ℝ) :
    phiOneSet P Q α β =
      {x ∈ Set.Ioo (0 : ℝ) 1 | x ^ α * (1 - x) ^ β * P.eval x / Q.eval x - 1 = 0} := (rfl)

@[simp, grind =] lemma mem_phiOneSet_iff (P Q : ℝ[X]) (α β x : ℝ) :
    x ∈ phiOneSet P Q α β ↔
      x ∈ Set.Ioo (0 : ℝ) 1 ∧ x ^ α * (1 - x) ^ β * P.eval x / Q.eval x - 1 = 0 := Iff.rfl

/-- Predicate that a rational number $q \in \mathbb{Q}$ can be written as a ratio $i / j$ of two
odd integers. -/
def HasOddNumDen (q : ℚ) : Prop :=
  ∃ i j : ℤ, Odd i ∧ Odd j ∧ (i : ℚ) / (j : ℚ) = q

@[simp, grind =] lemma hasOddNumDen_iff (q : ℚ) :
    HasOddNumDen q ↔ ∃ i j : ℤ, Odd i ∧ Odd j ∧ (i : ℚ) / (j : ℚ) = q := Iff.rfl

/-- Representing $q \in \mathbb{Q}$ as a quotient of two odd integers is equivalent to both its
reduced numerator `q.num` and reduced denominator `q.den` being odd. -/
theorem hasOddNumDen_iff_odd_num_odd_den (q : ℚ) :
    HasOddNumDen q ↔ Odd q.num ∧ Odd q.den := by
  constructor
  · rintro ⟨i, j, ⟨ki, rfl⟩, ⟨kj, rfl⟩, hij⟩
    have hj0 : ((2 * kj + 1 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hrat : ((2 * ki + 1 : ℤ) : ℚ) / ((2 * kj + 1 : ℤ) : ℚ) = (q.num : ℚ) / (q.den : ℚ) :=
      hij.trans (Rat.num_div_den q).symm
    have hmul_q : ((2 * ki + 1 : ℤ) : ℚ) * (q.den : ℚ) =
        (q.num : ℚ) * ((2 * kj + 1 : ℤ) : ℚ) :=
      (div_eq_div_iff hj0 hden0).mp hrat
    have hmul : (2 * ki + 1) * (q.den : ℤ) = q.num * (2 * kj + 1) := by exact_mod_cast hmul_q
    have hnot_both_even : ¬ (2 ∣ q.num.natAbs ∧ 2 ∣ q.den) := fun ⟨hd1, hd2⟩ ↦ by
      have hd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hd1 hd2
      rw [q.reduced] at hd
      omega
    refine ⟨by_contra fun hno ↦ hnot_both_even ?_, by_contra fun hno ↦ hnot_both_even ?_⟩
    · have he_num : Even q.num := Int.not_odd_iff_even.mp hno
      have he_prod : Even ((2 * ki + 1) * (q.den : ℤ)) := hmul ▸ he_num.mul_right _
      rcases (Int.even_mul.mp he_prod).resolve_left (Int.not_even_iff_odd.mpr ⟨ki, rfl⟩) with
        ⟨m, hm⟩
      rcases he_num with ⟨kn, hkn⟩
      exact ⟨by omega, by omega⟩
    · rcases Nat.not_odd_iff_even.mp hno with ⟨kd, hkd⟩
      have he_den_z : Even (q.den : ℤ) := ⟨kd, by omega⟩
      have he_prod : Even (q.num * (2 * kj + 1)) := hmul ▸ he_den_z.mul_left _
      rcases (Int.even_mul.mp he_prod).resolve_right (Int.not_even_iff_odd.mpr ⟨kj, rfl⟩) with
        ⟨kn, hkn⟩
      exact ⟨by omega, by omega⟩
  · rintro ⟨hnum, ⟨kd, hkd⟩⟩
    exact ⟨q.num, q.den, hnum, ⟨kd, by exact_mod_cast hkd⟩, Rat.num_div_den q⟩

/-- Every rational number with odd numerator and odd denominator is nonzero. -/
theorem HasOddNumDen.ne_zero {q : ℚ} (hq : HasOddNumDen q) : q ≠ 0 := by
  rcases hq with ⟨i, j, ⟨ki, rfl⟩, ⟨kj, rfl⟩, rfl⟩
  exact div_ne_zero (Int.cast_ne_zero.mpr (by omega)) (Int.cast_ne_zero.mpr (by omega))

/-- Real coercion of a rational number with odd numerator and odd denominator is nonzero. -/
theorem HasOddNumDen.cast_real_ne_zero {q : ℚ} (hq : HasOddNumDen q) : (q : ℝ) ≠ 0 :=
  Rat.cast_ne_zero.mpr hq.ne_zero

/-- At $(a_0, b_0, \alpha, \beta) = (1, 1, 0, 0)$, the level-$1$ set in $]0, 1[$ is all of
$]0, 1[$. -/
theorem phiOneSet_const_one :
    phiOneSet (Polynomial.C 1) (Polynomial.C 1) 0 0 = Set.Ioo (0 : ℝ) 1 := by
  ext x
  simp [phiOneSet_def]

private lemma hasDerivAt_constBetaAux (a₀ b₀ α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ ↦ a₀ * y ^ α * (1 - y) ^ β - b₀)
      (a₀ * x ^ (α - 1) * (1 - x) ^ (β - 1) * (α * (1 - x) - β * x)) x := by
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ α) (α * x ^ (α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have hd2 :=
    ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).rpow_const (p := β) (Or.inl hx1.ne')
  have hmul := ((hd1.fun_mul hd2).const_mul a₀).sub_const b₀
  dsimp only [id] at hmul
  have hfun : (fun y : ℝ ↦ a₀ * (y ^ α * (1 - y) ^ β) - b₀) =
      (fun y : ℝ ↦ a₀ * y ^ α * (1 - y) ^ β - b₀) := by
    ext y; ring
  rw [hfun] at hmul
  have hpow1 : x ^ α = x ^ (α - 1) * x := by
    calc
      x ^ α = x ^ ((α - 1) + 1) := by ring_nf
      _ = x ^ (α - 1) * x ^ (1 : ℝ) := Real.rpow_add hx0 (α - 1) 1
      _ = x ^ (α - 1) * x := by rw [Real.rpow_one]
  have hpow2 : (1 - x) ^ β = (1 - x) ^ (β - 1) * (1 - x) := by
    calc
      (1 - x) ^ β = (1 - x) ^ ((β - 1) + 1) := by ring_nf
      _ = (1 - x) ^ (β - 1) * (1 - x) ^ (1 : ℝ) := Real.rpow_add hx1 (β - 1) 1
      _ = (1 - x) ^ (β - 1) * (1 - x) := by rw [Real.rpow_one]
  convert hmul using 1
  rw [hpow1, hpow2]
  ring

private lemma subset_pair_of_no_strict_triple {Z : Set ℝ}
    (hno : ∀ x₁ ∈ Z, ∀ x₂ ∈ Z, ∀ x₃ ∈ Z, x₁ < x₂ → ¬ (x₂ < x₃)) :
    ∃ a b : ℝ, Z ⊆ ({a, b} : Set ℝ) := by
  by_cases hne : Z.Nonempty
  · rcases hne with ⟨a, ha⟩
    by_cases h2 : ∃ b ∈ Z, b ≠ a
    · rcases h2 with ⟨b, hb, hba⟩
      refine ⟨a, b, fun c hc ↦ ?_⟩
      by_contra hcab
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hcab
      rcases lt_or_gt_of_ne hba with hab | hba'
      · rcases lt_trichotomy c b with hcb | rfl | hbc
        · exact hno c hc b hb a ha hcb hab
        · exact hcab.2 rfl
        · rcases lt_trichotomy c a with hca | rfl | hac
          · exact hno b hb c hc a ha hbc hca
          · exact hcab.1 rfl
          · exact hno b hb a ha c hc hab hac
      · rcases lt_trichotomy c a with hca | rfl | hac
        · exact hno c hc a ha b hb hca hba'
        · exact hcab.1 rfl
        · rcases lt_trichotomy c b with hcb | rfl | hbc
          · exact hno a ha c hc b hb hac hcb
          · exact hcab.2 rfl
          · exact hno a ha b hb c hc hba' hbc
    · push Not at h2
      exact ⟨a, a, fun c hc ↦ by simp [h2 c hc]⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, 0, by simp [hne]⟩

/-- For any nonzero constants $a_0, b_0 \in \mathbb{R}$ and any nonzero exponent
$\alpha \in \mathbb{R}$, the level-$1$ set of $x^\alpha (1 - x)^\beta a_0 / b_0$ in $]0, 1[$ is
finite and contains at most $2$ points. -/
theorem finite_phiOneSet_const_of_ne_zero {a₀ b₀ α β : ℝ} (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (hα : α ≠ 0) :
    (phiOneSet (Polynomial.C a₀) (Polynomial.C b₀) α β).Finite ∧
      (phiOneSet (Polynomial.C a₀) (Polynomial.C b₀) α β).ncard ≤ 2 ∧
      (phiOneSet (Polynomial.C a₀) (Polynomial.C b₀) α β).encard ≤ 2 := by
  set g : ℝ → ℝ := fun x ↦ a₀ * x ^ α * (1 - x) ^ β - b₀
  set Z : Set ℝ := phiOneSet (Polynomial.C a₀) (Polynomial.C b₀) α β
  have hZ_iff : ∀ x : ℝ, x ∈ Z ↔ x ∈ Set.Ioo (0 : ℝ) 1 ∧ g x = 0 := fun x ↦ by
    simp only [Z, mem_phiOneSet_iff, Polynomial.eval_C, g, sub_eq_zero, div_eq_iff hb₀, one_mul]
    exact and_congr_right fun _ ↦ by rw [mul_comm _ a₀, mul_assoc]
  have hderiv_zero : ∀ c ∈ Set.Ioo (0 : ℝ) 1, deriv g c = 0 → α * (1 - c) - β * c = 0 := by
    intro c hc h0
    rw [(hasDerivAt_constBetaAux a₀ b₀ α β hc).deriv] at h0
    have hc0 : 0 < c := hc.1
    have hc1 : 0 < 1 - c := sub_pos.mpr hc.2
    have hpref : a₀ * c ^ (α - 1) * (1 - c) ^ (β - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero ha₀ (Real.rpow_pos_of_pos hc0 _).ne')
        (Real.rpow_pos_of_pos hc1 _).ne'
    exact (mul_eq_zero.mp h0).resolve_left hpref
  have hno_triple : ∀ x₁ ∈ Z, ∀ x₂ ∈ Z, ∀ x₃ ∈ Z, x₁ < x₂ → ¬ (x₂ < x₃) := by
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃ h12 h23
    rcases (hZ_iff x₁).mp hx₁ with ⟨hx₁I, hg₁⟩
    rcases (hZ_iff x₂).mp hx₂ with ⟨hx₂I, hg₂⟩
    rcases (hZ_iff x₃).mp hx₃ with ⟨hx₃I, hg₃⟩
    have hcont12 : ContinuousOn g (Set.Icc x₁ x₂) := fun y hy ↦
      (hasDerivAt_constBetaAux a₀ b₀ α β
        ⟨lt_of_lt_of_le hx₁I.1 hy.1, lt_of_le_of_lt hy.2 hx₂I.2⟩).continuousAt.continuousWithinAt
    have hcont23 : ContinuousOn g (Set.Icc x₂ x₃) := fun y hy ↦
      (hasDerivAt_constBetaAux a₀ b₀ α β
        ⟨lt_of_lt_of_le hx₂I.1 hy.1, lt_of_le_of_lt hy.2 hx₃I.2⟩).continuousAt.continuousWithinAt
    obtain ⟨c₁, hc₁, hdc₁⟩ := exists_deriv_eq_zero h12 hcont12 (hg₁.trans hg₂.symm)
    obtain ⟨c₂, hc₂, hdc₂⟩ := exists_deriv_eq_zero h23 hcont23 (hg₂.trans hg₃.symm)
    have heq1 : α * (1 - c₁) - β * c₁ = 0 :=
      hderiv_zero c₁ ⟨lt_trans hx₁I.1 hc₁.1, lt_trans hc₁.2 hx₂I.2⟩ hdc₁
    have heq2 : α * (1 - c₂) - β * c₂ = 0 :=
      hderiv_zero c₂ ⟨lt_trans hx₂I.1 hc₂.1, lt_trans hc₂.2 hx₃I.2⟩ hdc₂
    have hc_ne : c₁ ≠ c₂ := (lt_trans hc₁.2 hc₂.1).ne
    have hab : α + β = 0 :=
      (mul_eq_zero.mp (show (α + β) * (c₁ - c₂) = 0 by
        linear_combination heq2 - heq1)).resolve_right (sub_ne_zero.mpr hc_ne)
    exact hα (by linear_combination heq1 + c₁ * hab)
  obtain ⟨u, v, huv⟩ := subset_pair_of_no_strict_triple hno_triple
  have hfin_pair : ({u, v} : Set ℝ).Finite := Set.toFinite _
  have henc : Z.encard ≤ 2 :=
    (Set.encard_le_encard huv).trans ((Set.encard_insert_le {v} u).trans (by norm_num))
  exact ⟨hfin_pair.subset huv,
    (Set.ncard_le_ncard huv hfin_pair).trans ((Set.ncard_insert_le u {v}).trans (by norm_num)),
    henc⟩

/-- Counterexample at $r = s = 0$ showing that $\bm{p} = (1, 1, 0, 0) \in M_{0, 0}$ has
$\{x \in ]0, 1[ \mid \phi_{\bm{p}}(x) - 1 = 0\} = ]0, 1[$ of infinite extended cardinality, whereas
every rational tuple $(a_0, b_0, \alpha, \beta) \in \mathbb{Q}^4 \cap M_{0, 0}$ whose exponents
have odd numerators and odd denominators yields a finite level-$1$ set of cardinality at most
$2$. -/
theorem analytic_to_rational_deg_zero_counterexample :
    (1 : ℝ) ≠ 0 ∧
      (phiOneSet (Polynomial.C 1) (Polynomial.C 1) 0 0).encard = ⊤ ∧
      (∃ S : Finset ℝ, (S : Set ℝ) ⊆ phiOneSet (Polynomial.C 1) (Polynomial.C 1) 0 0 ∧
        S.card = 3) ∧
      ∀ a₀ b₀ α β : ℚ, a₀ ≠ 0 → b₀ ≠ 0 → HasOddNumDen α → HasOddNumDen β →
        (phiOneSet (Polynomial.C (a₀ : ℝ)) (Polynomial.C (b₀ : ℝ)) (α : ℝ) (β : ℝ)).Finite ∧
          (phiOneSet (Polynomial.C (a₀ : ℝ)) (Polynomial.C (b₀ : ℝ)) (α : ℝ) (β : ℝ)).ncard ≤ 2 ∧
          (phiOneSet (Polynomial.C (a₀ : ℝ)) (Polynomial.C (b₀ : ℝ)) (α : ℝ) (β : ℝ)).encard <
            (phiOneSet (Polynomial.C 1) (Polynomial.C 1) 0 0).encard := by
  have henc_top : (phiOneSet (Polynomial.C 1) (Polynomial.C 1) 0 0).encard = ⊤ := by
    rw [phiOneSet_const_one]
    exact (Set.Ioo_infinite zero_lt_one).encard_eq
  refine ⟨one_ne_zero, henc_top, ⟨iooSampleFinset 3, ?_, card_iooSampleFinset 3⟩, ?_⟩
  · rw [phiOneSet_const_one]
    exact coe_iooSampleFinset_subset_Ioo 3
  · intro a₀ b₀ α β ha₀ hb₀ hα _
    obtain ⟨hfin, hnc, henc⟩ :=
      finite_phiOneSet_const_of_ne_zero (Rat.cast_ne_zero.mpr ha₀) (Rat.cast_ne_zero.mpr hb₀)
        hα.cast_real_ne_zero
    exact ⟨hfin, hnc, henc.trans_lt (by rw [henc_top]; exact ENat.natCast_lt_top 2)⟩

/-- No rational parameter tuple $(a_0, b_0, \alpha, \beta)$ with $a_0 \neq 0$, $b_0 \neq 0$, and
odd-numerator/odd-denominator exponents $\alpha, \beta$ can match or exceed the extended
cardinality of $\{x \in ]0, 1[ \mid \phi_{(1, 1, 0, 0)}(x) - 1 = 0\}$. -/
theorem not_exists_odd_rational_phiOneSet_ge :
    ¬ ∃ a₀ b₀ α β : ℚ, a₀ ≠ 0 ∧ b₀ ≠ 0 ∧ HasOddNumDen α ∧ HasOddNumDen β ∧
      (phiOneSet (Polynomial.C 1) (Polynomial.C 1) 0 0).encard ≤
        (phiOneSet (Polynomial.C (a₀ : ℝ)) (Polynomial.C (b₀ : ℝ)) (α : ℝ) (β : ℝ)).encard := by
  rintro ⟨a₀, b₀, α, β, ha₀, hb₀, hα, hβ, hle⟩
  exact (lt_irrefl _)
    ((analytic_to_rational_deg_zero_counterexample.2.2.2 a₀ b₀ α β ha₀ hb₀ hα hβ).2.2.trans_le hle)

/-! ### Counterexample 2: Disconnectedness of $\Gamma = \varphi^{-1}(\mathbb{RP}^1)$ -/

/-- Numerator factor $P(X) = 100(X^2 + 1) + (1 - X)$ for the disconnected real-preimage witness. -/
noncomputable def disconnectedDessinP : ℝ[X] :=
  100 * (Polynomial.X ^ 2 + 1) + (1 - Polynomial.X)

lemma disconnectedDessinP_def :
    disconnectedDessinP = 100 * (Polynomial.X ^ 2 + 1) + (1 - Polynomial.X) := (rfl)

/-- Denominator polynomial $Q(X) = 100(X^2 + 1)$ for the disconnected real-preimage witness. -/
noncomputable def disconnectedDessinQ : ℝ[X] :=
  100 * (Polynomial.X ^ 2 + 1)

lemma disconnectedDessinQ_def :
    disconnectedDessinQ = 100 * (Polynomial.X ^ 2 + 1) := (rfl)

/-- Full numerator polynomial $A(X) = X(1 - X)P(X)$ of the odd-exponent rational function
$X^1 (1 - X)^1 P(X)^1 / Q(X)^1$. -/
noncomputable def disconnectedDessinA : ℝ[X] :=
  Polynomial.X * (1 - Polynomial.X) * disconnectedDessinP

lemma disconnectedDessinA_def :
    disconnectedDessinA = Polynomial.X * (1 - Polynomial.X) * disconnectedDessinP := (rfl)

/-- Full denominator polynomial $B(X) = Q(X)$ of the odd-exponent rational function
$X^1 (1 - X)^1 P(X)^1 / Q(X)^1$. -/
noncomputable def disconnectedDessinB : ℝ[X] :=
  disconnectedDessinQ

lemma disconnectedDessinB_def : disconnectedDessinB = disconnectedDessinQ := (rfl)

@[simp] lemma natDegree_disconnectedDessinP : disconnectedDessinP.natDegree = 2 := by
  rw [disconnectedDessinP_def]
  compute_degree!

@[simp] lemma natDegree_disconnectedDessinQ : disconnectedDessinQ.natDegree = 2 := by
  rw [disconnectedDessinQ_def]
  compute_degree!

@[simp] lemma natDegree_disconnectedDessinA : disconnectedDessinA.natDegree = 4 := by
  rw [disconnectedDessinA_def, disconnectedDessinP_def]
  compute_degree!

@[simp] lemma natDegree_disconnectedDessinB : disconnectedDessinB.natDegree = 2 := by
  rw [disconnectedDessinB_def, disconnectedDessinQ_def]
  compute_degree!

/-- The polynomial `disconnectedDessinP` is nonzero. -/
theorem disconnectedDessinP_ne_zero : disconnectedDessinP ≠ 0 := by
  intro h0
  have hdeg := congr_arg Polynomial.natDegree h0
  simp at hdeg

/-- The polynomial `disconnectedDessinQ` is nonzero. -/
theorem disconnectedDessinQ_ne_zero : disconnectedDessinQ ≠ 0 := by
  intro h0
  have hdeg := congr_arg Polynomial.natDegree h0
  simp at hdeg

/-- The polynomial `disconnectedDessinA` is nonzero. -/
theorem disconnectedDessinA_ne_zero : disconnectedDessinA ≠ 0 := by
  intro h0
  have hdeg := congr_arg Polynomial.natDegree h0
  simp at hdeg

/-- The polynomial `disconnectedDessinB` is nonzero. -/
theorem disconnectedDessinB_ne_zero : disconnectedDessinB ≠ 0 := by
  intro h0
  have hdeg := congr_arg Polynomial.natDegree h0
  simp at hdeg

/-- Explicit odd-exponent factorization $A = X^a (1 - X)^b P^m$ and $B = Q^m$ with
$a = b = m = 1$. -/
theorem disconnectedDessin_odd_power_form :
    Odd (1 : ℕ) ∧
      disconnectedDessinA = Polynomial.X ^ 1 * (1 - Polynomial.X) ^ 1 * disconnectedDessinP ^ 1 ∧
      disconnectedDessinB = disconnectedDessinQ ^ 1 := by
  exact ⟨odd_one, by simp [disconnectedDessinA_def], by simp [disconnectedDessinB_def]⟩

private lemma bezout_identity_A_B :
    100 * disconnectedDessinA + (100 * Polynomial.X ^ 2 - 101 * Polynomial.X + 2) *
      disconnectedDessinB = (200 : ℝ[X]) := by
  rw [disconnectedDessinA_def, disconnectedDessinB_def, disconnectedDessinP_def,
    disconnectedDessinQ_def]
  ring

/-- The polynomials `disconnectedDessinP` and `disconnectedDessinQ` are coprime in
$\mathbb{R}[X]$. -/
theorem isCoprime_disconnectedDessinP_Q :
    IsCoprime disconnectedDessinP disconnectedDessinQ := by
  refine ⟨Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X),
    Polynomial.C (1 / 200 : ℝ) - Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X), ?_⟩
  have hcomb :
      100 * (1 + Polynomial.X) * disconnectedDessinP +
        (1 - 100 * (1 + Polynomial.X)) * disconnectedDessinQ = (200 : ℝ[X]) := by
    rw [disconnectedDessinP_def, disconnectedDessinQ_def]
    ring
  calc
    Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X) * disconnectedDessinP +
        (Polynomial.C (1 / 200 : ℝ) - Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)) *
          disconnectedDessinQ
      = Polynomial.C (1 / 200 : ℝ) *
          (100 * (1 + Polynomial.X) * disconnectedDessinP +
            (1 - 100 * (1 + Polynomial.X)) * disconnectedDessinQ) := by
          have h100 : (Polynomial.C (1 / 2 : ℝ) : ℝ[X]) =
              Polynomial.C (1 / 200 : ℝ) * (100 : ℝ[X]) := by
            rw [← map_ofNat Polynomial.C 100, ← Polynomial.C_mul]
            norm_num
          rw [h100]
          ring
    _ = Polynomial.C (1 / 200 : ℝ) * Polynomial.C (200 : ℝ) := by
          rw [hcomb, map_ofNat Polynomial.C 200]
    _ = 1 := by
          rw [← Polynomial.C_mul]
          norm_num

/-- The numerator $A(X) = X(1 - X)P(X)$ and denominator $B(X) = Q(X)$ are coprime in
$\mathbb{R}[X]$. -/
theorem isCoprime_disconnectedDessinA_B :
    IsCoprime disconnectedDessinA disconnectedDessinB := by
  refine ⟨Polynomial.C (1 / 2 : ℝ),
    Polynomial.C (1 / 200 : ℝ) * (100 * Polynomial.X ^ 2 - 101 * Polynomial.X + 2), ?_⟩
  calc
    Polynomial.C (1 / 2 : ℝ) * disconnectedDessinA +
        Polynomial.C (1 / 200 : ℝ) * (100 * Polynomial.X ^ 2 - 101 * Polynomial.X + 2) *
          disconnectedDessinB
      = Polynomial.C (1 / 200 : ℝ) *
          (100 * disconnectedDessinA +
            (100 * Polynomial.X ^ 2 - 101 * Polynomial.X + 2) * disconnectedDessinB) := by
          have h100 : (Polynomial.C (1 / 2 : ℝ) : ℝ[X]) =
              Polynomial.C (1 / 200 : ℝ) * (100 : ℝ[X]) := by
            rw [← map_ofNat Polynomial.C 100, ← Polynomial.C_mul]
            norm_num
          rw [h100]
          ring
    _ = Polynomial.C (1 / 200 : ℝ) * Polynomial.C (200 : ℝ) := by
          rw [bezout_identity_A_B, map_ofNat Polynomial.C 200]
    _ = 1 := by
          rw [← Polynomial.C_mul]
          norm_num

@[simp, grind =] private lemma aeval_disconnectedDessinA (z : ℂ) :
    Polynomial.aeval z disconnectedDessinA =
      z * (1 - z) * (100 * (z ^ 2 + 1) + (1 - z)) := by
  simp [disconnectedDessinA_def, disconnectedDessinP_def, map_ofNat]

@[simp, grind =] private lemma aeval_disconnectedDessinB (z : ℂ) :
    Polynomial.aeval z disconnectedDessinB = 100 * (z ^ 2 + 1) := by
  simp [disconnectedDessinB_def, disconnectedDessinQ_def, map_ofNat]

private lemma aeval_A_ne_zero_of_aeval_B_eq_zero {z : ℂ}
    (hb : Polynomial.aeval z disconnectedDessinB = 0) :
    Polynomial.aeval z disconnectedDessinA ≠ 0 := by
  intro ha
  have h := congr_arg (Polynomial.aeval z) bezout_identity_A_B
  simp only [map_add, map_mul, map_sub, map_pow, Polynomial.aeval_X, map_ofNat, ha, hb,
    mul_zero, add_zero] at h
  norm_num at h

/-- Continuous projective extension $\widehat{\varphi} : \mathbb{CP}^1 \to \mathbb{CP}^1$ of the
coprime real rational function $A / B$, mapping $\infty \mapsto \infty$ since $\deg A = 4 > 2 =
\deg B$. -/
noncomputable def disconnectedDessinProj (p : OnePoint ℂ) : OnePoint ℂ :=
  let _ := Classical.propDecidable
  OnePoint.rec ∞
    (fun z ↦
      if Polynomial.aeval z disconnectedDessinB = 0 then ∞
      else ((Polynomial.aeval z disconnectedDessinA /
        Polynomial.aeval z disconnectedDessinB : ℂ) : OnePoint ℂ)) p

lemma disconnectedDessinProj_def (p : OnePoint ℂ) :
    disconnectedDessinProj p =
      let _ := Classical.propDecidable
      OnePoint.rec ∞
        (fun z ↦
          if Polynomial.aeval z disconnectedDessinB = 0 then ∞
          else ((Polynomial.aeval z disconnectedDessinA /
            Polynomial.aeval z disconnectedDessinB : ℂ) : OnePoint ℂ)) p := (rfl)

@[simp, grind =] lemma disconnectedDessinProj_infty : disconnectedDessinProj ∞ = ∞ := (rfl)

lemma disconnectedDessinProj_coe_of_eq_zero {z : ℂ}
    (hz : Polynomial.aeval z disconnectedDessinB = 0) :
    disconnectedDessinProj (z : OnePoint ℂ) = ∞ := by
  rw [disconnectedDessinProj_def]
  dsimp only
  exact ite_eq_left_iff.mpr fun hne ↦ (hne hz).elim

lemma disconnectedDessinProj_coe_of_ne_zero {z : ℂ}
    (hz : Polynomial.aeval z disconnectedDessinB ≠ 0) :
    disconnectedDessinProj (z : OnePoint ℂ) =
      ((Polynomial.aeval z disconnectedDessinA /
        Polynomial.aeval z disconnectedDessinB : ℂ) : OnePoint ℂ) := by
  rw [disconnectedDessinProj_def]
  dsimp only
  exact ite_eq_right_iff.mpr fun h0 ↦ (hz h0).elim

/-- Complex conjugation equivariance of `disconnectedDessinProj` on $\mathbb{CP}^1$. -/
theorem conjProj_disconnectedDessinProj (p : OnePoint ℂ) :
    RealDessin.conjProj (disconnectedDessinProj p) =
      disconnectedDessinProj (RealDessin.conjProj p) := by
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    have ha : Polynomial.aeval (conj z) disconnectedDessinA =
        conj (Polynomial.aeval z disconnectedDessinA) := by
      simp [aeval_disconnectedDessinA, map_ofNat]
    have hb : Polynomial.aeval (conj z) disconnectedDessinB =
        conj (Polynomial.aeval z disconnectedDessinB) := by
      simp [aeval_disconnectedDessinB, map_ofNat]
    by_cases hbz : Polynomial.aeval z disconnectedDessinB = 0
    · have hbconj : Polynomial.aeval (conj z) disconnectedDessinB = 0 := by
        rw [hb, hbz, map_zero]
      rw [disconnectedDessinProj_coe_of_eq_zero hbz, RealDessin.conjProj_infty,
        RealDessin.conjProj_coe, disconnectedDessinProj_coe_of_eq_zero hbconj]
    · have hbconj : Polynomial.aeval (conj z) disconnectedDessinB ≠ 0 := by
        rw [hb]
        exact fun h0 ↦ hbz (by simpa using congr_arg conj h0)
      rw [disconnectedDessinProj_coe_of_ne_zero hbz, RealDessin.conjProj_coe,
        RealDessin.conjProj_coe, disconnectedDessinProj_coe_of_ne_zero hbconj, ha, hb, map_div₀]

/-- The projective rational map `disconnectedDessinProj` is continuous on $\mathbb{CP}^1$. -/
theorem continuous_disconnectedDessinProj : Continuous disconnectedDessinProj := by
  have ha_cont : Continuous fun z : ℂ ↦ Polynomial.aeval z disconnectedDessinA := by
    simp only [aeval_disconnectedDessinA]
    fun_prop
  have hb_cont : Continuous fun z : ℂ ↦ Polynomial.aeval z disconnectedDessinB := by
    simp only [aeval_disconnectedDessinB]
    fun_prop
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  induction p using OnePoint.rec with
  | coe z₀ =>
    by_cases hbz₀ : Polynomial.aeval z₀ disconnectedDessinB = 0
    · have haz₀ : Polynomial.aeval z₀ disconnectedDessinA ≠ 0 :=
        aeval_A_ne_zero_of_aeval_B_eq_zero hbz₀
      let ψ : OnePoint ℂ → OnePoint ℂ :=
        RealDessin.invProjComplexHomeomorph ∘ disconnectedDessinProj
      suffices hψ : ContinuousAt ψ (z₀ : OnePoint ℂ) by
        have hcomp := RealDessin.invProjComplexHomeomorph.continuous.continuousAt.comp hψ
        simpa [ψ, Function.comp_def] using hcomp
      rw [OnePoint.continuousAt_coe]
      have hg : ContinuousAt (fun z : ℂ ↦
          ((Polynomial.aeval z disconnectedDessinB /
            Polynomial.aeval z disconnectedDessinA : ℂ) : OnePoint ℂ)) z₀ :=
        OnePoint.continuous_coe.continuousAt.comp
          (hb_cont.continuousAt.div ha_cont.continuousAt haz₀)
      refine hg.congr ?_
      filter_upwards [ha_cont.continuousAt.eventually_ne haz₀] with z haz
      simp only [ψ, Function.comp_apply, RealDessin.invProjComplexHomeomorph_apply]
      by_cases hbz : Polynomial.aeval z disconnectedDessinB = 0
      · rw [disconnectedDessinProj_coe_of_eq_zero hbz, RealDessin.invProjComplex_infty, hbz,
          zero_div]
      · rw [disconnectedDessinProj_coe_of_ne_zero hbz,
          RealDessin.invProjComplex_coe_of_ne_zero (div_ne_zero haz hbz), inv_div]
    · rw [OnePoint.continuousAt_coe]
      have hg : ContinuousAt (fun z : ℂ ↦
          ((Polynomial.aeval z disconnectedDessinA /
            Polynomial.aeval z disconnectedDessinB : ℂ) : OnePoint ℂ)) z₀ :=
        OnePoint.continuous_coe.continuousAt.comp
          (ha_cont.continuousAt.div hb_cont.continuousAt hbz₀)
      refine hg.congr ?_
      filter_upwards [hb_cont.continuousAt.eventually_ne hbz₀] with z hbz
      exact (disconnectedDessinProj_coe_of_ne_zero hbz).symm
  | infty =>
    let ψ : OnePoint ℂ → OnePoint ℂ :=
      RealDessin.invProjComplexHomeomorph ∘ disconnectedDessinProj ∘
        RealDessin.invProjComplexHomeomorph
    suffices hψ : ContinuousAt ψ ((0 : ℂ) : OnePoint ℂ) by
      have h0 : RealDessin.invProjComplexHomeomorph ∞ = ((0 : ℂ) : OnePoint ℂ) := by simp
      have hcomp : ContinuousAt
          (RealDessin.invProjComplexHomeomorph ∘ ψ ∘ RealDessin.invProjComplexHomeomorph) ∞ :=
        RealDessin.invProjComplexHomeomorph.continuous.continuousAt.comp
          ((h0 ▸ hψ).comp RealDessin.invProjComplexHomeomorph.continuous.continuousAt)
      have heq : (RealDessin.invProjComplexHomeomorph ∘ ψ ∘ RealDessin.invProjComplexHomeomorph) =
          disconnectedDessinProj := by
        ext q
        simp [ψ]
      rwa [heq] at hcomp
    rw [OnePoint.continuousAt_coe]
    let numInf : ℂ → ℂ := fun w ↦ 100 * (w ^ 2 + w ^ 4)
    let denInf : ℂ → ℂ := fun w ↦ -100 + 101 * w - 102 * w ^ 2 + 101 * w ^ 3
    have hnum_cont : Continuous numInf := by dsimp [numInf]; fun_prop
    have hden_cont : Continuous denInf := by dsimp [denInf]; fun_prop
    have hden0 : denInf 0 ≠ 0 := by norm_num [denInf]
    have hg : ContinuousAt (fun w : ℂ ↦ ((numInf w / denInf w : ℂ) : OnePoint ℂ)) 0 :=
      OnePoint.continuous_coe.continuousAt.comp
        (hnum_cont.continuousAt.div hden_cont.continuousAt hden0)
    refine hg.congr ?_
    filter_upwards [hden_cont.continuousAt.eventually_ne hden0] with w hdenw
    simp only [ψ, Function.comp_apply, RealDessin.invProjComplexHomeomorph_apply]
    by_cases hw : w = 0
    · subst hw
      simp [numInf, denInf]
    · rw [RealDessin.invProjComplex_coe_of_ne_zero hw]
      have ha_eq : Polynomial.aeval w⁻¹ disconnectedDessinA * w ^ 4 = denInf w := by
        simp only [aeval_disconnectedDessinA, denInf]
        field_simp [hw]
        ring
      have hb_eq : Polynomial.aeval w⁻¹ disconnectedDessinB * w ^ 4 = numInf w := by
        simp only [aeval_disconnectedDessinB, numInf]
        field_simp [hw]
      have haw : Polynomial.aeval w⁻¹ disconnectedDessinA ≠ 0 := fun ha0 ↦
        hdenw (by rw [← ha_eq, ha0, zero_mul])
      by_cases hbw : Polynomial.aeval w⁻¹ disconnectedDessinB = 0
      · have hnum0 : numInf w = 0 := by rw [← hb_eq, hbw, zero_mul]
        rw [hnum0, zero_div, disconnectedDessinProj_coe_of_eq_zero hbw,
          RealDessin.invProjComplex_infty]
      · rw [disconnectedDessinProj_coe_of_ne_zero hbw,
          RealDessin.invProjComplex_coe_of_ne_zero (div_ne_zero haw hbw), inv_div,
          OnePoint.coe_eq_coe, ← ha_eq, ← hb_eq,
          mul_div_mul_right _ _ (pow_ne_zero 4 hw)]

/-- Real preimage locus $\Gamma = \widehat{\varphi}^{-1}(\mathbb{RP}^1) \subseteq \mathbb{CP}^1$
of the coprime rational function $A / B$. -/
noncomputable def disconnectedDessinSet : Set (OnePoint ℂ) :=
  disconnectedDessinProj ⁻¹' RealDessin.realProjLine

lemma disconnectedDessinSet_def :
    disconnectedDessinSet = disconnectedDessinProj ⁻¹' RealDessin.realProjLine := (rfl)

@[simp, grind =] lemma mem_disconnectedDessinSet_iff (p : OnePoint ℂ) :
    p ∈ disconnectedDessinSet ↔ disconnectedDessinProj p ∈ RealDessin.realProjLine := Iff.rfl

/-- The real preimage locus `disconnectedDessinSet` is closed in $\mathbb{CP}^1$. -/
theorem isClosed_disconnectedDessinSet : IsClosed disconnectedDessinSet :=
  RealDessin.isClosed_realProjLine.preimage continuous_disconnectedDessinProj

/-- The real preimage locus `disconnectedDessinSet` is invariant under complex conjugation. -/
@[simp] theorem conjProj_preimage_disconnectedDessinSet :
    RealDessin.conjProj ⁻¹' disconnectedDessinSet = disconnectedDessinSet := by
  ext p
  rw [mem_preimage, mem_disconnectedDessinSet_iff, mem_disconnectedDessinSet_iff,
    ← conjProj_disconnectedDessinProj, RealDessin.conjProj_mem_realProjLine_iff]

/-- Every point of $\mathbb{RP}^1$ belongs to `disconnectedDessinSet`. -/
theorem realProjLine_subset_disconnectedDessinSet :
    RealDessin.realProjLine ⊆ disconnectedDessinSet := by
  rw [RealDessin.realProjLine_def]
  rintro _ ⟨q, rfl⟩
  rw [mem_disconnectedDessinSet_iff, RealDessin.mem_realProjLine_iff_conjProj_eq,
    conjProj_disconnectedDessinProj, RealDessin.conjProj_embedRealProj]

/-- The point at infinity belongs to `disconnectedDessinSet`. -/
theorem infty_mem_disconnectedDessinSet : (∞ : OnePoint ℂ) ∈ disconnectedDessinSet :=
  realProjLine_subset_disconnectedDessinSet RealDessin.infty_mem_realProjLine

/-- The upper-half-plane pole $i \in \mathbb{CP}^1$ of $B(X) = 100(X^2 + 1)$ belongs to
`disconnectedDessinSet`. -/
theorem coe_I_mem_disconnectedDessinSet :
    (Complex.I : OnePoint ℂ) ∈ disconnectedDessinSet := by
  rw [mem_disconnectedDessinSet_iff, disconnectedDessinProj_coe_of_eq_zero]
  · exact RealDessin.infty_mem_realProjLine
  · simp [aeval_disconnectedDessinB]

/-- Quantitative lower bound $\mathrm{Im}(A(z) / B(z)) \ge 149 / 750 > 0$ on the circle
$\|z - i\| = 1 / 5$, together with non-vanishing of the denominator $B(z)$. -/
theorem im_div_ge_on_sphere_I {z : ℂ} (hz : z ∈ Metric.sphere Complex.I (1 / 5)) :
    Polynomial.aeval z disconnectedDessinB ≠ 0 ∧
      (149 / 750 : ℝ) ≤
        (Polynomial.aeval z disconnectedDessinA / Polynomial.aeval z disconnectedDessinB).im := by
  set w : ℂ := z - Complex.I
  have hw : ‖w‖ = 1 / 5 := by simpa [Metric.mem_sphere, dist_eq_norm, w] using hz
  have hz_eq : z = Complex.I + w := by simp [w]
  have h2i_norm : ‖(2 : ℂ) * Complex.I‖ = 2 := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have h2iw_ge : (9 / 5 : ℝ) ≤ ‖2 * Complex.I + w‖ := by
    have htri : ‖(2 : ℂ) * Complex.I‖ ≤ ‖2 * Complex.I + w‖ + ‖-w‖ := by
      simpa using norm_add_le (2 * Complex.I + w) (-w)
    rw [h2i_norm, norm_neg, hw] at htri
    linarith
  have hz2_eq : z ^ 2 + 1 = w * (2 * Complex.I + w) := by
    rw [hz_eq]
    calc
      (Complex.I + w) ^ 2 + 1 = Complex.I ^ 2 + 1 + w * (2 * Complex.I + w) := by ring
      _ = w * (2 * Complex.I + w) := by rw [Complex.I_sq]; ring
  have hbz_ge : (36 : ℝ) ≤ ‖Polynomial.aeval z disconnectedDessinB‖ := by
    rw [aeval_disconnectedDessinB, hz2_eq, norm_mul, norm_mul, Complex.norm_ofNat, hw]
    nlinarith
  have hbz_ne : Polynomial.aeval z disconnectedDessinB ≠ 0 :=
    norm_ne_zero_iff.mp (by linarith)
  refine ⟨hbz_ne, ?_⟩
  let e₁ : ℂ := w - 2 * Complex.I * w - w ^ 2
  let e₂ : ℂ := z * (1 - z) ^ 2 / Polynomial.aeval z disconnectedDessinB
  have hdecomp :
      Polynomial.aeval z disconnectedDessinA / Polynomial.aeval z disconnectedDessinB =
        (1 + Complex.I) + e₁ + e₂ := by
    have hprod : z * (1 - z) = (1 + Complex.I) + e₁ := by
      simp only [hz_eq, e₁]
      calc
        (Complex.I + w) * (1 - (Complex.I + w)) =
            (1 + Complex.I) * 1 - (1 + Complex.I ^ 2) + (w - 2 * Complex.I * w - w ^ 2) := by ring
        _ = (1 + Complex.I) + (w - 2 * Complex.I * w - w ^ 2) := by rw [Complex.I_sq]; ring
    rw [aeval_disconnectedDessinA]
    have hsplit : z * (1 - z) * (100 * (z ^ 2 + 1) + (1 - z)) /
          Polynomial.aeval z disconnectedDessinB =
        z * (1 - z) + e₂ := by
      dsimp only [e₂]
      rw [show z * (1 - z) * (100 * (z ^ 2 + 1) + (1 - z)) =
        z * (1 - z) * Polynomial.aeval z disconnectedDessinB + z * (1 - z) ^ 2 by
          rw [aeval_disconnectedDessinB]; ring]
      rw [add_div, mul_div_cancel_right₀ _ hbz_ne]
    rw [hsplit, hprod]
  have he₁_norm : ‖e₁‖ ≤ 16 / 25 := by
    have h1 : ‖w - 2 * Complex.I * w - w ^ 2‖ ≤ ‖w - 2 * Complex.I * w‖ + ‖w ^ 2‖ :=
      norm_sub_le _ _
    have h2 : ‖w - 2 * Complex.I * w‖ ≤ ‖w‖ + ‖2 * Complex.I * w‖ := norm_sub_le _ _
    have h3 : ‖2 * Complex.I * w‖ = 2 * ‖w‖ := by
      rw [mul_assoc, norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_I, one_mul]
    rw [norm_pow, hw] at h1
    rw [h3, hw] at h2
    dsimp [e₁]
    linarith
  have hz_norm : ‖z‖ ≤ 6 / 5 := by
    rw [hz_eq]
    have h := norm_add_le Complex.I w
    rw [Complex.norm_I, hw] at h
    linarith
  have h1z_norm : ‖1 - z‖ ≤ 11 / 5 := by
    have heq : 1 - z = (1 - Complex.I) - w := by rw [hz_eq]; ring
    rw [heq]
    have h1 : ‖(1 - Complex.I) - w‖ ≤ ‖(1 : ℂ) - Complex.I‖ + ‖w‖ := norm_sub_le _ _
    have h2 : ‖(1 : ℂ) - Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I‖ := norm_sub_le _ _
    rw [norm_one, Complex.norm_I] at h2
    rw [hw] at h1
    linarith
  have he₂_norm : ‖e₂‖ ≤ 121 / 750 := by
    dsimp [e₂]
    rw [norm_div, norm_mul, norm_pow]
    have hnum : ‖z‖ * ‖1 - z‖ ^ 2 ≤ 726 / 125 := by
      have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
      have h1z0 : 0 ≤ ‖1 - z‖ := norm_nonneg (1 - z)
      nlinarith
    have hden_pos : (0 : ℝ) < ‖Polynomial.aeval z disconnectedDessinB‖ := by linarith
    rw [div_le_iff₀ hden_pos]
    nlinarith
  have he₁_im : -‖e₁‖ ≤ e₁.im := neg_le_of_abs_le (Complex.abs_im_le_norm e₁)
  have he₂_im : -‖e₂‖ ≤ e₂.im := neg_le_of_abs_le (Complex.abs_im_le_norm e₂)
  rw [hdecomp]
  simp only [Complex.add_im, Complex.one_im, Complex.I_im, zero_add]
  linarith

/-- Embedded circle $\{z \in \mathbb{C} \mid \|z - i\| = 1 / 5\} \subseteq \mathbb{CP}^1$
separating the pole $i$ from $\mathbb{RP}^1$. -/
noncomputable def upperSeparatingCircle : Set (OnePoint ℂ) :=
  ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere Complex.I (1 / 5)

lemma upperSeparatingCircle_def :
    upperSeparatingCircle = ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere Complex.I (1 / 5) := (rfl)

/-- The separating circle `upperSeparatingCircle` is connected in $\mathbb{CP}^1$. -/
theorem isConnected_upperSeparatingCircle : IsConnected upperSeparatingCircle := by
  have hrank : 1 < Module.rank ℝ ℂ :=
    lt_of_lt_of_le (by simp) Complex.basisOneI.linearIndependent.cardinal_le_rank
  exact (isConnected_sphere hrank Complex.I (by norm_num : (0 : ℝ) ≤ 1 / 5)).image _
    OnePoint.continuous_coe.continuousOn

/-- The separating circle `upperSeparatingCircle` is disjoint from `disconnectedDessinSet`. -/
theorem disjoint_upperSeparatingCircle_disconnectedDessinSet :
    Disjoint upperSeparatingCircle disconnectedDessinSet := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨z, hz, rfl⟩ hmem
  obtain ⟨hbz, him⟩ := im_div_ge_on_sphere_I hz
  rw [mem_disconnectedDessinSet_iff, disconnectedDessinProj_coe_of_ne_zero hbz,
    RealDessin.coe_mem_realProjLine_iff] at hmem
  linarith

private noncomputable def innerDiskProj : Set (OnePoint ℂ) :=
  ((↑) : ℂ → OnePoint ℂ) '' Metric.ball Complex.I (1 / 5)

private noncomputable def outerRegionProj : Set (OnePoint ℂ) :=
  (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall Complex.I (1 / 5))ᶜ

private lemma isOpen_innerDiskProj : IsOpen innerDiskProj :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball

private lemma isOpen_outerRegionProj : IsOpen outerRegionProj :=
  ((isCompact_closedBall Complex.I (1 / 5)).image OnePoint.continuous_coe).isClosed.isOpen_compl

private lemma disjoint_innerDiskProj_outerRegionProj :
    Disjoint innerDiskProj outerRegionProj := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨z, hz, rfl⟩ hout
  exact hout ⟨z, Metric.ball_subset_closedBall hz, rfl⟩

private lemma coe_I_mem_innerDiskProj : (Complex.I : OnePoint ℂ) ∈ innerDiskProj :=
  ⟨Complex.I, Metric.mem_ball_self (by norm_num), rfl⟩

private lemma infty_mem_outerRegionProj : (∞ : OnePoint ℂ) ∈ outerRegionProj :=
  fun ⟨z, _, hz⟩ ↦ OnePoint.coe_ne_infty z hz

private lemma realProjLine_subset_outerRegionProj :
    RealDessin.realProjLine ⊆ outerRegionProj := by
  rw [RealDessin.realProjLine_def]
  rintro _ ⟨q, rfl⟩
  induction q using OnePoint.rec with
  | infty =>
    rw [RealDessin.embedRealProj_infty]
    exact infty_mem_outerRegionProj
  | coe x =>
    rintro ⟨z, hz, hEq⟩
    have hzx : z = (x : ℂ) := OnePoint.coe_injective (by simpa using hEq)
    subst hzx
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have him : 1 ≤ ‖(x : ℂ) - Complex.I‖ := by
      simpa using Complex.abs_im_le_norm ((x : ℂ) - Complex.I)
    linarith

private lemma compl_upperSeparatingCircle_subset_union :
    upperSeparatingCircleᶜ ⊆ innerDiskProj ∪ outerRegionProj := by
  intro p hp
  induction p using OnePoint.rec with
  | infty => exact Or.inr infty_mem_outerRegionProj
  | coe z =>
    rcases lt_trichotomy (dist z Complex.I) (1 / 5) with hlt | heq | hgt
    · exact Or.inl ⟨z, hlt, rfl⟩
    · exact (hp ⟨z, heq, rfl⟩).elim
    · refine Or.inr fun ⟨w, hw, hEq⟩ ↦ ?_
      rw [OnePoint.coe_injective hEq] at hw
      linarith [Metric.mem_closedBall.mp hw]

private lemma disconnectedDessinSet_subset_union :
    disconnectedDessinSet ⊆ innerDiskProj ∪ outerRegionProj :=
  (Set.subset_compl_iff_disjoint_left.mpr
    disjoint_upperSeparatingCircle_disconnectedDessinSet).trans
    compl_upperSeparatingCircle_subset_union

/-- The real preimage locus $\Gamma = \widehat{\varphi}^{-1}(\mathbb{RP}^1)$ of $A / B$ is not
preconnected in $\mathbb{CP}^1$. -/
theorem not_isPreconnected_disconnectedDessinSet :
    ¬ IsPreconnected disconnectedDessinSet := by
  intro hpre
  obtain ⟨p, -, hp1, hp2⟩ := hpre innerDiskProj outerRegionProj isOpen_innerDiskProj
    isOpen_outerRegionProj disconnectedDessinSet_subset_union
    ⟨(Complex.I : OnePoint ℂ), coe_I_mem_disconnectedDessinSet, coe_I_mem_innerDiskProj⟩
    ⟨∞, infty_mem_disconnectedDessinSet, infty_mem_outerRegionProj⟩
  exact Set.disjoint_left.mp disjoint_innerDiskProj_outerRegionProj hp1 hp2

/-- The real preimage locus $\Gamma = \widehat{\varphi}^{-1}(\mathbb{RP}^1)$ of $A / B$ is
disconnected in $\mathbb{CP}^1$. -/
theorem not_isConnected_disconnectedDessinSet :
    ¬ IsConnected disconnectedDessinSet :=
  fun h ↦ not_isPreconnected_disconnectedDessinSet h.isPreconnected

/-- The pole $i \in \Gamma$ and the point $\infty \in \mathbb{RP}^1 \subseteq \Gamma$ lie in
distinct connected components of `disconnectedDessinSet`. -/
theorem connectedComponentIn_I_ne_infty_disconnectedDessinSet :
    connectedComponentIn disconnectedDessinSet (Complex.I : OnePoint ℂ) ≠
      connectedComponentIn disconnectedDessinSet ∞ := by
  intro hEq
  have hmemI : (Complex.I : OnePoint ℂ) ∈
      connectedComponentIn disconnectedDessinSet (Complex.I : OnePoint ℂ) :=
    mem_connectedComponentIn coe_I_mem_disconnectedDessinSet
  have hmemInf : (∞ : OnePoint ℂ) ∈
      connectedComponentIn disconnectedDessinSet (Complex.I : OnePoint ℂ) := by
    rw [hEq]
    exact mem_connectedComponentIn infty_mem_disconnectedDessinSet
  have hpre := isPreconnected_connectedComponentIn (F := disconnectedDessinSet)
    (x := (Complex.I : OnePoint ℂ))
  have hsub : connectedComponentIn disconnectedDessinSet (Complex.I : OnePoint ℂ) ⊆
      innerDiskProj ∪ outerRegionProj :=
    (connectedComponentIn_subset _ _).trans disconnectedDessinSet_subset_union
  obtain ⟨p, -, hp1, hp2⟩ := hpre innerDiskProj outerRegionProj isOpen_innerDiskProj
    isOpen_outerRegionProj hsub ⟨_, hmemI, coe_I_mem_innerDiskProj⟩
    ⟨∞, hmemInf, infty_mem_outerRegionProj⟩
  exact Set.disjoint_left.mp disjoint_innerDiskProj_outerRegionProj hp1 hp2

private lemma basePoint_mem_upperSeparatingCircle :
    ((Complex.I + 1 / 5 : ℂ) : OnePoint ℂ) ∈ upperSeparatingCircle := by
  refine ⟨Complex.I + 1 / 5, ?_, rfl⟩
  rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left]
  norm_num

/-- Connected component of the complement $\mathbb{CP}^1 \setminus \Gamma$ containing the
separating circle $\|z - i\| = 1 / 5$. -/
noncomputable def annularComplementComponent : Set (OnePoint ℂ) :=
  connectedComponentIn (disconnectedDessinSetᶜ) ((Complex.I + 1 / 5 : ℂ) : OnePoint ℂ)

lemma annularComplementComponent_def :
    annularComplementComponent =
      connectedComponentIn (disconnectedDessinSetᶜ)
        ((Complex.I + 1 / 5 : ℂ) : OnePoint ℂ) := (rfl)

/-- The complement component `annularComplementComponent` is open in $\mathbb{CP}^1$. -/
theorem isOpen_annularComplementComponent : IsOpen annularComplementComponent := by
  have _ := RealDessin.locallyConnectedSpace_onePointComplex
  exact isClosed_disconnectedDessinSet.isOpen_compl.connectedComponentIn

/-- The complement component `annularComplementComponent` is connected in $\mathbb{CP}^1$. -/
theorem isConnected_annularComplementComponent : IsConnected annularComplementComponent :=
  isConnected_connectedComponentIn_iff.mpr <|
    Set.disjoint_left.mp disjoint_upperSeparatingCircle_disconnectedDessinSet
      basePoint_mem_upperSeparatingCircle

/-- The entire circle `upperSeparatingCircle` lies inside the single connected component
`annularComplementComponent` of $\mathbb{CP}^1 \setminus \Gamma$. -/
theorem upperSeparatingCircle_subset_annularComplementComponent :
    upperSeparatingCircle ⊆ annularComplementComponent :=
  isConnected_upperSeparatingCircle.isPreconnected.subset_connectedComponentIn
    basePoint_mem_upperSeparatingCircle
    (Set.subset_compl_iff_disjoint_right.mpr
      disjoint_upperSeparatingCircle_disconnectedDessinSet)

private lemma disconnectedDessinSet_subset_compl_annular :
    disconnectedDessinSet ⊆ annularComplementComponentᶜ :=
  Set.subset_compl_comm.mp (connectedComponentIn_subset _ _)

private lemma compl_annular_subset_union :
    annularComplementComponentᶜ ⊆ innerDiskProj ∪ outerRegionProj :=
  (Set.compl_subset_compl.mpr upperSeparatingCircle_subset_annularComplementComponent).trans
    compl_upperSeparatingCircle_subset_union

/-- The complement $\mathbb{CP}^1 \setminus C_S$ of the connected component $C_S$ of
$\mathbb{CP}^1 \setminus \Gamma$ containing $\|z - i\| = 1 / 5$ is not preconnected. -/
theorem not_isPreconnected_compl_annularComplementComponent :
    ¬ IsPreconnected (annularComplementComponentᶜ) := by
  intro hpre
  obtain ⟨p, -, hp1, hp2⟩ := hpre innerDiskProj outerRegionProj isOpen_innerDiskProj
    isOpen_outerRegionProj compl_annular_subset_union
    ⟨(Complex.I : OnePoint ℂ),
      disconnectedDessinSet_subset_compl_annular coe_I_mem_disconnectedDessinSet,
      coe_I_mem_innerDiskProj⟩
    ⟨∞, disconnectedDessinSet_subset_compl_annular infty_mem_disconnectedDessinSet,
      infty_mem_outerRegionProj⟩
  exact Set.disjoint_left.mp disjoint_innerDiskProj_outerRegionProj hp1 hp2

/-- The complement $\mathbb{CP}^1 \setminus C_S$ of the connected component $C_S$ of
$\mathbb{CP}^1 \setminus \Gamma$ containing $\|z - i\| = 1 / 5$ is disconnected. -/
theorem not_isConnected_compl_annularComplementComponent :
    ¬ IsConnected (annularComplementComponentᶜ) :=
  fun h ↦ not_isPreconnected_compl_annularComplementComponent h.isPreconnected

/-- The pole $i$ inside $\|z - i\| < 1 / 5$ and the point $\infty \in \mathbb{RP}^1$ outside
$\|z - i\| > 1 / 5$ lie in distinct connected components of $\mathbb{CP}^1 \setminus C_S$. -/
theorem connectedComponentIn_compl_annularComplementComponent_ne :
    connectedComponentIn (annularComplementComponentᶜ) (Complex.I : OnePoint ℂ) ≠
      connectedComponentIn (annularComplementComponentᶜ) ∞ := by
  intro hEq
  have hI : (Complex.I : OnePoint ℂ) ∈ annularComplementComponentᶜ :=
    disconnectedDessinSet_subset_compl_annular coe_I_mem_disconnectedDessinSet
  have hInf : (∞ : OnePoint ℂ) ∈ annularComplementComponentᶜ :=
    disconnectedDessinSet_subset_compl_annular infty_mem_disconnectedDessinSet
  have hmemI : (Complex.I : OnePoint ℂ) ∈
      connectedComponentIn (annularComplementComponentᶜ) (Complex.I : OnePoint ℂ) :=
    mem_connectedComponentIn hI
  have hmemInf : (∞ : OnePoint ℂ) ∈
      connectedComponentIn (annularComplementComponentᶜ) (Complex.I : OnePoint ℂ) := by
    rw [hEq]
    exact mem_connectedComponentIn hInf
  have hpre := isPreconnected_connectedComponentIn (F := annularComplementComponentᶜ)
    (x := (Complex.I : OnePoint ℂ))
  have hsub : connectedComponentIn (annularComplementComponentᶜ) (Complex.I : OnePoint ℂ) ⊆
      innerDiskProj ∪ outerRegionProj :=
    (connectedComponentIn_subset _ _).trans compl_annular_subset_union
  obtain ⟨p, -, hp1, hp2⟩ := hpre innerDiskProj outerRegionProj isOpen_innerDiskProj
    isOpen_outerRegionProj hsub ⟨_, hmemI, coe_I_mem_innerDiskProj⟩
    ⟨∞, hmemInf, infty_mem_outerRegionProj⟩
  exact Set.disjoint_left.mp disjoint_innerDiskProj_outerRegionProj hp1 hp2

end Papers.arxiv_2409_01651
