module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentino Smaldore, Corrado Zanella,
   Ferdinando Zullo, "New scattered linearized quadrinomials", arXiv:2402.14742,
   https://arxiv.org/abs/2402.14742, DOI: https://doi.org/10.1016/j.laa.2024.08.012. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14742.Defs
public import Papers.arxiv_2402_14742.PartiallyScattered
public import Papers.arxiv_2402_14742.Nonequivalence

import PaperLib.Data.Nat.PowGcd
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic

/-!
# Section 4 (Part 2): Trace Adjoints, $\mathrm{\Gamma L}$-Class, Main Theorem (`arXiv:2402.14742`)

This module formalizes the second half of Section 4 (`main.tex`,
lines 787–868) of Smaldore, Zanella, and Zullo, *"New scattered linearized quadrinomials"*
(`arXiv:2402.14742v1`):

* Equation (790) (`traceAdjoint_quadrinomialMap_eq`): $\varphi_{m,q}^\top = \phi_{m^{q^{t-1}}}$
  for $m \in \mathbb{F}_{q^t}$.
* Repaired Proposition 4.4: exact characterization
  `gammaLEquiv_adjointCompanionMap_iff`, non-diagonal criterion
  `not_gammaLEquiv_adjointCompanionMap_of_ne_zero`, universal anti-diagonal equivalence
  `gammaLEquiv_adjointCompanionMap_inv`, and compiling genuine-carrier counterexample and
  refutation `counterexample_prop_p_class_adjoint`, `disproof_prop_p_class`, and
  `nonvacuous_prop_p_class_standing` over $\mathbb{F}_{3^{12}} / \mathbb{F}_3$ ($t = 6 > 4$).
* Repaired Theorem 4.5 (`two_le_gammaLClass_quadrinomialMap`) and existence
  `exists_scattered_new_and_two_le_gammaLClass` when $(t \text{ even}, q > 3)$ or
  $(t \text{ odd}, q > 5, q \ne 9)$.
* Proposition 4.6 (`\label{prop:unpub}`, `gammaLEquiv_traceAdjoint`):
  $f \sim_{\mathrm{\Gamma L}} g \implies f^\top \sim_{\mathrm{\Gamma L}} g^\top$.
* **Theorem 4.7** (`exists_scattered_quadrinomialMap_not_previouslyKnown`):
  existence of scattered $\varphi_{m,q}$ not $\mathrm{\Gamma L}$-equivalent to any previously
  known scattered polynomial in families $(i)$–$(iii)$ for all $t > 4$ with
  $(t \text{ even}, q > 3)$ or $(t \text{ odd}, q > 5)$, with cardinality bound
  `ncard_skewPowerSet_union_norm_one_lt` and concrete non-vacuity witnesses on
  $\mathbb{F}_{5^{12}} / \mathbb{F}_5$ ($t = 6$) and $\mathbb{F}_{7^{10}} / \mathbb{F}_7$ ($t = 5$).
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2402_14742

/-! ### 1. Equation (790) and Proposition 4.6 -/

section AdjointFormulaAndProp46

private lemma frobeniusIter_traceAdjoint_smul {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {t i : ℕ} (hn : Module.finrank F E = 2 * t) (hi : i ≤ 2 * t) (c : E) :
    (c • FiniteField.frobeniusIterLinearMap F E i).traceAdjoint =
      (c ^ (Nat.card F ^ (2 * t - i))) •
        FiniteField.frobeniusIterLinearMap F E (2 * t - i) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  refine LinearMap.traceAdjoint_monomial_pow_of_le c (hn ▸ hi) (fun x ↦ ?_) (fun x ↦ ?_)
  · simp [smul_eq_mul]
  · simp [hn, smul_eq_mul]

/-- **Equation (790)** (`main.tex`, lines 788–792): for $t \ge 2$, $[E : F] = 2t$, and
$m \in \mathbb{F}_{q^t}$, $\varphi_{m,q}^\top = \phi_{m^{q^{t-1}}}$. -/
theorem traceAdjoint_quadrinomialMap_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {t : ℕ} (ht : 2 ≤ t) (hn : Module.finrank F E = 2 * t) {m : E}
    (hm : m ∈ midField F E t) :
    (quadrinomialMap F E t 1 m).traceAdjoint =
      adjointCompanionMap F E t (m ^ (Nat.card F ^ (t - 1))) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hq : quadrinomialMap F E t 1 m =
      (1 : E) • FiniteField.frobeniusIterLinearMap F E (t - 1) +
      (1 : E) • FiniteField.frobeniusIterLinearMap F E (2 * t - 1) +
      m • FiniteField.frobeniusIterLinearMap F E 1 -
      m • FiniteField.frobeniusIterLinearMap F E (t + 1) := by
    ext x
    simp [quadrinomialMap_apply, LinearMap.add_apply, LinearMap.sub_apply, smul_eq_mul]; ring
  have hm2t : m ^ (Nat.card F ^ (2 * t - 1)) = m ^ (Nat.card F ^ (t - 1)) := by
    rw [show 2 * t - 1 = t + (t - 1) by omega, pow_add (Nat.card F), pow_mul, mem_midField.mp hm]
  rw [hq, LinearMap.traceAdjoint_sub, LinearMap.traceAdjoint_add, LinearMap.traceAdjoint_add,
    frobeniusIter_traceAdjoint_smul hn (by omega) 1,
    frobeniusIter_traceAdjoint_smul hn (by omega) 1,
    frobeniusIter_traceAdjoint_smul hn (by omega) m,
    frobeniusIter_traceAdjoint_smul hn (by omega) m]
  rw [show 2 * t - (t - 1) = t + 1 by omega, show 2 * t - (2 * t - 1) = 1 by omega,
    show 2 * t - (t + 1) = t - 1 by omega, one_pow, hm2t]
  ext x
  simp only [adjointCompanionMap_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, FiniteField.frobeniusIterLinearMap_apply, one_smul, smul_eq_mul]
  ring

/-- **Proposition 4.6** (`main.tex`, lines 829–831):
if $f, g : E \to_F E$ are $\mathrm{\Gamma L}_2(E)$-equivalent, so are $f^\top$ and $g^\top$. -/
theorem gammaLEquiv_traceAdjoint {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {f g : E →ₗ[F] E} (h : f.GammaLEquiv g) :
    f.traceAdjoint.GammaLEquiv g.traceAdjoint :=
  h.traceAdjoint

end AdjointFormulaAndProp46

/-! ### 2. Repaired Proposition 4.4 and Exact Characterization -/

section AdjointCompanionCriterion

private def evalCoeff' {E : Type*} [Ring E] (n : ℕ) (terms : List (ℕ × E)) (i : ℕ) : E :=
  (terms.map fun p ↦ if p.1 % n = i % n then p.2 else 0).sum

private noncomputable def compBlockTerms (F : Type*) {E : Type*} [Ring E]
    (t E₀ : ℕ) (w a b e : E) : List (ℕ × E) :=
  [(E₀, w * a ^ (Nat.card F ^ E₀)), (E₀ + (t - 1), w * b ^ (Nat.card F ^ E₀)),
   (E₀ + (2 * t - 1), w * b ^ (Nat.card F ^ E₀)), (E₀ + 1, w * (b * e) ^ (Nat.card F ^ E₀)),
   (E₀ + (t + 1), -(w * (b * e) ^ (Nat.card F ^ E₀)))]

private def rhsTerms' {E : Type*} [Ring E] (t : ℕ) (c d e : E) : List (ℕ × E) :=
  [(0, c), (t - 1, d), (2 * t - 1, d), (1, d * e), (t + 1, -(d * e))]

private lemma add_mod_eq_ite' {a k m : ℕ} (hk : k < m) :
    (a + k) % m = if a % m + k < m then a % m + k else a % m + k - m := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt hk]; split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have := Nat.mod_lt a (by omega : 0 < m)
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma mod_add_eq_iff' {n a k i : ℕ} (ha : a < n) (hk : k < n) (hi : i < n) :
    (a + k) % n = i ↔ a + k = i ∨ a + k = n + i := by
  rw [add_mod_eq_ite' hk, Nat.mod_eq_of_lt ha]; split_ifs <;> omega

private lemma sum_evalCoeff'_mul_pow {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (terms : List (ℕ × E)) (z : E) :
    ∑ i : Fin (Module.finrank F E), evalCoeff' (Module.finrank F E) terms i.1 *
      z ^ (Nat.card F ^ i.1) = (terms.map fun p ↦ p.2 * z ^ (Nat.card F ^ p.1)).sum := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  induction terms with
  | nil => simp [evalCoeff']
  | cons p ps ih =>
    simp only [evalCoeff', List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib] at ih ⊢
    rw [ih]; congr 1
    let idx : Fin (Module.finrank F E) := ⟨p.1 % _, Nat.mod_lt _ Module.finrank_pos⟩
    refine (Finset.sum_eq_single idx (fun i _ hi ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ idx) h)).trans
      (by simp [idx, FiniteField.pow_natCard_pow_mod_finrank p.1 z])
    simp [show p.1 % Module.finrank F E ≠ i.1 % Module.finrank F E from fun h ↦
      hi (Fin.ext (by rw [Nat.mod_eq_of_lt i.2] at h; exact h.symm))]

private lemma evalCoeff'_eq_of_forall_sum_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {t : ℕ} (hn : Module.finrank F E = 2 * t) (lhs rhs : List (ℕ × E))
    (h : ∀ z : E, (lhs.map fun p ↦ p.2 * z ^ (Nat.card F ^ p.1)).sum =
      (rhs.map fun p ↦ p.2 * z ^ (Nat.card F ^ p.1)).sum) (i : ℕ) :
    evalCoeff' (2 * t) lhs i = evalCoeff' (2 * t) rhs i := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hc := FiniteField.eq_zero_of_forall_sum_frobeniusIter_eq_zero (F := F) (E := E)
    (Nat.coprime_one_left _) (fun j : Fin (Module.finrank F E) ↦
      evalCoeff' (Module.finrank F E) lhs j.1 - evalCoeff' (Module.finrank F E) rhs j.1)
    fun z ↦ by
      simp only [one_mul, sub_mul, Finset.sum_sub_distrib, sum_evalCoeff'_mul_pow, h z, sub_self]
  simpa only [evalCoeff', hn, Nat.mod_mod] using
    sub_eq_zero.mp (congrFun hc ⟨i % Module.finrank F E, Nat.mod_lt i Module.finrank_pos⟩)

private lemma compBlockTerms_sum_eq {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (t E₀ : ℕ) (w a b e z : E) :
    w * (a * z + b * quadrinomialMap F E t 1 e z) ^ (Nat.card F ^ E₀) =
      ((compBlockTerms F t E₀ w a b e).map fun p ↦ p.2 * z ^ (Nat.card F ^ p.1)).sum := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hf := map_add (FiniteField.frobeniusIterLinearMap F E E₀)
  have hs := map_sub (FiniteField.frobeniusIterLinearMap F E E₀)
  simp only [FiniteField.frobeniusIterLinearMap_apply] at hf hs
  rw [quadrinomialMap_apply, one_mul, hf, mul_pow, mul_pow, hf, hf, mul_pow, hs]
  simp only [compBlockTerms, mul_pow, ← pow_mul, ← pow_add, one_mul, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rw [add_comm (t - 1) E₀, add_comm (2 * t - 1) E₀, add_comm 1 E₀, add_comm (t + 1) E₀]; ring

private lemma rhsTerms'_sum_eq {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (t : ℕ) (c d e z : E) :
    c * z + d * quadrinomialMap F E t 1 e z =
      ((rhsTerms' t c d e).map fun p ↦ p.2 * z ^ (Nat.card F ^ p.1)).sum := by
  simp only [rhsTerms', quadrinomialMap_apply, one_mul, pow_zero, pow_one, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring

private lemma evalCoeff'_compBlock {F E : Type*} [Ring E]
    {t E₀ i : ℕ} (hE : E₀ < 2 * t) (hi : i < 2 * t) (ht : 2 ≤ t) (w a b e : E) :
    evalCoeff' (2 * t) (compBlockTerms F t E₀ w a b e) i =
      (if E₀ = i then w * a ^ (Nat.card F ^ E₀) else 0) +
      ((if E₀ + (t - 1) = i ∨ E₀ + (t - 1) = 2 * t + i then w * b ^ (Nat.card F ^ E₀) else 0) +
      ((if E₀ + (2 * t - 1) = i ∨ E₀ + (2 * t - 1) = 2 * t + i then
        w * b ^ (Nat.card F ^ E₀) else 0) +
      ((if E₀ + 1 = i ∨ E₀ + 1 = 2 * t + i then w * (b * e) ^ (Nat.card F ^ E₀) else 0) +
      if E₀ + (t + 1) = i ∨ E₀ + (t + 1) = 2 * t + i then
        -(w * (b * e) ^ (Nat.card F ^ E₀)) else 0))) := by
  simp only [evalCoeff', compBlockTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Nat.mod_eq_of_lt hE, Nat.mod_eq_of_lt hi,
    mod_add_eq_iff' hE (by omega : t - 1 < 2 * t) hi,
    mod_add_eq_iff' hE (by omega : 2 * t - 1 < 2 * t) hi,
    mod_add_eq_iff' hE (by omega : 1 < 2 * t) hi,
    mod_add_eq_iff' hE (by omega : t + 1 < 2 * t) hi]

private lemma frob_inj {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E] (k : ℕ)
    {x y : E} (h : x ^ (Nat.card F ^ k) = y ^ (Nat.card F ^ k)) : x = y := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hs := map_sub (FiniteField.frobeniusIterLinearMap F E k) x y
  simp only [FiniteField.frobeniusIterLinearMap_apply] at hs
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by rw [hs, h, sub_self]))

private lemma evalCoeff'_companion_eqs {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 4 < t)
    (hn : Module.finrank F E = 2 * t) {a b c d e μ : E} (he : e ∈ midField F E t) (he0 : e ≠ 0)
    (hforall : ∀ z : E, adjointCompanionMap F E t μ (a * z + b * quadrinomialMap F E t 1 e z) =
      c * z + d * quadrinomialMap F E t 1 e z) :
    a ∈ skewSubspace F E t ∧ b ∈ midField F E t ∧
      (a ≠ 0 → d = e⁻¹ * a ^ Nat.card F ∧ μ * e * a ^ (Nat.card F ^ (t - 1)) = -(a ^ Nat.card F)) ∧
      (a = 0 → d = 0) ∧
      μ * e ^ (Nat.card F ^ (t - 1)) * b ^ (Nat.card F ^ (t - 1)) = b ^ Nat.card F ∧
      c = 4 * b ^ Nat.card F := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have h2E : (2 : E) ≠ 0 := two_ne_zero_ext (F := F) hchar
  let lhs := compBlockTerms F t 1 1 a b e ++ compBlockTerms F t (t + 1) 1 a b e ++
    compBlockTerms F t (2 * t - 1) μ a b e ++ compBlockTerms F t (t - 1) (-μ) a b e
  have hcoeff (i : ℕ) : evalCoeff' (2 * t) lhs i = evalCoeff' (2 * t) (rhsTerms' t c d e) i := by
    refine evalCoeff'_eq_of_forall_sum_eq hn _ _ (fun z ↦ ?_) i
    simp only [lhs, List.map_append, List.sum_append, ← compBlockTerms_sum_eq, ← rhsTerms'_sum_eq]
    have hfz := hforall z
    rw [adjointCompanionMap_apply] at hfz
    linear_combination hfz
  have hcomp_eval (i : ℕ) : evalCoeff' (2 * t) lhs i =
      evalCoeff' (2 * t) (compBlockTerms F t 1 1 a b e) i +
      evalCoeff' (2 * t) (compBlockTerms F t (t + 1) 1 a b e) i +
      evalCoeff' (2 * t) (compBlockTerms F t (2 * t - 1) μ a b e) i +
      evalCoeff' (2 * t) (compBlockTerms F t (t - 1) (-μ) a b e) i := by
    simp only [lhs, evalCoeff', List.map_append, List.sum_append]
  have hrhs_eval (i : ℕ) : evalCoeff' (2 * t) (rhsTerms' t c d e) i =
      (if 0 = i % (2 * t) then c else 0) + (if (t - 1) = i % (2 * t) then d else 0) +
      (if (2 * t - 1) = i % (2 * t) then d else 0) + (if 1 = i % (2 * t) then d * e else 0) +
      (if (t + 1) = i % (2 * t) then -(d * e) else 0) := by
    simp only [evalCoeff', rhsTerms', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Nat.mod_eq_of_lt (by omega : 0 < 2 * t),
      Nat.mod_eq_of_lt (by omega : t - 1 < 2 * t),
      Nat.mod_eq_of_lt (by omega : 2 * t - 1 < 2 * t),
      Nat.mod_eq_of_lt (by omega : 1 < 2 * t),
      Nat.mod_eq_of_lt (by omega : t + 1 < 2 * t)]; ring
  have hc_i (i : ℕ) (hi : i < 2 * t) :
      evalCoeff' (2 * t) (compBlockTerms F t 1 1 a b e) i +
      evalCoeff' (2 * t) (compBlockTerms F t (t + 1) 1 a b e) i +
      evalCoeff' (2 * t) (compBlockTerms F t (2 * t - 1) μ a b e) i +
      evalCoeff' (2 * t) (compBlockTerms F t (t - 1) (-μ) a b e) i =
        (if 0 = i then c else 0) + (if (t - 1) = i then d else 0) +
        (if (2 * t - 1) = i then d else 0) + (if 1 = i then d * e else 0) +
        (if (t + 1) = i then -(d * e) else 0) := by
    have h := (hcomp_eval i).symm.trans ((hcoeff i).trans (hrhs_eval i))
    rwa [Nat.mod_eq_of_lt hi] at h
  have eq1 := hc_i 1 (by omega); have eqt1 := hc_i (t + 1) (by omega)
  have eqtm1 := hc_i (t - 1) (by omega); have eq2 := hc_i 2 (by omega)
  have eqt := hc_i t (by omega); have eq0 := hc_i 0 (by omega)
  simp (disch := omega) only [evalCoeff'_compBlock, true_or, ite_true, ite_eq_left, ite_eq_right,
    zero_add, add_zero, one_mul, neg_mul, pow_one] at eq1 eqt1 eqtm1 eq2 eqt eq0
  have ha_pow : a ^ (Nat.card F ^ (t + 1)) = -(a ^ Nat.card F) := by rw [eqt1, eq1]
  have haW : a ∈ skewSubspace F E t := by
    rw [mem_skewSubspace_iff_pow_eq_neg]; apply frob_inj (F := F) 1
    rw [← pow_mul, ← pow_add, pow_one, ha_pow,
      ((odd_and_three_le_natCard (F := F) (E := E) hchar).1.neg_pow a).symm]
  have he_t1 : e ^ (Nat.card F ^ (t + 1)) = e ^ Nat.card F := by
    rw [pow_add (Nat.card F), pow_mul, mem_midField.mp he, pow_one]
  have he_2tm1 : e ^ (Nat.card F ^ (2 * t - 1)) = e ^ (Nat.card F ^ (t - 1)) := by
    rw [show 2 * t - 1 = t + (t - 1) by omega, pow_add (Nat.card F), pow_mul, mem_midField.mp he]
  have hbM : b ∈ midField F E t := by
    rw [mem_midField]; apply frob_inj (F := F) 1
    have hmul0 : (b ^ Nat.card F - b ^ (Nat.card F ^ (t + 1))) * e ^ Nat.card F = 0 := by
      have hsub := eq2; rw [mul_pow, mul_pow, he_t1] at hsub; linear_combination hsub
    have hsub0 : b ^ Nat.card F = b ^ (Nat.card F ^ (t + 1)) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right (pow_ne_zero _ he0))
    rw [← pow_mul, ← pow_add, ← hsub0, pow_one]
  have hb_t1 : b ^ (Nat.card F ^ (t + 1)) = b ^ Nat.card F := by
    rw [pow_add (Nat.card F), pow_mul, mem_midField.mp hbM, pow_one]
  have hb_2tm1 : b ^ (Nat.card F ^ (2 * t - 1)) = b ^ (Nat.card F ^ (t - 1)) := by
    rw [show 2 * t - 1 = t + (t - 1) by omega, pow_add (Nat.card F), pow_mul, mem_midField.mp hbM]
  have hbt : μ * e ^ (Nat.card F ^ (t - 1)) * b ^ (Nat.card F ^ (t - 1)) = b ^ Nat.card F := by
    rw [mul_pow, mul_pow, hb_t1, hb_2tm1, he_2tm1] at eqt
    exact mul_left_cancel₀ h2E (by linear_combination -eqt)
  have hc_val : c = 4 * b ^ Nat.card F := by
    rw [mul_pow, mul_pow, hb_t1, hb_2tm1, he_2tm1] at eq0
    calc c = 2 * b ^ Nat.card F +
            2 * (μ * e ^ (Nat.card F ^ (t - 1)) * b ^ (Nat.card F ^ (t - 1))) := by
          linear_combination -eq0
      _ = 4 * b ^ Nat.card F := by rw [hbt]; ring
  refine ⟨haW, hbM, fun _ ↦ ⟨?_, ?_⟩, fun ha0 ↦ ?_, hbt, hc_val⟩
  · rw [eq1, mul_comm d e, inv_mul_cancel_left₀ he0]
  · linear_combination -e * eqtm1 + eq1
  · rw [ha0, zero_pow Nat.card_pos.ne'] at eq1
    exact (mul_eq_zero.mp eq1.symm).resolve_right he0

private lemma gammaLEquiv_adjoint_of_witness {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 4 < t)
    (hn : Module.finrank F E = 2 * t) {m μ a b : E} (hm : m ∈ midField F E t) (hm0 : m ≠ 0)
    (τ : RingAut E) (haW : a ∈ skewSubspace F E t) (hbM : b ∈ midField F E t)
    (ha_rel : a ≠ 0 → μ * τ m * a ^ (Nat.card F ^ (t - 1)) = -(a ^ Nat.card F))
    (hb_rel : b ≠ 0 → μ * (τ m) ^ (Nat.card F ^ (t - 1)) * b ^ (Nat.card F ^ (t - 1)) =
      b ^ Nat.card F)
    (hdet_expr : a * ((τ m)⁻¹ * a ^ Nat.card F) - b * (4 * b ^ Nat.card F) ≠ 0) :
    (quadrinomialMap F E t 1 m).GammaLEquiv (adjointCompanionMap F E t μ) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hqo := (odd_and_three_le_natCard (F := F) (E := E) hchar).1
  set e := τ m; have he0 : e ≠ 0 := fun h0 ↦ hm0 (τ.injective (h0.trans (map_zero τ).symm))
  have heM : e ∈ midField F E t := by
    rw [mem_midField]; dsimp [e]; rw [← map_pow, mem_midField.mp hm]
  set d := e⁻¹ * a ^ Nat.card F; set c := 4 * b ^ Nat.card F
  let M : Matrix (Fin 2) (Fin 2) E := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d
  have hdet : M.det ≠ 0 := by rw [Matrix.det_fin_two]; simpa [M, c, d] using hdet_expr
  refine LinearMap.gammaLEquiv_iff_forall.mpr ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, τ,
    fun x ↦ ?_⟩
  have hτ : τ (quadrinomialMap F E t 1 m x) = quadrinomialMap F E t 1 e (τ x) := by
    simp [e, quadrinomialMap_apply]
  change adjointCompanionMap F E t μ (a * τ x + b * τ (quadrinomialMap F E t 1 m x)) =
    c * τ x + d * τ (quadrinomialMap F E t 1 m x)
  rw [hτ]
  set z := τ x; set z₁ := projMid F E t z; set z₂ := projSkew F E t z
  have hz₁ := projMid_mem_midField hn z; have hz₂ := projSkew_mem_skewSubspace hn z
  have hz_eq : z = z₁ + z₂ := (projMid_add_projSkew hchar t z).symm
  have hquad_z : quadrinomialMap F E t 1 e z =
      2 * z₁ ^ (Nat.card F ^ (t - 1)) + 2 * e * z₂ ^ Nat.card F := by
    conv_lhs => rw [hz_eq]
    rw [quadrinomialMap_add_decomp (by omega) hn odd_one e hz₁ hz₂, one_mul, pow_one]
  set y := a * z + b * quadrinomialMap F E t 1 e z
  set y₁ := b * (2 * z₁ ^ (Nat.card F ^ (t - 1))) + a * z₂
  set y₂ := a * z₁ + b * (2 * e * z₂ ^ Nat.card F)
  have hy_eq : y = y₁ + y₂ := by dsimp [y, y₁, y₂]; rw [hquad_z]; nth_rw 1 [hz_eq]; ring
  have hy₁M : y₁ ∈ midField F E t := by
    refine (midField F E t).add_mem ((midField F E t).mul_mem hbM ?_)
      (mul_mem_midField_of_mem_skewSubspace haW hz₂)
    exact (midField F E t).mul_mem
      (map_ofNat (algebraMap F E) 2 ▸ (midField F E t).algebraMap_mem 2)
      (by rw [mem_midField, ← pow_mul, mul_comm (Nat.card F ^ _), pow_mul, mem_midField.mp hz₁])
  have hy₂W : y₂ ∈ skewSubspace F E t := by
    refine (skewSubspace F E t).add_mem
      (mul_comm z₁ a ▸ mul_mem_skewSubspace_of_mem_midField hz₁ haW)
      (mul_mem_skewSubspace_of_mem_midField hbM ?_)
    have hz₂_q : z₂ ^ Nat.card F ∈ skewSubspace F E t := by
      simpa only [pow_one] using pow_natCard_pow_mem_skewSubspace hz₂ 1
    exact mul_mem_skewSubspace_of_mem_midField
      ((midField F E t).mul_mem
        (map_ofNat (algebraMap F E) 2 ▸ (midField F E t).algebraMap_mem 2) heM) hz₂_q
  have hadj_y : adjointCompanionMap F E t μ y =
      2 * y₁ ^ Nat.card F - 2 * μ * y₂ ^ (Nat.card F ^ (t - 1)) := by
    have hadd_mid : ∀ {w : E}, w ∈ midField F E t →
        w ^ (Nat.card F ^ 1) + w ^ (Nat.card F ^ (t + 1)) = 2 * w ^ Nat.card F ∧
        w ^ (Nat.card F ^ (2 * t - 1)) - w ^ (Nat.card F ^ (t - 1)) = 0 := fun {w} hw ↦ by
      rw [pow_one, pow_add (Nat.card F), pow_mul, mem_midField.mp hw, pow_one, ← two_mul,
        show 2 * t - 1 = t + (t - 1) by omega, pow_add (Nat.card F), pow_mul, mem_midField.mp hw,
        sub_self]; exact ⟨rfl, rfl⟩
    have hadd_skew : ∀ {w : E}, w ∈ skewSubspace F E t →
        w ^ (Nat.card F ^ 1) + w ^ (Nat.card F ^ (t + 1)) = 0 ∧
        w ^ (Nat.card F ^ (2 * t - 1)) - w ^ (Nat.card F ^ (t - 1)) =
          -(2 * w ^ (Nat.card F ^ (t - 1))) := fun {w} hw ↦ by
      have hw1 : w ^ (Nat.card F ^ (t + 1)) = -(w ^ (Nat.card F ^ 1)) := by
        rw [pow_add (Nat.card F), pow_mul, mem_skewSubspace_iff_pow_eq_neg.mp hw,
          neg_eq_neg_one_mul, mul_pow, (hqo.pow).neg_one_pow, neg_one_mul]
      have hw2 : w ^ (Nat.card F ^ (2 * t - 1)) = -(w ^ (Nat.card F ^ (t - 1))) := by
        rw [show 2 * t - 1 = t + (t - 1) by omega, pow_add (Nat.card F), pow_mul,
          mem_skewSubspace_iff_pow_eq_neg.mp hw, neg_eq_neg_one_mul, mul_pow,
          (hqo.pow).neg_one_pow, neg_one_mul]
      rw [hw1, hw2, add_neg_cancel]; refine ⟨rfl, by ring⟩
    rw [hy_eq, map_add, adjointCompanionMap_apply, adjointCompanionMap_apply, (hadd_mid hy₁M).1,
      (hadd_mid hy₁M).2, (hadd_skew hy₂W).1, (hadd_skew hy₂W).2]; ring
  have hy₁_pow : y₁ ^ Nat.card F =
      2 * b ^ Nat.card F * z₁ + a ^ Nat.card F * z₂ ^ Nat.card F := by
    have hf := map_add (FiniteField.frobeniusIterLinearMap F E 1)
      (b * (2 * z₁ ^ (Nat.card F ^ (t - 1)))) (a * z₂)
    simp only [FiniteField.frobeniusIterLinearMap_apply, pow_one] at hf
    have h2q : (2 : E) ^ Nat.card F = 2 := by
      have h2 := mem_frobeniusSubfield.mp
        (map_ofNat (algebraMap F E) 2 ▸ (frobeniusSubfield F E 1).algebraMap_mem 2)
      rwa [pow_one] at h2
    rw [hf, mul_pow, mul_pow, mul_pow, h2q, ← pow_mul, ← pow_succ,
      show t - 1 + 1 = t by omega, mem_midField.mp hz₁]; ring
  have hy₂_pow : y₂ ^ (Nat.card F ^ (t - 1)) =
      a ^ (Nat.card F ^ (t - 1)) * z₁ ^ (Nat.card F ^ (t - 1)) -
        2 * b ^ (Nat.card F ^ (t - 1)) * e ^ (Nat.card F ^ (t - 1)) * z₂ := by
    have hf := map_add (FiniteField.frobeniusIterLinearMap F E (t - 1))
      (a * z₁) (b * (2 * e * z₂ ^ Nat.card F))
    simp only [FiniteField.frobeniusIterLinearMap_apply] at hf
    have h2q : (2 : E) ^ (Nat.card F ^ (t - 1)) = 2 := mem_frobeniusSubfield.mp
      (map_ofNat (algebraMap F E) 2 ▸ (frobeniusSubfield F E (t - 1)).algebraMap_mem 2)
    rw [hf, mul_pow, mul_pow, mul_pow, mul_pow, h2q, ← pow_mul, ← pow_succ',
      show t - 1 + 1 = t by omega, mem_skewSubspace_iff_pow_eq_neg.mp hz₂]; ring
  have hde_step : a ^ Nat.card F = d * e := by
    change a ^ Nat.card F = (e⁻¹ * a ^ Nat.card F) * e
    rw [mul_right_comm, inv_mul_cancel₀ he0, one_mul]
  have ha_step : -(2 * μ * a ^ (Nat.card F ^ (t - 1))) = 2 * d := by
    by_cases ha0 : a = 0
    · simp [ha0, d, zero_pow (Nat.pos_of_ne_zero (pow_ne_zero (t - 1) Nat.card_pos.ne')).ne',
        zero_pow Nat.card_pos.ne']
    · apply mul_right_cancel₀ he0
      rw [mul_assoc 2 d e, ← hde_step]; linear_combination -2 * ha_rel ha0
  have hb_step : 4 * μ * e ^ (Nat.card F ^ (t - 1)) * b ^ (Nat.card F ^ (t - 1)) = c := by
    by_cases hb0 : b = 0
    · simp [hb0, c, zero_pow (Nat.pos_of_ne_zero (pow_ne_zero (t - 1) Nat.card_pos.ne')).ne',
        zero_pow Nat.card_pos.ne']
    · dsimp [c]; linear_combination 4 * hb_rel hb0
  rw [hadj_y, hy₁_pow, hy₂_pow, hquad_z, hz_eq]
  calc 2 * (2 * b ^ Nat.card F * z₁ + a ^ Nat.card F * z₂ ^ Nat.card F) -
        2 * μ * (a ^ (Nat.card F ^ (t - 1)) * z₁ ^ (Nat.card F ^ (t - 1)) -
          2 * b ^ (Nat.card F ^ (t - 1)) * e ^ (Nat.card F ^ (t - 1)) * z₂)
      = (4 * b ^ Nat.card F) * z₁ +
        (4 * μ * e ^ (Nat.card F ^ (t - 1)) * b ^ (Nat.card F ^ (t - 1))) * z₂ +
        (-(2 * μ * a ^ (Nat.card F ^ (t - 1)))) * z₁ ^ (Nat.card F ^ (t - 1)) +
        2 * a ^ Nat.card F * z₂ ^ Nat.card F := by ring
    _ = c * z₁ + c * z₂ + (2 * d) * z₁ ^ (Nat.card F ^ (t - 1)) +
        2 * (d * e) * z₂ ^ Nat.card F := by rw [hb_step, ha_step, hde_step]
    _ = c * (z₁ + z₂) + d * (2 * z₁ ^ (Nat.card F ^ (t - 1)) + 2 * e * z₂ ^ Nat.card F) := by
        ring

/-- **Repaired Proposition 4.4, sharp `iff` characterization** (`main.tex`,
lines 793–821; see `README.md#formalization-notes` Item 2): for odd characteristic, $t > 4$,
$[E : F] = 2t$, and
$m \in \mathbb{F}_{q^t}^*$, $\varphi_{m,q}$ is $\mathrm{\Gamma L}$-equivalent to $\phi_\mu$ iff
some $(a, b) \in W \times \mathbb{F}_{q^t}$ and $\tau \in \mathrm{Aut}(E)$ satisfy the exact
diagonal/anti-diagonal/coupled matrix conditions. -/
theorem gammaLEquiv_adjointCompanionMap_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 4 < t)
    (hn : Module.finrank F E = 2 * t) {m μ : E} (hm : m ∈ midField F E t) (hm0 : m ≠ 0) :
    (quadrinomialMap F E t 1 m).GammaLEquiv (adjointCompanionMap F E t μ) ↔
      ∃ (τ : RingAut E) (a b : E), a ∈ skewSubspace F E t ∧ b ∈ midField F E t ∧
        (a ≠ 0 → μ * τ m * a ^ (Nat.card F ^ (t - 1)) = -(a ^ Nat.card F)) ∧
        (b ≠ 0 → μ * (τ m) ^ (Nat.card F ^ (t - 1)) * b ^ (Nat.card F ^ (t - 1)) =
          b ^ Nat.card F) ∧
        a * ((τ m)⁻¹ * a ^ Nat.card F) - b * (4 * b ^ Nat.card F) ≠ 0 := by
  refine ⟨fun heq ↦ ?_, fun ⟨τ, a, b, haW, hbM, ha_rel, hb_rel, hdet⟩ ↦
    gammaLEquiv_adjoint_of_witness hchar ht hn hm hm0 τ haW hbM ha_rel hb_rel hdet⟩
  rw [LinearMap.gammaLEquiv_iff_forall] at heq; obtain ⟨M, τ, hforall⟩ := heq
  set a := M.1 0 0; set b := M.1 0 1; set c := M.1 1 0; set d := M.1 1 1; set e := τ m
  have hdet : a * d - b * c ≠ 0 := by
    rw [← Matrix.det_fin_two M.1]; exact Units.ne_zero (Matrix.GeneralLinearGroup.det M)
  have hfor_z : ∀ z : E, adjointCompanionMap F E t μ (a * z + b * quadrinomialMap F E t 1 e z) =
      c * z + d * quadrinomialMap F E t 1 e z := fun z ↦ by
    have hτ : τ (quadrinomialMap F E t 1 m (τ.symm z)) = quadrinomialMap F E t 1 e z := by
      simp [e, quadrinomialMap_apply]
    simpa only [τ.apply_symm_apply, hτ] using hforall (τ.symm z)
  have heM : e ∈ midField F E t := by
    rw [mem_midField]; dsimp [e]; rw [← map_pow, mem_midField.mp hm]
  have he0 : e ≠ 0 := fun h0 ↦ hm0 (τ.injective (h0.trans (map_zero τ).symm))
  obtain ⟨haW, hbM, had_ne, _, hbt, hc_val⟩ :=
    evalCoeff'_companion_eqs hchar ht hn heM he0 hfor_z
  refine ⟨τ, a, b, haW, hbM, fun ha0 ↦ (had_ne ha0).2, fun _ ↦ hbt, ?_⟩
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul] at hdet ⊢; rwa [hc_val] at hdet
  · rwa [← (had_ne ha0).1, ← hc_val]

/-- **Universal anti-diagonal equivalence** (`README.md#formalization-notes` Item 2): for every
$t > 4$ and
$m \in \mathbb{F}_{q^t}^*$, $\varphi_{m,q}$ is unconditionally $\mathrm{GL}_2$-equivalent to
$\phi_{m^{-q^{t-1}}}$. -/
theorem gammaLEquiv_adjointCompanionMap_inv {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 4 < t)
    (hn : Module.finrank F E = 2 * t) {m : E} (hm : m ∈ midField F E t) (hm0 : m ≠ 0) :
    (quadrinomialMap F E t 1 m).GammaLEquiv
      (adjointCompanionMap F E t (m ^ (Nat.card F ^ (t - 1)))⁻¹) := by
  refine (gammaLEquiv_adjointCompanionMap_iff hchar ht hn hm hm0).mpr
    ⟨1, 0, 1, (skewSubspace F E t).zero_mem, (midField F E t).one_mem, fun h ↦ absurd rfl h,
      fun _ ↦ ?_, ?_⟩
  · simp [mul_comm, mul_inv_cancel₀ (pow_ne_zero _ hm0)]
  · simp [four_ne_zero_ext (F := F) hchar]

/-- **Repaired Proposition 4.4 (generic non-diagonal non-equivalence, `main.tex:818–820`)**:
for even $t > 4$ when $\varphi_{m,q}$ is scattered, no matrix with $a \ne 0$ and $b \ne 0$ can
realize $\varphi_{m,q} \sim_{\mathrm{\Gamma L}} \phi_\mu$; thus excluding diagonal and
anti-diagonal matches yields non-equivalence. -/
theorem not_gammaLEquiv_adjointCompanionMap_of_ne_zero {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 4 < t) (ht_even : Even t)
    (hn : Module.finrank F E = 2 * t) {m μ : E} (hm : m ∈ midField F E t) (hm0 : m ≠ 0)
    (hscatt : (quadrinomialMap F E t 1 m).IsScattered)
    (hno_diag : ∀ (τ : RingAut E) (a : E), a ∈ skewSubspace F E t → a ≠ 0 →
      μ * τ m * a ^ (Nat.card F ^ (t - 1)) ≠ -(a ^ Nat.card F))
    (hno_anti : ∀ (τ : RingAut E) (b : E), b ∈ midField F E t → b ≠ 0 →
      μ * (τ m) ^ (Nat.card F ^ (t - 1)) * b ^ (Nat.card F ^ (t - 1)) ≠ b ^ Nat.card F) :
    ¬ (quadrinomialMap F E t 1 m).GammaLEquiv (adjointCompanionMap F E t μ) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set q := Nat.card F; have hqo := (odd_and_three_le_natCard (F := F) (E := E) hchar).1
  rw [gammaLEquiv_adjointCompanionMap_iff hchar ht hn hm hm0]
  rintro ⟨τ, a, b, haW, hbM, ha_rel, hb_rel, hdet⟩
  have ha0 : a ≠ 0 := fun hz ↦ by
    have hb0 : b ≠ 0 := fun hbz ↦ hdet (by simp [hz, hbz])
    exact hno_anti τ b hbM hb0 (hb_rel hb0)
  have hb0 : b ≠ 0 := fun hbz ↦ hno_diag τ a haW ha0 (ha_rel ha0)
  set e := τ m; have he0 : e ≠ 0 := fun h0 ↦ hm0 (τ.injective (h0.trans (map_zero τ).symm))
  have heM : e ∈ midField F E t := by
    rw [mem_midField]; dsimp [e]; rw [← map_pow, mem_midField.mp hm]
  set u := a * b⁻¹
  have huW : u ∈ skewSubspace F E t := by
    rw [show u = b⁻¹ * a by ring]
    exact mul_mem_skewSubspace_of_mem_midField ((midField F E t).inv_mem hbM) haW
  have hu0 : u ≠ 0 := mul_ne_zero ha0 (inv_ne_zero hb0)
  have he_rel1 : e * (e ^ (q ^ (t - 1)))⁻¹ = -(u ^ q * (u ^ (q ^ (t - 1)))⁻¹) := by
    have ha1 := ha_rel ha0; have hb1 := hb_rel hb0
    have hcross : e * b ^ q * a ^ (q ^ (t - 1)) =
        -(e ^ (q ^ (t - 1)) * a ^ q * b ^ (q ^ (t - 1))) := by
      change τ m * b ^ Nat.card F * a ^ (Nat.card F ^ (t - 1)) =
        -((τ m) ^ (Nat.card F ^ (t - 1)) * a ^ Nat.card F * b ^ (Nat.card F ^ (t - 1)))
      linear_combination -(τ m) * a ^ (Nat.card F ^ (t - 1)) * hb1 +
        (τ m) ^ (Nat.card F ^ (t - 1)) * b ^ (Nat.card F ^ (t - 1)) * ha1
    have het0 := pow_ne_zero (q ^ (t - 1)) he0
    have hbq0 := pow_ne_zero q hb0
    have hat0 := pow_ne_zero (q ^ (t - 1)) ha0
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero het0 hbq0) hat0)
    dsimp only [u]
    rw [mul_pow, inv_pow, mul_pow, inv_pow, mul_inv_rev, inv_inv]
    calc e * (e ^ (q ^ (t - 1)))⁻¹ * (e ^ (q ^ (t - 1)) * b ^ q * a ^ (q ^ (t - 1)))
        = e * ((e ^ (q ^ (t - 1)))⁻¹ * e ^ (q ^ (t - 1))) * b ^ q * a ^ (q ^ (t - 1)) := by ring
      _ = e * b ^ q * a ^ (q ^ (t - 1)) := by rw [inv_mul_cancel₀ het0, mul_one]
      _ = -(e ^ (q ^ (t - 1)) * a ^ q * b ^ (q ^ (t - 1))) := hcross
      _ = -(e ^ (q ^ (t - 1)) * a ^ q * ((b ^ q)⁻¹ * b ^ q) * b ^ (q ^ (t - 1)) *
            ((a ^ (q ^ (t - 1)))⁻¹ * a ^ (q ^ (t - 1)))) := by
          rw [inv_mul_cancel₀ hbq0, inv_mul_cancel₀ hat0, mul_one, mul_one]
      _ = -(a ^ q * (b ^ q)⁻¹ * (b ^ (q ^ (t - 1)) * (a ^ (q ^ (t - 1)))⁻¹)) *
            (e ^ (q ^ (t - 1)) * b ^ q * a ^ (q ^ (t - 1))) := by ring
  have he_q1 : e ^ (q - 1) = u ^ (q ^ 2 - 1) := by
    have ht1_1 : (e ^ (q ^ (t - 1))) ^ q = e := by
      rw [← pow_mul, ← pow_succ, show t - 1 + 1 = t by omega, mem_midField.mp heM]
    have hu_t1 : (u ^ (q ^ (t - 1))) ^ q = -u := by
      rw [← pow_mul, ← pow_succ, show t - 1 + 1 = t by omega,
        mem_skewSubspace_iff_pow_eq_neg.mp huW]
    have hp : e ^ q * e⁻¹ = u ^ (q ^ 2) * u⁻¹ := by
      calc e ^ q * e⁻¹ = e ^ q * ((e ^ (q ^ (t - 1))) ^ q)⁻¹ := by rw [ht1_1]
        _ = (e * (e ^ (q ^ (t - 1)))⁻¹) ^ q := by rw [mul_pow, inv_pow]
        _ = (-(u ^ q * (u ^ (q ^ (t - 1)))⁻¹)) ^ q := by rw [he_rel1]
        _ = -((u ^ q) ^ q * ((u ^ (q ^ (t - 1))) ^ q)⁻¹) := by
            rw [neg_pow, hqo.neg_one_pow, neg_one_mul, mul_pow, inv_pow]
        _ = u ^ (q ^ 2) * u⁻¹ := by rw [hu_t1, ← pow_mul, ← sq, inv_neg, mul_neg, neg_neg]
    apply mul_right_cancel₀ (mul_ne_zero he0 hu0)
    calc e ^ (q - 1) * (e * u) = (e ^ (q - 1) * e) * u := by ring
      _ = e ^ q * u := by rw [← pow_succ, Nat.sub_add_cancel hqo.pos]
      _ = e ^ q * e⁻¹ * (e * u) := by field_simp [he0]
      _ = u ^ (q ^ 2) * u⁻¹ * (e * u) := by rw [hp]
      _ = (u ^ (q ^ 2) * u⁻¹ * u) * e := by ring
      _ = u ^ (q ^ 2) * e := by field_simp [hu0]
      _ = (u ^ (q ^ 2 - 1) * u) * e := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow 2 q hqo.pos)]
      _ = u ^ (q ^ 2 - 1) * (e * u) := by ring
  have hdvd2 : q ^ 2 - 1 ∣ q ^ t - 1 := by
    rcases ht_even with ⟨r, rfl⟩; rw [show r + r = 2 * r by ring, pow_mul]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (q ^ 2) 1 r
  have hdvd_p1 : q + 1 ∣ q ^ t - 1 := by
    simpa only [one_mul, pow_one] using Nat.pow_add_one_dvd_pow_sub_one_of_even_mul q 1 ht_even
  have hu_qt : u ^ (q ^ t - 1) = -1 := mul_right_cancel₀ hu0 (by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow t q hqo.pos),
      mem_skewSubspace_iff_pow_eq_neg.mp huW, neg_one_mul])
  have hexp_eq : (q - 1) * ((q ^ t - 1) / (q ^ 2 - 1)) = (q ^ t - 1) / (q + 1) := by
    have hq2_sub : (q + 1) * (q - 1) = q ^ 2 - 1 := by
      have hq1 : 1 ≤ q := hqo.pos
      zify [hq1, Nat.one_le_pow 2 q hq1]; ring
    apply Nat.mul_left_cancel (show 0 < q + 1 by omega)
    rw [Nat.mul_div_cancel' hdvd_p1, ← mul_assoc, hq2_sub, Nat.mul_div_cancel' hdvd2]
  have he_pow : e ^ ((q ^ t - 1) / (q + 1)) = -1 := by
    have hp := congrArg (· ^ ((q ^ t - 1) / (q ^ 2 - 1))) he_q1
    rwa [← pow_mul, hexp_eq, ← pow_mul, mul_comm (q ^ 2 - 1), Nat.div_mul_cancel hdvd2, hu_qt] at hp
  have he_in : e ∈ skewPowerSet F E t (Nat.card F + 1) := by
    rw [skewPowerSet_add_one_even_eq hchar (by omega) hn ht_even, Set.mem_ofPred_eq]
    exact he_pow
  obtain ⟨w, hwW, _, hwe⟩ := (mem_skewPowerSet (F := F) (E := E)).mp he_in
  have hτ_invW : τ.symm w ∈ skewSubspace F E t := by
    rw [mem_skewSubspace_iff_pow_eq_neg]; apply τ.injective
    rw [map_pow, map_neg, τ.apply_symm_apply, mem_skewSubspace_iff_pow_eq_neg.mp hwW]
  have hm_eq : (τ.symm w) ^ (Nat.card F ^ 1 + 1) = m := by
    rw [pow_one]; apply τ.injective; rw [map_pow, τ.apply_symm_apply, hwe]
  exact not_isScattered_quadrinomialMap_of_sigma_add_one_pow hchar (by omega) hn
    (Nat.coprime_one_left _) ⟨τ.symm w, hτ_invW, hm_eq⟩ hscatt

/-- **Counterexample to literal Proposition 4.4**
(`README.md#formalization-notes` Item 2,
`main.tex`, lines 793–821): over $F = \mathbb{F}_3$ and $E = \mathbb{F}_{3^{12}}$ ($t = 6 > 4$),
$m = 1 \in \mathbb{F}_{3^6}$ yields a scattered $\varphi_{1,3}$, yet $\varphi_{1,3}$ is
$\mathrm{GL}_2$-equivalent to $\varphi_{1,3}^\top = \phi_1$ (at $\mu = 1$). -/
theorem counterexample_prop_p_class_adjoint :
    ∃ (m μ : GaloisField 3 12),
      m ∈ midField (ZMod 3) (GaloisField 3 12) 6 ∧
      μ ∈ midField (ZMod 3) (GaloisField 3 12) 6 ∧
      (quadrinomialMap (ZMod 3) (GaloisField 3 12) 6 1 m).IsScattered ∧
      (quadrinomialMap (ZMod 3) (GaloisField 3 12) 6 1 m).traceAdjoint =
        adjointCompanionMap (ZMod 3) (GaloisField 3 12) 6 μ ∧
      (quadrinomialMap (ZMod 3) (GaloisField 3 12) 6 1 m).GammaLEquiv
        (adjointCompanionMap (ZMod 3) (GaloisField 3 12) 6 μ) := by
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hn : Module.finrank (ZMod 3) (GaloisField 3 12) = 2 * 6 :=
    GaloisField.finrank 3 (by decide)
  have hscatt : (quadrinomialMap (ZMod 3) (GaloisField 3 12) 6 1 1).IsScattered :=
    isScattered_quadrinomialMap_one_of_even_or_mod_four hchar (by decide) hn
      (Nat.coprime_one_left _) (Or.inl ⟨3, rfl⟩)
  refine ⟨1, 1, (midField _ _ 6).one_mem, (midField _ _ 6).one_mem, hscatt, ?_, ?_⟩
  · simpa only [one_pow] using
      traceAdjoint_quadrinomialMap_eq (F := ZMod 3) (E := GaloisField 3 12) (by decide) hn
        (midField _ _ 6).one_mem
  · simpa only [one_pow, inv_one] using
      gammaLEquiv_adjointCompanionMap_inv (F := ZMod 3) (E := GaloisField 3 12) hchar (by decide) hn
        (midField _ _ 6).one_mem one_ne_zero

/-- **Refutation of literal Proposition 4.4** (`README.md#formalization-notes`
Item 2,
`main.tex`, lines 793–796): over $F = \mathbb{F}_3$ and $E = \mathbb{F}_{3^{12}}$ ($t = 6 > 4$,
$[E : F] = 2t$), all standing and local hypotheses hold, yet the literal universal claim over
$m \in \mathbb{F}_{q^t}^*$ and $\mu \in \mathbb{F}_{q^t}$ is false. -/
theorem disproof_prop_p_class :
    ringChar (ZMod 3) ≠ 2 ∧ (4 : ℕ) < 6 ∧
    Module.finrank (ZMod 3) (GaloisField 3 12) = 2 * 6 ∧
    ¬ ∀ m ∈ midField (ZMod 3) (GaloisField 3 12) 6, m ≠ 0 →
      ∀ μ ∈ midField (ZMod 3) (GaloisField 3 12) 6,
        (quadrinomialMap (ZMod 3) (GaloisField 3 12) 6 1 m).IsScattered →
        ¬ (quadrinomialMap (ZMod 3) (GaloisField 3 12) 6 1 m).GammaLEquiv
          (adjointCompanionMap (ZMod 3) (GaloisField 3 12) 6 μ) := by
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hn : Module.finrank (ZMod 3) (GaloisField 3 12) = 2 * 6 :=
    GaloisField.finrank 3 (by decide)
  have hadj : (quadrinomialMap (ZMod 3) (GaloisField 3 12) 6 1 1).GammaLEquiv
      (adjointCompanionMap (ZMod 3) (GaloisField 3 12) 6 1) := by
    simpa only [one_pow, inv_one] using
      gammaLEquiv_adjointCompanionMap_inv (F := ZMod 3) (E := GaloisField 3 12) (m := 1)
        hchar (by decide) hn (midField _ _ 6).one_mem one_ne_zero
  refine ⟨hchar, by decide, hn, fun hall ↦ ?_⟩
  exact hall 1 (midField _ _ 6).one_mem one_ne_zero 1 (midField _ _ 6).one_mem
    (isScattered_quadrinomialMap_one_of_even_or_mod_four hchar (by decide) hn
      (Nat.coprime_one_left _) (Or.inl ⟨3, rfl⟩)) hadj

/-- **Standing-hypothesis non-vacuity for Proposition 4.4**
(`README.md#formalization-notes`
Item 2): over $F = \mathbb{F}_3$ and $E = \mathbb{F}_{3^{12}}$ ($t = 6 > 4$), the standing and
local hypotheses (odd characteristic, $t > 4$, $[E : F] = 2t$, and existence of $m \in
\mathbb{F}_{q^t}^*$ with $\varphi_{m,q}$ scattered) are jointly inhabited. -/
theorem nonvacuous_prop_p_class_standing :
    ringChar (ZMod 3) ≠ 2 ∧ (4 : ℕ) < 6 ∧
    Module.finrank (ZMod 3) (GaloisField 3 12) = 2 * 6 ∧
    ∃ m ∈ midField (ZMod 3) (GaloisField 3 12) 6, m ≠ 0 ∧
      (quadrinomialMap (ZMod 3) (GaloisField 3 12) 6 1 m).IsScattered := by
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hn : Module.finrank (ZMod 3) (GaloisField 3 12) = 2 * 6 :=
    GaloisField.finrank 3 (by decide)
  exact ⟨hchar, by decide, hn, 1, (midField _ _ 6).one_mem, one_ne_zero,
    isScattered_quadrinomialMap_one_of_even_or_mod_four hchar (by decide) hn
      (Nat.coprime_one_left _) (Or.inl ⟨3, rfl⟩)⟩

end AdjointCompanionCriterion

/-! ### 3. Repaired Theorem 4.5 ($\mathrm{\Gamma L}$-Class) and Theorem 4.7 -/

section ClassAndMainTheorem

private lemma exists_pow_ringChar_ringAut {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (τ : RingAut E) : ∃ k : ℕ, ∀ z : E, τ z = z ^ (ringChar F ^ k) := by
  set p := ringChar E; have _ : CharP E p := ringChar.charP E
  have _ : Fact p.Prime := ⟨CharP.char_is_prime E p⟩
  let _ : Algebra (ZMod p) E := ZMod.algebra E p; let _ : Fintype E := Fintype.ofFinite E
  have _ : FiniteDimensional (ZMod p) E := Module.Finite.of_finite
  let τ' : E ≃ₐ[ZMod p] E :=
    { toEquiv := τ.toEquiv
      map_mul' := τ.map_mul'
      map_add' := τ.map_add'
      commutes' := fun c ↦ RingHom.congr_fun
        (RingHom.ext_zmod (τ.toRingHom.comp (algebraMap (ZMod p) E)) (algebraMap (ZMod p) E)) c }
  obtain ⟨k, hk⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) E).surjective τ'
  refine ⟨k.1, fun z ↦ ?_⟩
  have hz := AlgEquiv.congr_fun hk.symm z
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card] at hz
  rw [← ringChar_ext_eq F E]
  exact hz

private lemma norm_midField_pow_eq {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {t : ℕ} (hn : Module.finrank F E = 2 * t) (x : midField F E t) :
    algebraMap F E (Algebra.norm F x) =
      (x : E) ^ ((Nat.card F ^ t - 1) / (Nat.card F - 1)) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have h := congrArg Subtype.val (FiniteField.algebraMap_norm_eq_pow (K := F) (x := x))
  rwa [natCard_midField hn] at h

private lemma norm_midField_pow_natCard_fixed {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {t : ℕ} (hn : Module.finrank F E = 2 * t) {x : E} (hx : x ∈ midField F E t)
    (k : ℕ) : (x ^ (Nat.card F ^ k)) ^ ((Nat.card F ^ t - 1) / (Nat.card F - 1)) =
      x ^ ((Nat.card F ^ t - 1) / (Nat.card F - 1)) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have h := norm_midField_pow_eq hn ⟨x, hx⟩
  rw [← pow_mul, mul_comm (Nat.card F ^ k), pow_mul, ← h]
  have hbot : algebraMap F E (Algebra.norm F (⟨x, hx⟩ : midField F E t)) ∈
      IntermediateField.frobeniusPow F E 1 := by
    rw [IntermediateField.frobeniusPow_one]; exact IntermediateField.algebraMap_mem _ _
  have hpow1 : (algebraMap F E (Algebra.norm F (⟨x, hx⟩ : midField F E t))) ^ Nat.card F =
      algebraMap F E (Algebra.norm F (⟨x, hx⟩ : midField F E t)) := by
    simpa only [pow_one] using IntermediateField.mem_frobeniusPow.mp hbot
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, hpow1]

private lemma norm_skew_ratio_eq_one {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 4 < t) {a : E} (ha : a ∈ skewSubspace F E t)
    (ha0 : a ≠ 0) :
    (-(a ^ Nat.card F * (a ^ (Nat.card F ^ (t - 1)))⁻¹)) ^
      ((Nat.card F ^ t - 1) / (Nat.card F - 1)) = 1 := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set q := Nat.card F; have ⟨hqo, _⟩ := odd_and_three_le_natCard (F := F) (E := E) hchar
  have hapow : ∀ r : ℕ, a ^ (q ^ r) ≠ 0 := fun r ↦ pow_ne_zero _ ha0
  have hsum : (∑ i ∈ Finset.range t, q ^ i) * (q - 1) = q ^ t - 1 := by
    have hq1 : 1 ≤ q := hqo.pos
    zify [hq1, Nat.one_le_pow t q hq1]; exact geom_sum_mul (q : ℤ) t
  rw [← hsum, Nat.mul_div_cancel _ (by omega), ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_congr rfl fun i _ ↦ by
    rw [neg_pow, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm q, ← pow_succ, ← pow_add,
      show t - 1 + i = i + (t - 1) by omega, hqo.pow.neg_one_pow],
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have hnum : ∏ i ∈ Finset.range t, a ^ (q ^ (i + 1)) =
      (∏ i ∈ Finset.range (t - 2), a ^ (q ^ (i + 1))) * (a ^ (q ^ (t - 1)) * (-a)) := by
    rw [show t = (t - 2) + 1 + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
      show t - 2 + 1 = t - 1 by omega, show t - 1 + 1 = t by omega,
      mem_skewSubspace_iff_pow_eq_neg.mp ha, mul_assoc]
  have hden : ∏ i ∈ Finset.range t, a ^ (q ^ (i + (t - 1))) =
      (a ^ (q ^ (t - 1)) * (-a)) *
        ((-1 : E) ^ (t - 2) * ∏ i ∈ Finset.range (t - 2), a ^ (q ^ (i + 1))) := by
    nth_rw 1 [show t = 2 + (t - 2) by omega]
    rw [Finset.prod_range_add, Finset.prod_range_succ,
      Finset.prod_range_one, zero_add, show 1 + (t - 1) = t by omega,
      mem_skewSubspace_iff_pow_eq_neg.mp ha]
    refine congrArg _ ?_
    calc ∏ i ∈ Finset.range (t - 2), a ^ (q ^ (2 + i + (t - 1)))
        = ∏ i ∈ Finset.range (t - 2), ((-1 : E) * a ^ (q ^ (i + 1))) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [show 2 + i + (t - 1) = t + (i + 1) by omega, pow_add q, pow_mul,
            mem_skewSubspace_iff_pow_eq_neg.mp ha, neg_pow, (hqo.pow).neg_one_pow]
      _ = (-1 : E) ^ (t - 2) * ∏ i ∈ Finset.range (t - 2), a ^ (q ^ (i + 1)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hP0 : (∏ i ∈ Finset.range (t - 2), a ^ (q ^ (i + 1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hapow _
  have hU0 : a ^ (q ^ (t - 1)) * (-a) ≠ 0 := mul_ne_zero (hapow _) (neg_ne_zero.mpr ha0)
  have hsign0 : ((-1 : E) ^ (t - 2)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [hnum, hden]; field_simp [hP0, hU0, hsign0]
  nth_rw 1 [show t = (t - 2) + 2 by omega]
  rw [pow_add, neg_one_sq, mul_one]

/-- **Repaired Theorem 4.5** (`main.tex`, lines 824–826): for $t > 4$ and
$m \in \mathbb{F}_{q^t}^*$, if $\mathrm{N}_{\mathbb{F}_{q^t} / \mathbb{F}_q}(m)^{p^k + 1} \ne 1$
for all $k \in \mathbb{N}$ (in particular whenever $\varphi_{m,q}$ is scattered and its norm is not
in the degenerate self-conjugate norm locus), then $\varphi_{m,q} \not\sim_{\mathrm{\Gamma L}}
\varphi_{m,q}^\top$ and hence the $\mathrm{\Gamma L}$-class of $L_{\varphi_{m,q}}$ is at least
$2$. -/
theorem two_le_gammaLClass_quadrinomialMap {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 4 < t)
    (hn : Module.finrank F E = 2 * t) (m : midField F E t) (hm0 : (m : E) ≠ 0)
    (hnorm : ∀ k : ℕ, (Algebra.norm F m) ^ (ringChar F ^ k + 1) ≠ 1) :
    ¬ (quadrinomialMap F E t 1 (m : E)).GammaLEquiv
        (quadrinomialMap F E t 1 (m : E)).traceAdjoint ∧
      2 ≤ Projectivization.gammaLClass F E
        (Projectivization.linearSet E (LinearMap.graph (quadrinomialMap F E t 1 (m : E)))) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set q := Nat.card F; have hqo := (odd_and_three_le_natCard (F := F) (E := E) hchar).1
  have hne : ¬ (quadrinomialMap F E t 1 (m : E)).GammaLEquiv
      (quadrinomialMap F E t 1 (m : E)).traceAdjoint := by
    intro heq
    rw [traceAdjoint_quadrinomialMap_eq (by omega) hn m.2,
      gammaLEquiv_adjointCompanionMap_iff hchar ht hn m.2 hm0] at heq
    obtain ⟨τ, a, b, haW, hbM, ha_rel, hb_rel, hdet⟩ := heq
    obtain ⟨k, hk⟩ := exists_pow_ringChar_ringAut (F := F) (E := E) τ
    set e := τ (m : E)
    have heM : e ∈ midField F E t := by
      rw [mem_midField]; dsimp [e]; rw [← map_pow, mem_midField.mp m.2]
    have hm_pow : (m : E) ^ ((q ^ t - 1) / (q - 1)) = algebraMap F E (Algebra.norm F m) :=
      (norm_midField_pow_eq hn m).symm
    have he_pow : e ^ ((q ^ t - 1) / (q - 1)) =
        algebraMap F E ((Algebra.norm F m) ^ (ringChar F ^ k)) := by
      rw [map_pow, ← hm_pow, ← pow_mul, mul_comm ((q ^ t - 1) / (q - 1)), pow_mul, ← hk]
    have hnorm_prod : (Algebra.norm F m) ^ (ringChar F ^ k + 1) = 1 := by
      apply (algebraMap F E).injective; rw [map_one, pow_add, pow_one, map_mul, mul_comm,
        ← hm_pow, ← he_pow]
      by_cases ha0 : a = 0
      · have hb0 : b ≠ 0 := fun hbz ↦ hdet (by simp [ha0, hbz])
        have hratio : (m : E) ^ (q ^ (t - 1)) * e ^ (q ^ (t - 1)) =
            b ^ q * (b ^ (q ^ (t - 1)))⁻¹ := by
          have hb1 := hb_rel hb0; dsimp [e, q] at hb1 ⊢
          rw [← hb1]; field_simp [pow_ne_zero _ hb0]
        have hp := congrArg (· ^ ((q ^ t - 1) / (q - 1))) hratio
        rw [mul_pow, norm_midField_pow_natCard_fixed hn m.2 (t - 1),
          norm_midField_pow_natCard_fixed hn heM (t - 1)] at hp
        have hB : (b ^ q * (b ^ (q ^ (t - 1)))⁻¹) ^ ((q ^ t - 1) / (q - 1)) = 1 := by
          have hbq1 : b ^ q = b ^ (Nat.card F ^ 1) := by simp [q]
          rw [mul_pow, inv_pow, hbq1, norm_midField_pow_natCard_fixed hn hbM 1,
            norm_midField_pow_natCard_fixed hn hbM (t - 1)]
          exact mul_inv_cancel₀ (pow_ne_zero _ hb0)
        exact hp.trans hB
      · have ha1 := ha_rel ha0
        have he0 : e ≠ 0 := fun h0 ↦ hm0 (τ.injective (h0.trans (map_zero τ).symm))
        have hratio : (m : E) ^ (q ^ (t - 1)) * e = -(a ^ q * (a ^ (q ^ (t - 1)))⁻¹) := by
          dsimp [e, q] at ha1 ⊢
          have h1 : (m : E) ^ (q ^ (t - 1)) * e * a ^ (q ^ (t - 1)) = -(a ^ q) := by
            linear_combination ha1
          field_simp [pow_ne_zero _ ha0]; exact h1
        have hp := congrArg (· ^ ((q ^ t - 1) / (q - 1))) hratio
        rw [mul_pow, norm_midField_pow_natCard_fixed hn m.2 (t - 1)] at hp
        exact hp.trans (norm_skew_ratio_eq_one hchar ht haW ha0)
    exact hnorm k hnorm_prod
  exact ⟨hne, Projectivization.two_le_gammaLClass_of_not_gammaLEquiv_traceAdjoint hne⟩

private lemma prim_pow_ringChar_add_one_ne_one {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) (hq3 : 3 < Nat.card F) (g : Fˣ) (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g)
    (k : ℕ) : (g : F) ^ (ringChar F ^ k + 1) ≠ 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  set p := ringChar F; have _ : CharP F p := ringChar.charP F
  have hp : p.Prime := CharP.char_is_prime F p
  obtain ⟨r', _, hcard⟩ := FiniteField.card F p
  set r : ℕ := (r' : ℕ); have hr_pos : 0 < r := r'.2
  have hord : orderOf g = p ^ r - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card, hcard]
  intro h1
  have h1u : g ^ (p ^ (k % r) + 1) = 1 := Units.ext (by
    have hpow_r : ∀ n : ℕ, (g : F) ^ (p ^ (k % r + r * n)) = (g : F) ^ (p ^ (k % r)) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [mul_add, mul_one, ← add_assoc, pow_add, pow_mul, ih, ← hcard,
          FiniteField.pow_card]
    rw [Units.val_pow_eq_pow_val, Units.val_one, pow_add, pow_one, ← hpow_r (k / r),
      Nat.mod_add_div k r, ← pow_succ]; exact h1)
  have hdvd : p ^ r - 1 ∣ p ^ (k % r) + 1 := hord ▸ orderOf_dvd_of_pow_eq_one h1u
  have hle := Nat.le_of_dvd (by positivity) hdvd
  rcases Nat.eq_zero_or_pos (k % r) with hk0 | hkpos
  · rw [hk0, pow_zero, ← hcard, ← Nat.card_eq_fintype_card] at hle; omega
  · have hp3 : 3 ≤ p := by have := hp.two_le; have := hchar; omega
    have hpow_le : p ^ (k % r) ≤ p ^ (r - 1) :=
      Nat.pow_le_pow_right hp.pos (Nat.le_pred_of_lt (Nat.mod_lt k hr_pos))
    have hrm1_ne : r - 1 ≠ 0 :=
      (Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt hkpos (Nat.mod_lt k hr_pos))).ne'
    have hpr : 6 ≤ p ^ (r - 1) * (p - 1) :=
      Nat.mul_le_mul (hp3.trans (Nat.le_self_pow hrm1_ne p)) (by omega : 2 ≤ p - 1)
    have hpr_eq : p ^ r = p ^ (r - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel hr_pos]
    zify [hp.pos, Nat.one_le_pow r p hp.pos, Nat.one_le_pow (r - 1) p hp.pos] at hle hpr hpr_eq
    nlinarith

private lemma prim_sq_pow_ringChar_add_one_ne_one {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) (hq5 : 5 < Nat.card F) (hq9 : Nat.card F ≠ 9) (g : Fˣ)
    (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g) (k : ℕ) :
    ((g ^ 2 : Fˣ) : F) ^ (ringChar F ^ k + 1) ≠ 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  set p := ringChar F; have _ : CharP F p := ringChar.charP F
  have hp : p.Prime := CharP.char_is_prime F p
  obtain ⟨r', _, hcard⟩ := FiniteField.card F p
  set r : ℕ := (r' : ℕ); have hr_pos : 0 < r := r'.2
  have hord : orderOf g = p ^ r - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card, hcard]
  intro h1
  have h1u : g ^ (2 * (p ^ (k % r) + 1)) = 1 := Units.ext (by
    have hpow_r : ∀ n : ℕ, (g : F) ^ (p ^ (k % r + r * n)) = (g : F) ^ (p ^ (k % r)) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [mul_add, mul_one, ← add_assoc, pow_add, pow_mul, ih, ← hcard,
          FiniteField.pow_card]
    have h2 : ((g : F) ^ (p ^ k + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; simpa [sq] using h1
    rw [Units.val_pow_eq_pow_val, Units.val_one, mul_comm 2, pow_mul, pow_add, pow_one,
      ← hpow_r (k / r), Nat.mod_add_div k r, ← pow_succ]; exact h2)
  have hdvd : p ^ r - 1 ∣ 2 * (p ^ (k % r) + 1) := hord ▸ orderOf_dvd_of_pow_eq_one h1u
  have hle := Nat.le_of_dvd (by positivity) hdvd
  rcases Nat.eq_zero_or_pos (k % r) with hk0 | hkpos
  · rw [hk0, pow_zero, ← hcard, ← Nat.card_eq_fintype_card] at hle; omega
  · have hpow_le : p ^ (k % r) ≤ p ^ (r - 1) :=
      Nat.pow_le_pow_right hp.pos (Nat.le_pred_of_lt (Nat.mod_lt k hr_pos))
    have hr2 : 2 ≤ r := Nat.lt_of_le_of_lt hkpos (Nat.mod_lt k hr_pos)
    have hpr_eq : p ^ r = p ^ (r - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hr_pos]
    have hp3 : 3 ≤ p := by have := hp.two_le; have := hchar; omega
    rcases eq_or_lt_of_le hp3 with hp_eq3 | hp5
    · rw [← hp_eq3] at hle hpow_le hpr_eq hcard
      have hrm : 3 ^ (r - 1) ≤ 3 := by
        zify [Nat.one_le_pow r 3 (by decide), Nat.one_le_pow (r - 1) 3 (by decide)] at hle hpr_eq
        linarith
      have hr_eq : r = 2 := by
        by_contra hne
        have hr_gt2 : 2 ≤ r - 1 :=
          Nat.le_sub_one_of_lt (lt_of_le_of_ne hr2 (Ne.symm hne))
        have : 3 ^ 2 ≤ 3 ^ (r - 1) := Nat.pow_le_pow_right (by decide) hr_gt2
        omega
      rw [hr_eq] at hcard
      exact hq9 (by rw [Nat.card_eq_fintype_card, hcard]; decide)
    · have hp_odd5 : 5 ≤ p := by
        rcases hp.eq_two_or_odd' with hp2 | ⟨m, hm⟩
        · exact absurd hp2 hchar
        · omega
      have hrm1_pos : r - 1 ≠ 0 :=
        (Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt hkpos (Nat.mod_lt k hr_pos))).ne'
      have hrm1 : 5 ≤ p ^ (r - 1) := hp_odd5.trans (Nat.le_self_pow hrm1_pos p)
      zify [hp.pos, Nat.one_le_pow r p hp.pos, Nat.one_le_pow (r - 1) p hp.pos] at hle hpr_eq
      nlinarith

private lemma skewPowerSet_union_norm_one_bound {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 4 < t)
    (hn : Module.finrank F E = 2 * t) :
    (skewPowerSet F E t (Nat.card F - 1) ∪ skewPowerSet F E t (Nat.card F + 1) ∪
        {x : E | ∃ hx : x ∈ midField F E t,
          Algebra.norm F (⟨x, hx⟩ : midField F E t) = 1}).ncard ≤
      (if Even t then (Nat.card F ^ t - 1) / (Nat.card F - 1) +
          (Nat.card F ^ t - 1) / (Nat.card F + 1) + (Nat.card F ^ t - 1) / (Nat.card F - 1)
        else (Nat.card F ^ t - 1) / (Nat.card F - 1) +
          (Nat.card F ^ t - 1) / 2 + (Nat.card F ^ t - 1) / (Nat.card F - 1)) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set q := Nat.card F; set K := midField F E t
  set S₁ := skewPowerSet F E t (q - 1); set S₂ := skewPowerSet F E t (q + 1)
  set T : Set E := {x : E | ∃ hx : x ∈ K, Algebra.norm F (⟨x, hx⟩ : K) = 1}
  have hT_card : T.ncard = (q ^ t - 1) / (q - 1) := by
    have hT_img : T = (fun y : {x : K // Algebra.norm F x = 1} ↦ (y.1 : E)) '' Set.univ := by
      ext x; simp only [T, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
      exact ⟨fun ⟨hx, hn1⟩ ↦ ⟨⟨⟨x, hx⟩, hn1⟩, rfl⟩, fun ⟨y, hval⟩ ↦ hval ▸ ⟨y.1.2, y.2⟩⟩
    rw [hT_img, Set.ncard_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Subtype.ext h)),
      Set.ncard_univ, FiniteField.natCard_norm_fiber_of_ne_zero (K := F) (L := K) one_ne_zero,
      natCard_midField hn]
  have hle : (S₁ ∪ S₂ ∪ T).ncard ≤ S₁.ncard + S₂.ncard + T.ncard :=
    (Set.ncard_union_le (S₁ ∪ S₂) T).trans (Nat.add_le_add_right (Set.ncard_union_le S₁ S₂) _)
  rw [ncard_skewPowerSet_sub_one hchar (by omega) hn, hT_card] at hle
  split_ifs with hte
  · rwa [ncard_skewPowerSet_add_one_even hchar (by omega) hn hte] at hle
  · rw [Nat.not_even_iff_odd] at hte
    rwa [ncard_skewPowerSet_add_one_odd hchar (by omega) hn hte] at hle

/-- **Equation `\eqref{e:206a}` and Section 4 counting bound** (`main.tex`, lines 846–867):
when $t > 4$ and $(t \text{ even}, q > 3)$ or $(t \text{ odd}, q > 5)$, the union
$S_{q-1} \cup S_{q+1} \cup \{m \in \mathbb{F}_{q^t} : \mathrm{N}(m) = 1\}$ has strictly fewer than
$q^t - 1$ elements. -/
theorem ncard_skewPowerSet_union_norm_one_lt {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 4 < t)
    (hcond : (Even t ∧ 3 < Nat.card F) ∨ (Odd t ∧ 5 < Nat.card F))
    (hn : Module.finrank F E = 2 * t) :
    (skewPowerSet F E t (Nat.card F - 1) ∪ skewPowerSet F E t (Nat.card F + 1) ∪
        {x : E | ∃ hx : x ∈ midField F E t, Algebra.norm F (⟨x, hx⟩ : midField F E t) = 1}).ncard <
      Nat.card F ^ t - 1 := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have ⟨hqo, hq3⟩ := odd_and_three_le_natCard (F := F) (E := E) hchar
  have hle := skewPowerSet_union_norm_one_bound hchar ht hn
  split_ifs at hle with hte
  · have hq5 : 5 ≤ Nat.card F := by
      have h3lt := hcond.elim (fun h ↦ h.2) (fun h ↦ absurd h.1 (Nat.not_odd_iff_even.mpr hte))
      obtain ⟨k, hk⟩ := hqo; omega
    have hd1 := Nat.div_le_div_left (a := Nat.card F ^ t - 1)
      (by omega : 4 ≤ Nat.card F - 1) (by decide)
    have hd2 := Nat.div_le_div_left (a := Nat.card F ^ t - 1)
      (by omega : 6 ≤ Nat.card F + 1) (by decide)
    have hqt : 3125 ≤ Nat.card F ^ t := (by decide : 3125 ≤ 5 ^ 5).trans
      ((Nat.pow_le_pow_left hq5 5).trans (Nat.pow_le_pow_right (by omega) (by omega : 5 ≤ t)))
    omega
  · have hto := Nat.not_even_iff_odd.mp hte
    have hq7 : 7 ≤ Nat.card F := by
      have h5lt := hcond.elim (fun h ↦ absurd h.1 hte) (fun h ↦ h.2)
      obtain ⟨k, hk⟩ := hqo; omega
    have hd1 := Nat.div_le_div_left (a := Nat.card F ^ t - 1)
      (by omega : 6 ≤ Nat.card F - 1) (by decide)
    have hqt : 16807 ≤ Nat.card F ^ t := (by decide : 16807 ≤ 7 ^ 5).trans
      ((Nat.pow_le_pow_left hq7 5).trans (Nat.pow_le_pow_right (by omega) (by omega : 5 ≤ t)))
    omega

private lemma exists_scattered_of_norm_unit {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 4 < t)
    (hn : Module.finrank F E = 2 * t) (u : Fˣ) (hu_neg1 : u ≠ -1)
    (hu_add : ∀ m : midField F E t, Algebra.norm F m = u → Even t ∨
      ((u : F) ^ ((Nat.card F - 1) / 2) ≠ (-1) ^ ((Nat.card F + 1) / 2))) :
    ∃ m : midField F E t, (m : E) ≠ 0 ∧ Algebra.norm F m = u ∧
      (quadrinomialMap F E t 1 (m : E)).IsScattered := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set q := Nat.card F; set K := midField F E t
  have ⟨hqo, hq3⟩ : Odd q ∧ 3 ≤ q := odd_and_three_le_natCard (F := F) (E := E) hchar
  have hfib_pos : 0 < Nat.card {x : K // Algebra.norm F x = (u : F)} := by
    rw [FiniteField.natCard_norm_fiber_of_ne_zero (K := F) (L := K) u.ne_zero, natCard_midField hn]
    have hdvd : q - 1 ∣ q ^ t - 1 := by
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 t
    exact Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt (one_lt_pow₀ (by omega) (by omega))) hdvd)
      (by omega)
  obtain ⟨⟨m₀, hm₀⟩⟩ := Nat.card_pos_iff.mp hfib_pos
  have hm_norm_ne : ∀ {m : K}, Algebra.norm F m = (u : F) →
      (m : E) ≠ 0 ∧ ∀ w ∈ skewSubspace F E t, w ^ (q - 1) ≠ (m : E) := fun {m} hm ↦ by
    have hm0 : (m : E) ≠ 0 := fun h0 ↦ u.ne_zero (by
      rw [← hm, show m = 0 from Subtype.ext h0, Algebra.norm_zero])
    refine ⟨hm0, fun w hw heq ↦ ?_⟩
    have hw0 : w ≠ 0 := fun h0 ↦ hm0 (by rw [h0, zero_pow (by omega)] at heq; exact heq.symm)
    have hm_in : (m : E) ∈ skewPowerSet F E t (q - 1) := mem_skewPowerSet.mpr ⟨w, hw, hw0, heq⟩
    rw [skewPowerSet_sub_one_eq hchar (by omega) hn, Set.mem_ofPred_eq,
      ← norm_midField_pow_eq hn m, hm] at hm_in
    have hneg1 : algebraMap F E (-1 : F) = -1 := by rw [map_neg, map_one]
    exact hu_neg1 (Units.ext ((algebraMap F E).injective (hm_in.trans hneg1.symm)))
  rcases Nat.even_or_odd t with ht_even | ht_odd
  · by_cases hm₀_in : (m₀ : E) ∈ skewPowerSet F E t (q + 1)
    · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
      have hord : orderOf g = q ^ t - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, natCard_midField hn]
      let z : Kˣ := g ^ (q - 1)
      have hz_norm : Algebra.norm F (z : K) = 1 := by
        apply (algebraMap F E).injective; rw [norm_midField_pow_eq hn, map_one]
        change ((z : K) : E) ^ ((q ^ t - 1) / (q - 1)) = 1
        have hg_ord : ((g : K) : E) ^ (q ^ t - 1) = 1 := by
          have hp := congrArg (fun x : Kˣ ↦ ((x : K) : E)) (hord ▸ pow_orderOf_eq_one g)
          simpa only [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, Units.val_one,
            OneMemClass.coe_one] using hp
        dsimp only [z]
        rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, ← pow_mul, mul_comm (q - 1),
          Nat.div_mul_cancel (by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 t), hg_ord]
      let m₁ : K := m₀ * (z : K)
      have hm₁ : Algebra.norm F m₁ = u := by dsimp [m₁]; rw [map_mul, hm₀, hz_norm, mul_one]
      have hz_pow_ne : (((z : K) : E)) ^ ((q ^ t - 1) / (q + 1)) ≠ 1 := fun h1 ↦ by
        have hg_pow : g ^ ((q - 1) * ((q ^ t - 1) / (q + 1))) = 1 :=
          Units.ext (Subtype.ext (by
            simpa only [z, Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, ← pow_mul,
              Units.val_one, OneMemClass.coe_one] using h1))
        have hdvd := hord ▸ orderOf_dvd_of_pow_eq_one hg_pow
        have hmul_dvd : (q + 1) * (q ^ t - 1) ∣ (q - 1) * (q ^ t - 1) := by
          have hdvd_p1 : q + 1 ∣ q ^ t - 1 := by
            simpa only [one_mul, pow_one] using
              Nat.pow_add_one_dvd_pow_sub_one_of_even_mul q 1 ht_even
          calc (q + 1) * (q ^ t - 1) ∣ (q + 1) * ((q - 1) * ((q ^ t - 1) / (q + 1))) :=
                Nat.mul_dvd_mul_left _ hdvd
            _ = (q - 1) * (q ^ t - 1) := by rw [mul_left_comm, Nat.mul_div_cancel' hdvd_p1]
        have hle := Nat.le_of_dvd (Nat.mul_pos (by omega)
          (Nat.sub_pos_of_lt (one_lt_pow₀ (by omega) (by omega)))) hmul_dvd
        have : q + 1 ≤ q - 1 := Nat.le_of_mul_le_mul_right hle
          (Nat.sub_pos_of_lt (one_lt_pow₀ (by omega) (by omega)))
        omega
      refine ⟨m₁, (hm_norm_ne hm₁).1, hm₁, isScattered_quadrinomialMap hchar (by omega) hn
        (Nat.coprime_one_left _) m₁.2 (hm_norm_ne hm₁).2 fun w hw heq ↦ ?_⟩
      have hw0 : w ≠ 0 := fun h0 ↦ (hm_norm_ne hm₁).1
        (by rw [h0, zero_pow (by omega)] at heq; exact heq.symm)
      have hm₁_in : (m₁ : E) ∈ skewPowerSet F E t (q + 1) := mem_skewPowerSet.mpr ⟨w, hw, hw0, heq⟩
      rw [skewPowerSet_add_one_even_eq hchar (by omega) hn ht_even,
        Set.mem_ofPred_eq] at hm₀_in hm₁_in
      apply hz_pow_ne; apply mul_left_cancel₀ (show (m₀ : E) ^ ((q ^ t - 1) / (q + 1)) ≠ 0 from
        pow_ne_zero _ (hm_norm_ne hm₀).1)
      have hm₁_eq : (m₀ : E) ^ ((q ^ t - 1) / (q + 1)) *
          ((z : K) : E) ^ ((q ^ t - 1) / (q + 1)) = -1 := by
        simpa [m₁, mul_pow] using hm₁_in
      rw [mul_one]; exact hm₁_eq.trans hm₀_in.symm
    · refine ⟨m₀, (hm_norm_ne hm₀).1, hm₀, isScattered_quadrinomialMap hchar (by omega) hn
        (Nat.coprime_one_left _) m₀.2 (hm_norm_ne hm₀).2 fun w hw heq ↦ ?_⟩
      have hw0 : w ≠ 0 := fun h0 ↦ (hm_norm_ne hm₀).1
        (by rw [h0, zero_pow (by omega)] at heq; exact heq.symm)
      exact hm₀_in (mem_skewPowerSet.mpr ⟨w, hw, hw0, heq⟩)
  · have hu_ne := (hu_add m₀ hm₀).resolve_left (Nat.not_even_iff_odd.mpr ht_odd)
    refine ⟨m₀, (hm_norm_ne hm₀).1, hm₀, isScattered_quadrinomialMap hchar (by omega) hn
      (Nat.coprime_one_left _) m₀.2 (hm_norm_ne hm₀).2 fun w hw heq ↦ ?_⟩
    have hw0 : w ≠ 0 := fun h0 ↦ (hm_norm_ne hm₀).1
      (by rw [h0, zero_pow (by omega)] at heq; exact heq.symm)
    have hm₀_in := (skewPowerSet_add_one_odd_eq hchar (by omega) hn ht_odd).symm ▸
      mem_skewPowerSet.mpr ⟨w, hw, hw0, heq⟩
    have hmul : ((q ^ t - 1) / (q - 1)) * ((q - 1) / 2) = (q ^ t - 1) / 2 := by
      have hdvd : q - 1 ∣ q ^ t - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 t
      have h2_dvd : 2 ∣ q - 1 := by obtain ⟨k, hk⟩ := hqo; exact ⟨k, by omega⟩
      rw [← Nat.mul_div_assoc _ h2_dvd, Nat.div_mul_cancel hdvd]
    have heq_E : algebraMap F E ((u : F) ^ ((q - 1) / 2)) =
        algebraMap F E ((-1 : F) ^ ((q + 1) / 2)) := by
      rw [map_pow, ← hm₀, norm_midField_pow_eq hn m₀, ← pow_mul, hmul]
      simpa only [Set.mem_ofPred_eq, map_pow, map_neg, map_one] using hm₀_in
    exact hu_ne ((algebraMap F E).injective heq_E)

/-- **Existence for repaired Theorem 4.5**: for $t > 4$, whenever $(t$ is even and
$q > 3)$ or $(t$ is odd, $q > 5$, and $q \ne 9)$, there exists $m \in \mathbb{F}_{q^t}^*$ such
that $\varphi_{m,q}$ is scattered, not equivalent to any previously known scattered polynomial in
families $(i)$–$(iii)$, and satisfies $\varphi_{m,q} \not\sim_{\mathrm{\Gamma L}}
\varphi_{m,q}^\top$, hence $\mathrm{\Gamma L}\text{-class}(L_{\varphi_{m,q}}) \ge 2$. -/
theorem exists_scattered_new_and_two_le_gammaLClass {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 4 < t)
    (hcond : (Even t ∧ 3 < Nat.card F) ∨ (Odd t ∧ 5 < Nat.card F ∧ Nat.card F ≠ 9))
    (hn : Module.finrank F E = 2 * t) :
    ∃ m ∈ midField F E t, m ≠ 0 ∧ (quadrinomialMap F E t 1 m).IsScattered ∧
      2 ≤ Projectivization.gammaLClass F E
        (Projectivization.linearSet E (LinearMap.graph (quadrinomialMap F E t 1 m))) ∧
      ¬ ∃ g : E →ₗ[F] E, IsPreviouslyKnownScattered F E t g ∧
        (quadrinomialMap F E t 1 m).GammaLEquiv g := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set q := Nat.card F; have hqo : Odd q := (odd_and_three_le_natCard (F := F) (E := E) hchar).1
  have h2_dvd : 2 ∣ q - 1 := by obtain ⟨k, hk⟩ := hqo; exact ⟨k, by omega⟩
  have hq3 : 3 < q := hcond.elim (fun h ↦ h.2) (fun h ↦ by omega)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = q - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  have hg_sub : (g : F) ^ (q - 1) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
  have hg_ne1 : g ≠ 1 := fun h1 ↦ by
    have := hord; rw [h1, orderOf_one] at this; omega
  have hg_ne_neg1 : g ≠ -1 := fun h1 ↦ by
    have hdvd := orderOf_dvd_of_pow_eq_one (by rw [h1]; norm_num : g ^ 2 = 1)
    have := Nat.le_of_dvd (by decide) (hord ▸ hdvd); omega
  have hg_char : ∀ k : ℕ, (g : F) ^ (ringChar F ^ k + 1) ≠ 1 :=
    prim_pow_ringChar_add_one_ne_one hchar hq3 g hg
  have hfinish : ∀ u : Fˣ, u ≠ 1 → u ≠ -1 → (∀ k : ℕ, (u : F) ^ (ringChar F ^ k + 1) ≠ 1) →
      (Even t ∨ (u : F) ^ ((q - 1) / 2) ≠ (-1) ^ ((q + 1) / 2)) →
      ∃ m ∈ midField F E t, m ≠ 0 ∧ (quadrinomialMap F E t 1 m).IsScattered ∧
        2 ≤ Projectivization.gammaLClass F E
          (Projectivization.linearSet E (LinearMap.graph (quadrinomialMap F E t 1 m))) ∧
        ¬ ∃ g : E →ₗ[F] E, IsPreviouslyKnownScattered F E t g ∧
          (quadrinomialMap F E t 1 m).GammaLEquiv g :=
    fun u hu1 hu_n1 hu_k hu_add ↦ by
    obtain ⟨m, hm0, hmu, hscatt⟩ := exists_scattered_of_norm_unit hchar ht hn u hu_n1
      fun _ _ ↦ hu_add
    have hu_k' : ∀ k : ℕ, (Algebra.norm F m) ^ (ringChar F ^ k + 1) ≠ 1 := fun k ↦ by
      rw [hmu]; exact hu_k k
    have hcls := (two_le_gammaLClass_quadrinomialMap hchar ht hn m hm0 hu_k').2
    refine ⟨m, m.2, hm0, hscatt, hcls, ?_⟩
    rintro ⟨g', hg_known, heqv⟩
    rw [isPreviouslyKnownScattered_def] at hg_known
    rcases hg_known with hg1 | hg2 | hg3
    · exact not_gammaLEquiv_of_isPseudoregulusMap hn (by omega) hm0 hg1 heqv
    · exact not_gammaLEquiv_of_isLunardonPolverinoMap hchar hn ht (m : E) hg2 heqv
    · exact hu1 (Units.ext (hmu.symm.trans (norm_midField_eq_one_of_gammaLEquiv_knownFamilyIII
        ht m hg3 heqv)))
  rcases Nat.even_or_odd t with ht_even | ht_odd
  · exact hfinish g hg_ne1 hg_ne_neg1 hg_char (Or.inl ht_even)
  · have ⟨hq5, hq9⟩ := hcond.elim (fun h ↦ absurd ht_odd (Nat.not_odd_iff_even.mpr h.1))
      (fun h ↦ h.2)
    have hmod4 : q % 4 = 1 ∨ q % 4 = 3 := by obtain ⟨m', hm'⟩ := hqo; omega
    rcases hmod4 with hm4 | hm4
    · have h2_ne1 : g ^ 2 ≠ 1 := fun h1 ↦ by
        have := Nat.le_of_dvd (by decide) (hord ▸ orderOf_dvd_of_pow_eq_one h1); omega
      have h2_neg1 : g ^ 2 ≠ -1 := fun h1 ↦ by
        have hg4 : g ^ 4 = 1 := by
          calc g ^ 4 = (g ^ 2) ^ 2 := by group
            _ = (-1) ^ 2 := by rw [h1]
            _ = 1 := by norm_num
        have := Nat.le_of_dvd (by decide) (hord ▸ orderOf_dvd_of_pow_eq_one hg4); omega
      have hsq_eq : ((g ^ 2 : Fˣ) : F) ^ ((q - 1) / 2) = 1 := by
        rw [Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_div_cancel' h2_dvd, hg_sub]
      have hneg_eq : (-1 : F) ^ ((q + 1) / 2) = -1 :=
        Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
      have hne1 : (1 : F) ≠ -1 := fun h ↦ by
        have h2 : (2 : F) = 0 := by linear_combination h
        exact absurd (map_ofNat (algebraMap F E) 2 ▸ h2 ▸ map_zero (algebraMap F E))
          (two_ne_zero_ext hchar)
      exact hfinish (g ^ 2) h2_ne1 h2_neg1
        (prim_sq_pow_ringChar_add_one_ne_one hchar hq5 hq9 g hg)
        (Or.inr (by rw [hsq_eq, hneg_eq]; exact hne1))
    · have hg_half : (g : F) ^ ((q - 1) / 2) = -1 := by
        have hsq : ((g : F) ^ ((q - 1) / 2)) ^ 2 = 1 := by
          rw [← pow_mul, Nat.div_mul_cancel h2_dvd, hg_sub]
        have hne : (g : F) ^ ((q - 1) / 2) ≠ 1 := fun h1 ↦ by
          have hdvd := orderOf_dvd_of_pow_eq_one (Units.ext (by
            rw [Units.val_pow_eq_pow_val, Units.val_one]; exact h1) : g ^ ((q - 1) / 2) = 1)
          have hle := Nat.le_of_dvd (by omega) (hord ▸ hdvd); omega
        exact (sq_eq_one_iff.mp hsq).resolve_left hne
      have hneg_eq : (-1 : F) ^ ((q + 1) / 2) = 1 :=
        Even.neg_one_pow (Nat.even_iff.mpr (by omega))
      have hne1 : (-1 : F) ≠ 1 := fun h ↦ by
        have h2 : (2 : F) = 0 := by linear_combination -h
        exact absurd (map_ofNat (algebraMap F E) 2 ▸ h2 ▸ map_zero (algebraMap F E))
          (two_ne_zero_ext hchar)
      exact hfinish g hg_ne1 hg_ne_neg1 hg_char
        (Or.inr (by rw [hg_half, hneg_eq]; exact hne1))

/-- **Theorem 4.7** (`main.tex`, lines 835–867): for every odd prime power
$q$ and $t > 4$, if ($t$ is even and $q > 3$) or ($t$ is odd and $q > 5$), there exists
$m \in \mathbb{F}_{q^t}^*$ such that $\varphi_{m,q}$ is scattered and not equivalent to any
previously known scattered polynomial in families $(i)$–$(iii)$. -/
theorem exists_scattered_quadrinomialMap_not_previouslyKnown {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 4 < t)
    (hcond : (Even t ∧ 3 < Nat.card F) ∨ (Odd t ∧ 5 < Nat.card F))
    (hn : Module.finrank F E = 2 * t) :
    ∃ m ∈ midField F E t, m ≠ 0 ∧ (quadrinomialMap F E t 1 m).IsScattered ∧
      ¬ ∃ g : E →ₗ[F] E, IsPreviouslyKnownScattered F E t g ∧
        (quadrinomialMap F E t 1 m).GammaLEquiv g := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set q := Nat.card F; have hqo : Odd q := (odd_and_three_le_natCard (F := F) (E := E) hchar).1
  have h2_dvd : 2 ∣ q - 1 := by obtain ⟨k, hk⟩ := hqo; exact ⟨k, by omega⟩
  have hq3 : 3 < q := hcond.elim (fun h ↦ h.2) (fun h ↦ by omega)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = q - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  have hg_sub : (g : F) ^ (q - 1) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
  have hg_ne1 : g ≠ 1 := fun h1 ↦ by
    have := hord; rw [h1, orderOf_one] at this; omega
  have hg_ne_neg1 : g ≠ -1 := fun h1 ↦ by
    have hdvd := orderOf_dvd_of_pow_eq_one (by rw [h1]; norm_num : g ^ 2 = 1)
    have := Nat.le_of_dvd (by decide) (hord ▸ hdvd); omega
  have hfinish : ∀ u : Fˣ, u ≠ 1 → u ≠ -1 →
      (Even t ∨ (u : F) ^ ((q - 1) / 2) ≠ (-1) ^ ((q + 1) / 2)) →
      ∃ m ∈ midField F E t, m ≠ 0 ∧ (quadrinomialMap F E t 1 m).IsScattered ∧
        ¬ ∃ g : E →ₗ[F] E, IsPreviouslyKnownScattered F E t g ∧
          (quadrinomialMap F E t 1 m).GammaLEquiv g := fun u hu1 hu_n1 hu_add ↦ by
    obtain ⟨m, hm0, hmu, hscatt⟩ := exists_scattered_of_norm_unit hchar ht hn u hu_n1
      fun _ _ ↦ hu_add
    refine ⟨m, m.2, hm0, hscatt, ?_⟩
    rintro ⟨g', hg_known, heqv⟩
    rw [isPreviouslyKnownScattered_def] at hg_known
    rcases hg_known with hg1 | hg2 | hg3
    · exact not_gammaLEquiv_of_isPseudoregulusMap hn (by omega) hm0 hg1 heqv
    · exact not_gammaLEquiv_of_isLunardonPolverinoMap hchar hn ht (m : E) hg2 heqv
    · exact hu1 (Units.ext (hmu.symm.trans (norm_midField_eq_one_of_gammaLEquiv_knownFamilyIII
        ht m hg3 heqv)))
  rcases Nat.even_or_odd t with ht_even | ht_odd
  · exact hfinish g hg_ne1 hg_ne_neg1 (Or.inl ht_even)
  · have hq5 : 5 < q := hcond.elim (fun h ↦ absurd ht_odd (Nat.not_odd_iff_even.mpr h.1))
      (fun h ↦ h.2)
    have hmod4 : q % 4 = 1 ∨ q % 4 = 3 := by obtain ⟨m', hm'⟩ := hqo; omega
    rcases hmod4 with hm4 | hm4
    · have h2_ne1 : g ^ 2 ≠ 1 := fun h1 ↦ by
        have := Nat.le_of_dvd (by decide) (hord ▸ orderOf_dvd_of_pow_eq_one h1); omega
      have h2_neg1 : g ^ 2 ≠ -1 := fun h1 ↦ by
        have hg4 : g ^ 4 = 1 := by
          calc g ^ 4 = (g ^ 2) ^ 2 := by group
            _ = (-1) ^ 2 := by rw [h1]
            _ = 1 := by norm_num
        have := Nat.le_of_dvd (by decide) (hord ▸ orderOf_dvd_of_pow_eq_one hg4); omega
      have hsq_eq : ((g ^ 2 : Fˣ) : F) ^ ((q - 1) / 2) = 1 := by
        rw [Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_div_cancel' h2_dvd, hg_sub]
      have hneg_eq : (-1 : F) ^ ((q + 1) / 2) = -1 :=
        Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
      have hne1 : (1 : F) ≠ -1 := fun h ↦ by
        have h2 : (2 : F) = 0 := by linear_combination h
        exact absurd (map_ofNat (algebraMap F E) 2 ▸ h2 ▸ map_zero (algebraMap F E))
          (two_ne_zero_ext hchar)
      exact hfinish (g ^ 2) h2_ne1 h2_neg1 (Or.inr (by rw [hsq_eq, hneg_eq]; exact hne1))
    · have hg_half : (g : F) ^ ((q - 1) / 2) = -1 := by
        have hsq : ((g : F) ^ ((q - 1) / 2)) ^ 2 = 1 := by
          rw [← pow_mul, Nat.div_mul_cancel h2_dvd, hg_sub]
        have hne : (g : F) ^ ((q - 1) / 2) ≠ 1 := fun h1 ↦ by
          have hdvd := orderOf_dvd_of_pow_eq_one (Units.ext (by
            rw [Units.val_pow_eq_pow_val, Units.val_one]; exact h1) : g ^ ((q - 1) / 2) = 1)
          have hle := Nat.le_of_dvd (by omega) (hord ▸ hdvd); omega
        exact (sq_eq_one_iff.mp hsq).resolve_left hne
      have hneg_eq : (-1 : F) ^ ((q + 1) / 2) = 1 :=
        Even.neg_one_pow (Nat.even_iff.mpr (by omega))
      have hne1 : (-1 : F) ≠ 1 := fun h ↦ by
        have h2 : (2 : F) = 0 := by linear_combination -h
        exact absurd (map_ofNat (algebraMap F E) 2 ▸ h2 ▸ map_zero (algebraMap F E))
          (two_ne_zero_ext hchar)
      exact hfinish g hg_ne1 hg_ne_neg1 (Or.inr (by rw [hg_half, hneg_eq]; exact hne1))

end ClassAndMainTheorem

/-! ### 4. Concrete Domain Witnesses ($\mathbb{F}_{5^{12}}/\mathbb{F}_5$ and
$\mathbb{F}_{7^{10}}/\mathbb{F}_7$) -/

section ConcreteWitnesses

/-- Scoped primality instance for $p = 5$ used in concrete $\mathbb{F}_{5^{12}}$ witnesses. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Scoped primality instance for $p = 7$ used in concrete $\mathbb{F}_{7^{10}}$ witnesses. -/
scoped instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete intended-domain witness for Theorems 4.5 & 4.7 in the even case ($t = 6$,
$q = 5 > 3$): over $\mathbb{F}_{5^{12}} / \mathbb{F}_5$, there exists $m \in \mathbb{F}_{5^6}^*$
producing a scattered $\varphi_{m,5}$ of $\mathrm{\Gamma L}$-class $\ge 2$ that is not
equivalent to any previously known scattered polynomial. -/
theorem witness_even_galoisField_five_twelve :
    ∃ m ∈ midField (ZMod 5) (GaloisField 5 12) 6, m ≠ 0 ∧
      (quadrinomialMap (ZMod 5) (GaloisField 5 12) 6 1 m).IsScattered ∧
      2 ≤ Projectivization.gammaLClass (ZMod 5) (GaloisField 5 12)
        (Projectivization.linearSet (GaloisField 5 12)
          (LinearMap.graph (quadrinomialMap (ZMod 5) (GaloisField 5 12) 6 1 m))) ∧
      ¬ ∃ g : GaloisField 5 12 →ₗ[ZMod 5] GaloisField 5 12,
        IsPreviouslyKnownScattered (ZMod 5) (GaloisField 5 12) 6 g ∧
          (quadrinomialMap (ZMod 5) (GaloisField 5 12) 6 1 m).GammaLEquiv g :=
  exists_scattered_new_and_two_le_gammaLClass
    (by rw [ZMod.ringChar_zmod_n]; decide) (by decide)
    (Or.inl ⟨⟨3, rfl⟩, by rw [Nat.card_zmod]; decide⟩) (GaloisField.finrank 5 (by decide))

/-- Concrete intended-domain witness for Theorems 4.5 & 4.7 in the odd case ($t = 5$,
$q = 7 > 5$, $q \ne 9$): over $\mathbb{F}_{7^{10}} / \mathbb{F}_7$, there exists
$m \in \mathbb{F}_{7^5}^*$ producing a scattered $\varphi_{m,7}$ of $\mathrm{\Gamma L}$-class
$\ge 2$ that is not equivalent to any previously known scattered polynomial. -/
theorem witness_odd_galoisField_seven_ten :
    ∃ m ∈ midField (ZMod 7) (GaloisField 7 10) 5, m ≠ 0 ∧
      (quadrinomialMap (ZMod 7) (GaloisField 7 10) 5 1 m).IsScattered ∧
      2 ≤ Projectivization.gammaLClass (ZMod 7) (GaloisField 7 10)
        (Projectivization.linearSet (GaloisField 7 10)
          (LinearMap.graph (quadrinomialMap (ZMod 7) (GaloisField 7 10) 5 1 m))) ∧
      ¬ ∃ g : GaloisField 7 10 →ₗ[ZMod 7] GaloisField 7 10,
        IsPreviouslyKnownScattered (ZMod 7) (GaloisField 7 10) 5 g ∧
          (quadrinomialMap (ZMod 7) (GaloisField 7 10) 5 1 m).GammaLEquiv g :=
  exists_scattered_new_and_two_le_gammaLClass
    (by rw [ZMod.ringChar_zmod_n]; decide) (by decide)
    (Or.inr ⟨⟨2, rfl⟩, by rw [Nat.card_zmod]; decide, by rw [Nat.card_zmod]; decide⟩)
    (GaloisField.finrank 7 (by decide))

end ConcreteWitnesses

end Papers.arxiv_2402_14742
