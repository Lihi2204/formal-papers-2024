module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rostyslav Kozhan, Marcus Vaktnäs,
   "Angelesco and AT systems on the Unit Circle", arXiv:2410.12094,
   https://arxiv.org/abs/2410.12094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Group.Bounded
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import Papers.arxiv_2410_12094.Defs
public import Papers.arxiv_2410_12094.CaratheodoryKernel

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Laurent Polynomial Bridge, Two-Point Asymptotics, and Divided Differences

Under standard Lean axioms, this module develops the shared toolkit for two-point Hermite–Padé
approximation on the unit circle (`arXiv:2410.12094`, Sections 6–7):
* Pointwise evaluation `evalLaurent` on `LaurentPolynomial ℂ`, its unit bridge to
  `TauCeti.laurentEval`, injectivity, conjugate-reciprocal reversal `laurentSharp` intertwining
  `sharp`, and `MemLaurentSpan` bridging Laurent polynomial spans to `halfSpanEval` and
  `monicPhiAnsatz`.
* Two-point `Asymptotics.IsBigO` monotonicity for `halfPow` on `𝓝[≠] (0 : ℂ)` and
  `Bornology.cobounded ℂ`, reversal duality under `sharp`, asymptotic coefficient vanishing for
  `halfSpanEval`, and two-point Liouville vanishing.
* Series expansions and truncated partial-sum `IsBigO` remainder bounds for `weightedHerglotz` and
  `weightedHalfCaratheodory`, plus algebraic Cauchy and Carathéodory divided-difference operators
  `cauchyDivDiffPoly` and `caratheodoryDivDiffPoly` covering all four parity regimes.

## Source correspondence

`main.tex` (`arXiv:2410.12094`, Sections 6–7): `\label{eq:span}`, `\label{eq:upsilonhalf}`.
-/

@[expose] public section
noncomputable section

open Asymptotics Bornology Complex Filter Finset LaurentPolynomial MeasureTheory Metric Set
open scoped ComplexConjugate Real Topology

namespace Papers.arxiv_2410_12094

/-! ### Section 1: Laurent Polynomial Evaluation, Reversal, and Span Bridge -/

/-- Pointwise evaluation `∑ k, p.coeff k * z ^ k` of a complex Laurent polynomial on all of `ℂ`. -/
def evalLaurent (p : LaurentPolynomial ℂ) (z : ℂ) : ℂ := p.coeff.sum fun k a ↦ a * z ^ k

theorem evalLaurent_def (p : LaurentPolynomial ℂ) (z : ℂ) :
    evalLaurent p z = p.coeff.sum fun k a ↦ a * z ^ k := rfl
@[simp, grind =] theorem evalLaurent_zero (z : ℂ) : evalLaurent 0 z = 0 := by simp [evalLaurent]

theorem evalLaurent_add (p q : LaurentPolynomial ℂ) (z : ℂ) :
    evalLaurent (p + q) z = evalLaurent p z + evalLaurent q z :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

theorem evalLaurent_neg (p : LaurentPolynomial ℂ) (z : ℂ) :
    evalLaurent (-p) z = -evalLaurent p z :=
  eq_neg_of_add_eq_zero_left <| by rw [← evalLaurent_add, neg_add_cancel, evalLaurent_zero]

theorem evalLaurent_sub (p q : LaurentPolynomial ℂ) (z : ℂ) :
    evalLaurent (p - q) z = evalLaurent p z - evalLaurent q z := by
  rw [sub_eq_add_neg, evalLaurent_add, evalLaurent_neg, sub_eq_add_neg]

theorem evalLaurent_smul (c : ℂ) (p : LaurentPolynomial ℂ) (z : ℂ) :
    evalLaurent (c • p) z = c * evalLaurent p z := by
  rw [evalLaurent_def, AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
  simp only [evalLaurent_def, Finsupp.mul_sum, smul_eq_mul, mul_assoc]

theorem evalLaurent_finsetSum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial ℂ) (z : ℂ) :
    evalLaurent (∑ i ∈ s, f i) z = ∑ i ∈ s, evalLaurent (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, evalLaurent_add, ih, sum_insert hi]

@[simp, grind =] theorem evalLaurent_C_mul_T (a : ℂ) (k : ℤ) (z : ℂ) :
    evalLaurent (C a * T k) z = a * z ^ k := by
  rw [← single_eq_C_mul_T, evalLaurent_def, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (zero_mul _)]
@[simp, grind =] theorem evalLaurent_C (a : ℂ) (z : ℂ) : evalLaurent (C a) z = a := by
  simpa using evalLaurent_C_mul_T a 0 z
@[simp, grind =] theorem evalLaurent_T (k : ℤ) (z : ℂ) : evalLaurent (T k) z = z ^ k := by
  simpa using evalLaurent_C_mul_T 1 k z
@[simp, grind =] theorem evalLaurent_one (z : ℂ) : evalLaurent 1 z = 1 := by
  rw [← T_zero, evalLaurent_T, zpow_zero]

/-- Away from `0`, `evalLaurent p z` agrees with `TauCeti.laurentEval` at the unit `z`. -/
theorem evalLaurent_eq_laurentEval (p : LaurentPolynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    evalLaurent p z = TauCeti.laurentEval (Units.mk0 z hz) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [evalLaurent_add, hp, hq, map_add]
  | C_mul_T k a =>
    rw [evalLaurent_C_mul_T, map_mul, AlgHom.apply_laurentPolynomial_C_self, TauCeti.laurentEval_T,
      Units.val_zpow_eq_zpow_val, Units.val_mk0]

theorem evalLaurent_mul (p q : LaurentPolynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    evalLaurent (p * q) z = evalLaurent p z * evalLaurent q z := by
  rw [evalLaurent_eq_laurentEval _ hz, evalLaurent_eq_laurentEval _ hz,
    evalLaurent_eq_laurentEval _ hz, map_mul]

theorem integrable_evalLaurent_circle (p : LaurentPolynomial ℂ) (μ : Measure Circle)
    [IsFiniteMeasure μ] : Integrable (fun w : Circle ↦ evalLaurent p (w : ℂ)) μ := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    exact (hp.add hq).congr (Filter.Eventually.of_forall fun w ↦ (evalLaurent_add p q w).symm)
  | C_mul_T k a =>
    exact ((integrable_halfPow_circle 0 μ (2 * k)).const_mul a).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [evalLaurent_C_mul_T, halfPow_two_mul])

/-- Conjugate-reciprocal ring endomorphism `∑ a_k T^k ↦ ∑ conj(a_k) T^{-k}` on
`LaurentPolynomial ℂ`. -/
def laurentSharp : LaurentPolynomial ℂ →+* LaurentPolynomial ℂ :=
  (AddMonoidAlgebra.mapRingHom ℤ (starRingEnd ℂ)).comp LaurentPolynomial.invert.toRingHom

theorem laurentSharp_def (p : LaurentPolynomial ℂ) :
    laurentSharp p = AddMonoidAlgebra.mapRingHom ℤ (starRingEnd ℂ) (invert p) := rfl

@[simp, grind =] theorem coeff_laurentSharp (p : LaurentPolynomial ℂ) (k : ℤ) :
    (laurentSharp p).coeff k = starRingEnd ℂ (p.coeff (-k)) := by
  simp [laurentSharp, AddMonoidAlgebra.mapRingHom]

@[simp, grind =] theorem laurentSharp_zero : laurentSharp 0 = 0 := map_zero laurentSharp
@[simp, grind =] theorem laurentSharp_one : laurentSharp 1 = 1 := map_one laurentSharp
theorem laurentSharp_add (p q : LaurentPolynomial ℂ) :
    laurentSharp (p + q) = laurentSharp p + laurentSharp q := map_add laurentSharp p q
theorem laurentSharp_neg (p : LaurentPolynomial ℂ) : laurentSharp (-p) = -laurentSharp p :=
  map_neg laurentSharp p
theorem laurentSharp_sub (p q : LaurentPolynomial ℂ) :
    laurentSharp (p - q) = laurentSharp p - laurentSharp q := map_sub laurentSharp p q
theorem laurentSharp_mul (p q : LaurentPolynomial ℂ) :
    laurentSharp (p * q) = laurentSharp p * laurentSharp q := map_mul laurentSharp p q

@[simp, grind =] theorem laurentSharp_C (a : ℂ) : laurentSharp (C a) = C (starRingEnd ℂ a) := by
  ext k; simp only [coeff_laurentSharp, C_apply, neg_eq_zero]; split_ifs <;> simp

@[simp, grind =] theorem laurentSharp_T (k : ℤ) : laurentSharp (T k) = T (-k) := by
  ext m; simp only [coeff_laurentSharp, T_apply]; split_ifs <;> [simp; omega; omega; simp]

@[simp, grind =] theorem laurentSharp_laurentSharp (p : LaurentPolynomial ℂ) :
    laurentSharp (laurentSharp p) = p := by ext k; simp [coeff_laurentSharp]

/-- Pointwise reversal `sharp` intertwines `evalLaurent` with `laurentSharp` on all of `ℂ`. -/
@[simp, grind =] theorem sharp_evalLaurent (p : LaurentPolynomial ℂ) :
    sharp (evalLaurent p) = evalLaurent (laurentSharp p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    have hadd : evalLaurent (p + q) = evalLaurent p + evalLaurent q := funext (evalLaurent_add p q)
    rw [hadd, sharp_add, hp, hq, laurentSharp_add]; exact (funext (evalLaurent_add _ _)).symm
  | C_mul_T k a =>
    funext z
    have hm : evalLaurent (C a * T k) = fun w ↦ a * w ^ k := funext (evalLaurent_C_mul_T a k)
    rw [hm, sharp_const_mul]; dsimp only
    rw [sharp_zpow, laurentSharp_mul, laurentSharp_C, laurentSharp_T, evalLaurent_C_mul_T]

/-- Support-bounded predicate asserting that all nonzero Laurent coefficients of `p` lie in
`[a, b]`. -/
def MemLaurentSpan (a b : ℤ) (p : LaurentPolynomial ℂ) : Prop :=
  ∀ k ∈ p.coeff.support, a ≤ k ∧ k ≤ b

theorem memLaurentSpan_def (a b : ℤ) (p : LaurentPolynomial ℂ) :
    MemLaurentSpan a b p ↔ ∀ k ∈ p.coeff.support, a ≤ k ∧ k ≤ b := Iff.rfl

theorem memLaurentSpan_iff_coeff_eq_zero (a b : ℤ) (p : LaurentPolynomial ℂ) :
    MemLaurentSpan a b p ↔ ∀ k : ℤ, (k < a ∨ b < k) → p.coeff k = 0 := by
  rw [memLaurentSpan_def]; refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · by_contra hne; obtain ⟨_, _⟩ := h k (Finsupp.mem_support_iff.2 hne); omega
  · by_contra _; exact Finsupp.mem_support_iff.1 hk (h k (by omega))

@[simp] theorem memLaurentSpan_zero (a b : ℤ) : MemLaurentSpan a b 0 := by simp [MemLaurentSpan]
theorem memLaurentSpan_mono {a₁ b₁ a₂ b₂ : ℤ} {p : LaurentPolynomial ℂ} (ha : a₂ ≤ a₁)
    (hb : b₁ ≤ b₂) (hp : MemLaurentSpan a₁ b₁ p) : MemLaurentSpan a₂ b₂ p :=
  fun k hk ↦ ⟨ha.trans (hp k hk).1, (hp k hk).2.trans hb⟩
theorem memLaurentSpan_add {a b : ℤ} {p q : LaurentPolynomial ℂ} (hp : MemLaurentSpan a b p)
    (hq : MemLaurentSpan a b q) : MemLaurentSpan a b (p + q) :=
  fun k hk ↦ (mem_union.1 (Finsupp.support_add hk)).elim (hp k) (hq k)
theorem memLaurentSpan_neg {a b : ℤ} {p : LaurentPolynomial ℂ} (hp : MemLaurentSpan a b p) :
    MemLaurentSpan a b (-p) := fun k hk ↦ hp k (by simpa using hk)
theorem memLaurentSpan_sub {a b : ℤ} {p q : LaurentPolynomial ℂ} (hp : MemLaurentSpan a b p)
    (hq : MemLaurentSpan a b q) : MemLaurentSpan a b (p - q) := by
  rw [sub_eq_add_neg]; exact memLaurentSpan_add hp (memLaurentSpan_neg hq)
theorem memLaurentSpan_smul {a b : ℤ} (c : ℂ) {p : LaurentPolynomial ℂ}
    (hp : MemLaurentSpan a b p) : MemLaurentSpan a b (c • p) :=
  fun k hk ↦ hp k (Finsupp.support_smul hk)

theorem memLaurentSpan_finsetSum {ι : Type*} (s : Finset ι) {a b : ℤ}
    {f : ι → LaurentPolynomial ℂ} (hf : ∀ i ∈ s, MemLaurentSpan a b (f i)) :
    MemLaurentSpan a b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact memLaurentSpan_add (hf i (mem_insert_self i s))
      (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

theorem memLaurentSpan_C {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) (c : ℂ) :
    MemLaurentSpan a b (C c) := by
  rw [memLaurentSpan_iff_coeff_eq_zero]; intro k _; rw [C_apply]
  exact ite_eq_right_iff.2 fun _ ↦ by omega

theorem memLaurentSpan_C_mul_T {a b k : ℤ} (ha : a ≤ k) (hb : k ≤ b) (c : ℂ) :
    MemLaurentSpan a b (C c * T k) := fun m hm ↦ by
  have hmk := mem_singleton.1 (support_C_mul_T c k hm); exact ⟨hmk ▸ ha, hmk ▸ hb⟩

private lemma coeff_T_mul (s : ℤ) (p : LaurentPolynomial ℂ) (k : ℤ) :
    (T s * p).coeff k = p.coeff (k - s) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hp, hq,
      AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  | C_mul_T m a =>
    rw [← mul_comm (C a * T m), mul_assoc, ← T_add, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> [rfl; omega; omega; rfl]

theorem memLaurentSpan_T_mul {a b : ℤ} (s : ℤ) {p : LaurentPolynomial ℂ}
    (hp : MemLaurentSpan a b p) : MemLaurentSpan (a + s) (b + s) (T s * p) := by
  rw [memLaurentSpan_iff_coeff_eq_zero] at hp ⊢
  intro k hk; rw [coeff_T_mul]; exact hp (k - s) (by omega)

theorem memLaurentSpan_laurentSharp {a b : ℤ} {p : LaurentPolynomial ℂ}
    (hp : MemLaurentSpan a b p) : MemLaurentSpan (-b) (-a) (laurentSharp p) := by
  rw [memLaurentSpan_iff_coeff_eq_zero] at hp ⊢
  intro k hk; rw [coeff_laurentSharp, hp (-k) (by omega), map_zero]

theorem eq_zero_of_memLaurentSpan_of_lt {a b : ℤ} {p : LaurentPolynomial ℂ}
    (hab : b < a) (hp : MemLaurentSpan a b p) : p = 0 := by
  ext k; exact (memLaurentSpan_iff_coeff_eq_zero a b p).1 hp k (by omega)

/-- Laurent polynomial `∑ s : Fin d, C (c s) * T (a + s)` built from a length-`d` vector. -/
def ofHalfSpanCoeff (a : ℤ) {d : ℕ} (c : Fin d → ℂ) : LaurentPolynomial ℂ :=
  ∑ s : Fin d, C (c s) * T (a + (s : ℤ))

theorem ofHalfSpanCoeff_def (a : ℤ) {d : ℕ} (c : Fin d → ℂ) :
    ofHalfSpanCoeff a c = ∑ s : Fin d, C (c s) * T (a + (s : ℤ)) := rfl

theorem coeff_ofHalfSpanCoeff (a : ℤ) {d : ℕ} (c : Fin d → ℂ) (s : Fin d) :
    (ofHalfSpanCoeff a c).coeff (a + (s : ℤ)) = c s := by
  rw [ofHalfSpanCoeff, AddMonoidAlgebra.coeff_sum, sum_apply', sum_eq_single s]
  · simp [← single_eq_C_mul_T]
  · intro u _ hus
    have hne : a + (u : ℤ) ≠ a + (s : ℤ) := fun h ↦
      hus (Fin.ext (Int.ofNat.inj (add_left_cancel h)))
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne' hne]
  · exact fun hs ↦ (hs (mem_univ s)).elim

theorem memLaurentSpan_ofHalfSpanCoeff (a : ℤ) {d : ℕ} (c : Fin d → ℂ) :
    MemLaurentSpan a (a + (d : ℤ) - 1) (ofHalfSpanCoeff a c) :=
  memLaurentSpan_finsetSum univ fun s _ ↦ by
    have := s.isLt; exact memLaurentSpan_C_mul_T (by omega) (by omega) (c s)

theorem evalLaurent_ofHalfSpanCoeff (t₀ : ℝ) (a : ℤ) {d : ℕ} (c : Fin d → ℂ) :
    evalLaurent (ofHalfSpanCoeff a c) = halfSpanEval t₀ (2 * a) c := by
  funext z; rw [ofHalfSpanCoeff, evalLaurent_finsetSum, halfSpanEval_def]
  refine sum_congr rfl fun s _ ↦ ?_
  have hexp : 2 * a + 2 * (s : ℤ) = 2 * (a + (s : ℤ)) := by ring
  rw [evalLaurent_C_mul_T, hexp, halfPow_two_mul]

theorem ofHalfSpanCoeff_coeff_eq {a : ℤ} {d : ℕ} {p : LaurentPolynomial ℂ}
    (hp : MemLaurentSpan a (a + (d : ℤ) - 1) p) :
    ofHalfSpanCoeff a (fun s : Fin d ↦ p.coeff (a + (s : ℤ))) = p := by
  ext k; by_cases hk : a ≤ k ∧ k ≤ a + (d : ℤ) - 1
  · let idx : Fin d := ⟨(k - a).toNat, by omega⟩
    have hidx : a + (idx : ℤ) = k := by change a + ((k - a).toNat : ℤ) = k; omega
    simpa only [hidx] using coeff_ofHalfSpanCoeff a (fun s : Fin d ↦ p.coeff (a + (s : ℤ))) idx
  · rw [(memLaurentSpan_iff_coeff_eq_zero a (a + (d : ℤ) - 1) _).1
        (memLaurentSpan_ofHalfSpanCoeff a _) k (by omega),
      (memLaurentSpan_iff_coeff_eq_zero a (a + (d : ℤ) - 1) p).1 hp k (by omega)]

/-- Two Laurent polynomials agree if and only if their evaluations agree on `Circle`. -/
theorem evalLaurent_eq_on_circle_iff (p q : LaurentPolynomial ℂ) :
    (∀ z : Circle, evalLaurent p (z : ℂ) = evalLaurent q (z : ℂ)) ↔ p = q := by
  refine ⟨fun h ↦ sub_eq_zero.1 ?_, fun h ↦ h ▸ fun _ ↦ rfl⟩; set r := p - q
  by_cases hr : r.coeff.support.Nonempty
  · set a := r.coeff.support.min' hr; set d : ℕ := (r.coeff.support.max' hr - a + 1).toNat
    have hmem : MemLaurentSpan a (a + (d : ℤ) - 1) r := fun k hk ↦
      ⟨min'_le _ k hk, by have := le_max' _ k hk; omega⟩
    have heval := evalLaurent_ofHalfSpanCoeff 0 a (fun s : Fin d ↦ r.coeff (a + (s : ℤ)))
    rw [ofHalfSpanCoeff_coeff_eq hmem] at heval
    have hc0 : (fun s : Fin d ↦ r.coeff (a + (s : ℤ))) = 0 :=
      (halfSpanEval_eq_zero_on_circle_iff 0 (2 * a) _).1 fun z ↦ by
        rw [← congrFun heval (z : ℂ), evalLaurent_sub, h z, sub_self]
    rw [← ofHalfSpanCoeff_coeff_eq hmem, hc0]; simp [ofHalfSpanCoeff]
  · exact AddMonoidAlgebra.coeff_eq_zero.1
      (Finsupp.support_eq_empty.1 (not_nonempty_iff_eq_empty.1 hr))

theorem evalLaurent_injective : Function.Injective evalLaurent :=
  fun p q h ↦ (evalLaurent_eq_on_circle_iff p q).1 fun z ↦ congrFun h (z : ℂ)

/-- Equivalence between Laurent polynomials supported in `[a, a + d - 1]` and `halfSpanEval`
starting at `2 * a` of length `d`. -/
theorem exists_evalLaurent_memLaurentSpan_iff (t₀ : ℝ) (a : ℤ) (d : ℕ) (f : ℂ → ℂ) :
    (∃ p : LaurentPolynomial ℂ, MemLaurentSpan a (a + (d : ℤ) - 1) p ∧ evalLaurent p = f) ↔
      ∃ c : Fin d → ℂ, f = halfSpanEval t₀ (2 * a) c :=
  ⟨fun ⟨p, hp, hpf⟩ ↦ ⟨fun s ↦ p.coeff (a + (s : ℤ)), by
      rw [← hpf, ← evalLaurent_ofHalfSpanCoeff t₀ a, ofHalfSpanCoeff_coeff_eq hp]⟩,
   fun ⟨c, hcf⟩ ↦ ⟨ofHalfSpanCoeff a c, memLaurentSpan_ofHalfSpanCoeff a c,
      (evalLaurent_ofHalfSpanCoeff t₀ a c).trans hcf.symm⟩⟩

/-- Equivalence between monic Laurent polynomials supported in `[-L, L]` and `monicPhiAnsatz`. -/
theorem exists_evalLaurent_memLaurentSpan_coeff_eq_one_iff (t₀ : ℝ) (L : ℕ) (f : ℂ → ℂ) :
    (∃ p : LaurentPolynomial ℂ,
        MemLaurentSpan (-(L : ℤ)) (L : ℤ) p ∧ p.coeff (L : ℤ) = 1 ∧ evalLaurent p = f) ↔
      ∃ c : Fin (2 * L) → ℂ, f = monicPhiAnsatz t₀ (2 * L) c := by
  have hpow : ∀ z : ℂ, z ^ (L : ℤ) = halfPow t₀ z ((2 * L : ℕ) : ℤ) := fun z ↦ by
    have : ((2 * L : ℕ) : ℤ) = 2 * (L : ℤ) := by push_cast; ring
    rw [this, halfPow_two_mul]
  have hneg : -((2 * L : ℕ) : ℤ) = 2 * -(L : ℤ) := by push_cast; ring
  refine ⟨fun ⟨p, hp, hlead, hpf⟩ ↦ ?_, fun ⟨c, hcf⟩ ↦ ?_⟩
  · subst hpf; set q := p - T (L : ℤ)
    have hq : MemLaurentSpan (-(L : ℤ)) (-(L : ℤ) + ((2 * L : ℕ) : ℤ) - 1) q := by
      rw [memLaurentSpan_iff_coeff_eq_zero]; intro k hk
      change p.coeff k - (T (L : ℤ) : LaurentPolynomial ℂ).coeff k = 0
      rw [T_apply]; split_ifs with hkL
      · subst hkL; simp [hlead]
      · simp [(memLaurentSpan_iff_coeff_eq_zero _ _ p).1 hp k (by omega)]
    obtain ⟨c, hc⟩ := (exists_evalLaurent_memLaurentSpan_iff t₀ (-(L : ℤ)) (2 * L) _).1 ⟨q, hq, rfl⟩
    exact ⟨c, funext fun z ↦ by
      have hpq : p = T (L : ℤ) + q := by simp [q]
      rw [hpq, evalLaurent_add, evalLaurent_T, hc, monicPhiAnsatz_def, hpow z, hneg]⟩
  · subst hcf; refine ⟨T (L : ℤ) + ofHalfSpanCoeff (-(L : ℤ)) c, ?_, ?_, funext fun z ↦ by
      rw [evalLaurent_add, evalLaurent_T, evalLaurent_ofHalfSpanCoeff t₀, monicPhiAnsatz_def,
        hpow z, hneg]⟩
    · refine memLaurentSpan_add ?_ (memLaurentSpan_mono (le_refl _) (by omega)
        (memLaurentSpan_ofHalfSpanCoeff (-(L : ℤ)) c))
      simpa using memLaurentSpan_C_mul_T (a := -(L : ℤ)) (b := (L : ℤ)) (by omega) (le_refl _) 1
    · have h0 := (memLaurentSpan_iff_coeff_eq_zero _ _ _).1
        (memLaurentSpan_ofHalfSpanCoeff (-(L : ℤ)) c) (L : ℤ) (Or.inr (by omega))
      change (T (L : ℤ) : LaurentPolynomial ℂ).coeff (L : ℤ) + _ = 1; simp [h0]

/-! ### Section 2: `IsBigO` Monotonicity, `sharp` Duality, and Coefficient Vanishing -/

theorem norm_halfPow_eq_sqrt_zpow (t₀ : ℝ) (z : ℂ) (m : ℤ) :
    ‖halfPow t₀ z m‖ = Real.sqrt ‖z‖ ^ m := norm_halfPow t₀ z m

theorem isBigO_halfPow_nhdsNE_zero {t₀ : ℝ} {m₁ m₂ : ℤ} (hm : m₁ ≤ m₂) :
    (fun z ↦ halfPow t₀ z m₂) =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z m₁) := by
  rw [isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds (0 : ℂ) zero_lt_one),
    self_mem_nhdsWithin] with z hzball hz0
  rw [one_mul, norm_halfPow, norm_halfPow]
  exact zpow_le_zpow_right_of_le_one₀ (Real.sqrt_pos.2 (norm_pos_iff.2 hz0))
    (Real.sqrt_le_one.2 (by simpa using hzball)) hm

theorem isBigO_halfPow_cobounded {t₀ : ℝ} {m₁ m₂ : ℤ} (hm : m₁ ≤ m₂) :
    (fun z ↦ halfPow t₀ z m₁) =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z m₂) := by
  rw [isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz1
  rw [one_mul, norm_halfPow, norm_halfPow]; exact zpow_le_zpow_right₀ (Real.one_le_sqrt.2 hz1) hm

theorem isBigO_zpow_nhdsNE_zero {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    (fun z : ℂ ↦ z ^ k₂) =O[𝓝[≠] (0 : ℂ)] (fun z : ℂ ↦ z ^ k₁) := by
  simpa only [halfPow_two_mul 0] using
    isBigO_halfPow_nhdsNE_zero (t₀ := 0) (m₁ := 2 * k₁) (m₂ := 2 * k₂) (by omega)

theorem isBigO_zpow_cobounded {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    (fun z : ℂ ↦ z ^ k₁) =O[Bornology.cobounded ℂ] (fun z : ℂ ↦ z ^ k₂) := by
  simpa only [halfPow_two_mul 0] using
    isBigO_halfPow_cobounded (t₀ := 0) (m₁ := 2 * k₁) (m₂ := 2 * k₂) (by omega)

private lemma tendsto_inv_conj_nhdsNE_zero_cobounded :
    Tendsto (fun z : ℂ ↦ (starRingEnd ℂ z)⁻¹) (𝓝[≠] (0 : ℂ)) (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]; intro R
  have hBpos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (inv_pos.2 hBpos)),
    self_mem_nhdsWithin] with z hzball hz0
  have hlt : ‖z‖ < (max R 1)⁻¹ := by simpa using hzball
  have hBle : max R 1 ≤ ‖z‖⁻¹ := (le_inv_comm₀ hBpos (norm_pos_iff.2 hz0)).2 hlt.le
  simpa [norm_inv, Complex.norm_conj] using (le_max_left R 1).trans hBle

private lemma tendsto_inv_conj_cobounded_nhdsNE_zero :
    Tendsto (fun z : ℂ ↦ (starRingEnd ℂ z)⁻¹) (Bornology.cobounded ℂ) (𝓝[≠] (0 : ℂ)) := by
  rw [tendsto_nhdsWithin_iff]; refine ⟨Metric.tendsto_nhds.2 fun ε hε ↦ ?_, ?_⟩
  · filter_upwards [eventually_cobounded_le_norm (E := ℂ) (ε⁻¹ + 1)] with z hz
    have hlt : ‖z‖⁻¹ < ε := by rw [← inv_inv ε]; exact inv_strictAnti₀ (inv_pos.2 hε) (by linarith)
    simpa [dist_zero_right, norm_inv, Complex.norm_conj] using hlt
  · filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz1
    simp [norm_pos_iff.1 (zero_lt_one.trans_le hz1)]

/-- General `IsBigO` duality under `sharp` between `𝓝[≠] (0 : ℂ)` and `Bornology.cobounded ℂ`. -/
theorem isBigO_sharp_nhdsNE_zero_iff_cobounded (f g : ℂ → ℂ) :
    (sharp f =O[𝓝[≠] (0 : ℂ)] sharp g) ↔ (f =O[Bornology.cobounded ℂ] g) := by
  simp only [isBigO_iff]; refine ⟨fun ⟨K, hK⟩ ↦ ⟨K, ?_⟩, fun ⟨K, hK⟩ ↦ ⟨K, ?_⟩⟩
  · filter_upwards [tendsto_inv_conj_cobounded_nhdsNE_zero.eventually hK] with z hz
    simpa [sharp_apply, map_inv₀, Complex.conj_conj, Complex.norm_conj] using hz
  · filter_upwards [tendsto_inv_conj_nhdsNE_zero_cobounded.eventually hK] with z hz
    simpa [sharp_apply, Complex.norm_conj] using hz

theorem isBigO_sharp_nhdsNE_zero_iff (t₀ : ℝ) (f : ℂ → ℂ) (m : ℤ) :
    (sharp f =O[𝓝[≠] (0 : ℂ)] fun z ↦ halfPow t₀ z m) ↔
      (f =O[Bornology.cobounded ℂ] fun z ↦ halfPow t₀ z (-m)) := by
  have hpow : (fun z ↦ halfPow t₀ z m) = sharp (fun w ↦ halfPow t₀ w (-m)) := by
    funext z; rw [sharp_halfPow, neg_neg]
  rw [hpow, isBigO_sharp_nhdsNE_zero_iff_cobounded]

theorem isBigO_sharp_cobounded_iff (t₀ : ℝ) (f : ℂ → ℂ) (m : ℤ) :
    (sharp f =O[Bornology.cobounded ℂ] fun z ↦ halfPow t₀ z m) ↔
      (f =O[𝓝[≠] (0 : ℂ)] fun z ↦ halfPow t₀ z (-m)) := by
  have h := (isBigO_sharp_nhdsNE_zero_iff t₀ (sharp f) (-m)).symm; rwa [sharp_sharp, neg_neg] at h

/-- Asymptotic coefficient vanishing at `0` for `halfSpanEval`. -/
theorem coeff_eq_zero_of_halfSpanEval_isBigO_zero {t₀ : ℝ} {start M : ℤ} {d : ℕ} {c : Fin d → ℂ}
    (hO : halfSpanEval t₀ start c =O[𝓝[≠] (0 : ℂ)] fun z ↦ halfPow t₀ z M)
    (s : Fin d) (hs : start + 2 * (s : ℤ) < M) : c s = 0 := by
  suffices hall : ∀ (n : ℕ) (hn : n < d), start + 2 * (n : ℤ) < M → c ⟨n, hn⟩ = 0 from
    hall s.1 s.2 hs
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hnM; set s₀ : Fin d := ⟨n, hn⟩
    obtain ⟨K, _, hC⟩ := isBigO_iff'.1
      (hO.trans (isBigO_halfPow_nhdsNE_zero (m₁ := start + 2 * (n : ℤ) + 1) (by omega)))
    set tail : ℂ → ℂ := fun z ↦ ∑ u ∈ univ.filter (s₀ < ·), c u * z ^ ((u : ℕ) - n)
    have hfactor : ∀ {z : ℂ}, z ≠ 0 →
        halfSpanEval t₀ start c z = halfPow t₀ z (start + 2 * (n : ℤ)) * (c s₀ + tail z) := by
      intro z hz0; rw [halfSpanEval_def, ← sum_filter_add_sum_filter_not univ (· < s₀)]
      have hlow : (∑ u ∈ univ.filter (· < s₀), c u * halfPow t₀ z (start + 2 * (u : ℤ))) = 0 :=
        sum_eq_zero fun u hu ↦ by
          have hlt : (u : ℕ) < n := Fin.lt_def.1 (Finset.mem_filter.1 hu).2
          simp [ih u.1 hlt u.2 (by omega)]
      have hge_eq : univ.filter (¬ · < s₀) = insert s₀ (univ.filter (s₀ < ·)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
          Fin.lt_def]
        change ¬ (u : ℕ) < n ↔ (u : ℕ) = n ∨ n < (u : ℕ); omega
      rw [hlow, zero_add, hge_eq, sum_insert (by simp)]
      have htail_eq : (∑ u ∈ univ.filter (s₀ < ·), c u * halfPow t₀ z (start + 2 * (u : ℤ))) =
          halfPow t₀ z (start + 2 * (n : ℤ)) * tail z := by
        rw [mul_sum]; refine sum_congr rfl fun u hu ↦ ?_
        have hlt : n < (u : ℕ) := Fin.lt_def.1 (Finset.mem_filter.1 hu).2
        have hexp : start + 2 * (u : ℤ) =
            (start + 2 * (n : ℤ)) + 2 * (((u : ℕ) - n : ℕ) : ℤ) := by omega
        rw [hexp, halfPow_add hz0, halfPow_two_mul_natCast]; ring
      rw [htail_eq]; change c s₀ * _ + _ * tail z = _; ring
    have htail_lim : Tendsto (fun z ↦ ‖c s₀ + tail z‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖c s₀‖) := by
      have htail_cont : Continuous tail := by
        classical
        change Continuous fun z : ℂ ↦ ∑ u ∈ univ.filter (s₀ < ·), c u * z ^ ((u : ℕ) - n)
        induction (univ.filter (s₀ < ·)) using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert u S hu ihS =>
          simp_rw [sum_insert hu]; exact (continuous_const.mul (continuous_pow _)).add ihS
      have ht0 : tail 0 = 0 := sum_eq_zero fun u hu ↦ by
        have hlt : n < (u : ℕ) := Fin.lt_def.1 (Finset.mem_filter.1 hu).2
        simp [zero_pow (by omega : (u : ℕ) - n ≠ 0)]
      have hv0 : ‖c s₀ + tail 0‖ = ‖c s₀‖ := by simp [ht0]
      rw [← hv0]; exact ((continuous_norm.comp
        (continuous_const.add htail_cont)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hbound : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖c s₀ + tail z‖ ≤ K * Real.sqrt ‖z‖ := by
      filter_upwards [hC, self_mem_nhdsWithin] with z hzC hz0
      rw [hfactor hz0, norm_mul, norm_halfPow, norm_halfPow] at hzC
      have hpos : 0 < Real.sqrt ‖z‖ := Real.sqrt_pos.2 (norm_pos_iff.2 hz0)
      have hzpow_pos : 0 < Real.sqrt ‖z‖ ^ (start + 2 * (n : ℤ)) := zpow_pos hpos _
      rw [zpow_add_one₀ hpos.ne'] at hzC; nlinarith
    have hsqrt_lim : Tendsto (fun z : ℂ ↦ K * Real.sqrt ‖z‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have h0 : K * Real.sqrt ‖(0 : ℂ)‖ = 0 := by simp
      rw [← h0]; exact ((continuous_const.mul
        (Real.continuous_sqrt.comp continuous_norm)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    exact norm_eq_zero.1 (tendsto_nhds_unique htail_lim
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hsqrt_lim))

/-- Asymptotic coefficient vanishing at `∞` for `halfSpanEval`. -/
theorem coeff_eq_zero_of_halfSpanEval_isBigO_cobounded {t₀ : ℝ} {start M : ℤ} {d : ℕ}
    {c : Fin d → ℂ} (hO : halfSpanEval t₀ start c =O[Bornology.cobounded ℂ] fun z ↦ halfPow t₀ z M)
    (s : Fin d) (hs : M < start + 2 * (s : ℤ)) : c s = 0 := by
  have hO0 : sharp (halfSpanEval t₀ start c) =O[𝓝[≠] (0 : ℂ)] fun z ↦ halfPow t₀ z (-M) := by
    rw [isBigO_sharp_nhdsNE_zero_iff, neg_neg]; exact hO
  rw [funext (sharp_halfSpanEval t₀ start c)] at hO0
  have hrev_lt : (-start - 2 * ((d : ℤ) - 1)) + 2 * ((s.rev : ℕ) : ℤ) < -M := by
    have := Fin.val_rev s; have := s.isLt; omega
  simpa using coeff_eq_zero_of_halfSpanEval_isBigO_zero hO0 s.rev hrev_lt

/-- Two-point Liouville vanishing for `halfSpanEval`. -/
theorem eq_zero_of_halfSpanEval_isBigO_zero_and_cobounded {t₀ : ℝ} {start M₀ M_inf : ℤ} {d : ℕ}
    {c : Fin d → ℂ} (hO0 : halfSpanEval t₀ start c =O[𝓝[≠] (0 : ℂ)] fun z ↦ halfPow t₀ z M₀)
    (hOinf : halfSpanEval t₀ start c =O[Bornology.cobounded ℂ] fun z ↦ halfPow t₀ z M_inf)
    (hM : M_inf < M₀) : c = 0 := by
  funext s; by_cases hs : start + 2 * (s : ℤ) < M₀
  · exact coeff_eq_zero_of_halfSpanEval_isBigO_zero hO0 s hs
  · exact coeff_eq_zero_of_halfSpanEval_isBigO_cobounded hOinf s (by omega)

/-! ### Section 3: Weighted Carathéodory and Half-Carathéodory Remainder Asymptotics -/

private lemma integrable_mul_halfPow_circle {t₀ : ℝ} {μ : Measure Circle} {g : Circle → ℂ}
    (hg : Integrable g μ) (m : ℤ) : Integrable (fun w : Circle ↦ g w * halfPow t₀ (w : ℂ) m) μ :=
  Integrable.mono' hg.norm
    (hg.aestronglyMeasurable.mul
      (((measurable_halfPow t₀ m).comp continuous_subtype_val.measurable).aestronglyMeasurable))
    (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma integrable_mul_zpow_circle {μ : Measure Circle} {g : Circle → ℂ}
    (hg : Integrable g μ) (k : ℤ) : Integrable (fun w : Circle ↦ g w * (w : ℂ) ^ k) μ := by
  simpa only [halfPow_two_mul 0] using integrable_mul_halfPow_circle (t₀ := 0) hg (2 * k)

private lemma integrable_div_circle_sub {μ : Measure Circle} {g : Circle → ℂ}
    (hg : Integrable g μ) {z : ℂ} (hz : ‖z‖ ≠ 1) :
    Integrable (fun w : Circle ↦ g w / ((w : ℂ) - z)) μ := by
  have hpos : 0 < |1 - ‖z‖| := abs_pos.2 (sub_ne_zero.2 hz.symm)
  have hcont : Continuous (fun w : Circle ↦ ((w : ℂ) - z)⁻¹) :=
    Continuous.inv₀ (continuous_subtype_val.sub continuous_const) fun w h ↦
      hz (by rw [← sub_eq_zero.1 h, Circle.norm_coe])
  refine Integrable.mono' (hg.norm.mul_const |1 - ‖z‖|⁻¹)
    (hg.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun w ↦ ?_)
  have hge : |1 - ‖z‖| ≤ ‖(w : ℂ) - z‖ := by
    simpa [Circle.norm_coe] using abs_norm_sub_norm_le (w : ℂ) z
  rw [div_eq_mul_inv, norm_mul, norm_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos hge) (norm_nonneg _)

private lemma integral_tsum_unit {μ : Measure Circle} {g : Circle → ℂ} (hg : Integrable g μ)
    {φ : ℕ → Circle → ℂ} (hint : ∀ k, Integrable (fun w ↦ g w * φ k w) μ)
    (hunit : ∀ k w, ‖φ k w‖ = 1) {c : ℕ → ℂ} (hc : Summable fun k ↦ ‖c k‖) :
    Integrable (fun w ↦ ∑' k, g w * φ k w * c k) μ ∧
      (∫ w, (∑' k, g w * φ k w * c k) ∂μ) = ∑' k, (∫ w, g w * φ k w ∂μ) * c k := by
  have hF_int : ∀ k, Integrable (fun w ↦ g w * φ k w * c k) μ := fun k ↦ (hint k).mul_const (c k)
  have hbound : ∀ k w, ‖g w * φ k w * c k‖ ≤ ‖c k‖ * ‖g w‖ := fun k w ↦ by
    rw [norm_mul, norm_mul, hunit k w, mul_one, mul_comm]
  have hsum_w : ∀ w, Summable (fun k ↦ ‖g w * φ k w * c k‖) := fun w ↦
    (hc.mul_right ‖g w‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hbound k w)
  have htsum_int : Integrable (fun w ↦ ∑' k, g w * φ k w * c k) μ :=
    Integrable.mono' (hg.norm.const_mul (∑' k, ‖c k‖))
      (.tsum fun k ↦ (hF_int k).aestronglyMeasurable) <|
      Filter.Eventually.of_forall fun w ↦ (norm_tsum_le_tsum_norm (hsum_w w)).trans <|
        (Summable.tsum_le_tsum (fun k ↦ hbound k w) (hsum_w w)
          (hc.mul_right ‖g w‖)).trans_eq tsum_mul_right
  have hnorm_sum : Summable (fun k ↦ ∫ w, ‖g w * φ k w * c k‖ ∂μ) :=
    (hc.mul_right (∫ w, ‖g w‖ ∂μ)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦
        (integral_mono (hF_int k).norm (hg.norm.const_mul ‖c k‖) (hbound k)).trans_eq
          (integral_const_mul ‖c k‖ _)
  refine ⟨htsum_int, (integral_tsum_of_summable_integral_norm hF_int hnorm_sum).symm.trans ?_⟩
  exact tsum_congr fun k ↦ integral_mul_const (c k) _

private lemma norm_tsum_sub_range_le {a : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M) (ha : ∀ k, ‖a k‖ ≤ M)
    {q : ℂ} (hq : ‖q‖ ≤ 1 / 2) (N : ℕ) :
    ‖(∑' k : ℕ, a k * q ^ k) - ∑ k ∈ range N, a k * q ^ k‖ ≤
      (M * ∑' k : ℕ, (1 / 2 : ℝ) ^ k) * ‖q ^ N‖ := by
  have hhalf : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable (fun k : ℕ ↦ a k * q ^ k) :=
    Summable.of_norm <| (hhalf.mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul (ha k) (pow_le_pow_left₀ (norm_nonneg q) hq k) (by positivity) hM
  have hmaj : ∀ k, ‖a (k + N) * q ^ (k + N)‖ ≤ (M * ‖q ^ N‖) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [add_comm k N, pow_add, ← mul_assoc, norm_mul, norm_mul, norm_pow q k]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (ha (N + k)) (norm_nonneg _))
      (pow_le_pow_left₀ (norm_nonneg q) hq k) (by positivity) (by positivity)
  have hsum_shift : Summable (fun k : ℕ ↦ ‖a (k + N) * q ^ (k + N)‖) :=
    (hhalf.mul_left (M * ‖q ^ N‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmaj
  rw [sub_eq_of_eq_add' (Summable.sum_add_tsum_nat_add N hsum).symm]
  exact (norm_tsum_le_tsum_norm hsum_shift).trans
    ((Summable.tsum_le_tsum hmaj hsum_shift (hhalf.mul_left _)).trans_eq
      (by rw [tsum_mul_left]; ring))

private lemma isBigO_tsum_sub_range {l : Filter ℂ} {φ pre ψ : ℂ → ℂ} {c d : ℂ} {a : ℕ → ℂ}
    {M : ℝ} (hM : 0 ≤ M) (ha : ∀ k, ‖a k‖ ≤ M) (N : ℕ)
    (hev : ∀ᶠ z in l, ‖ψ z‖ ≤ 1 / 2 ∧
      φ z = (c + d * ∑' k, a k * (pre z * ψ z ^ k)) -
        (c + d * ∑ k ∈ range N, a k * (pre z * ψ z ^ k))) :
    φ =O[l] (fun z ↦ pre z * ψ z ^ N) := by
  rw [isBigO_iff]; refine ⟨‖d‖ * (M * ∑' k : ℕ, (1 / 2 : ℝ) ^ k), ?_⟩
  filter_upwards [hev] with z ⟨hq, hφ⟩
  have hf1 : (∑' k, a k * (pre z * ψ z ^ k)) = pre z * ∑' k, a k * ψ z ^ k := by
    rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
  have hf2 : (∑ k ∈ range N, a k * (pre z * ψ z ^ k)) = pre z * ∑ k ∈ range N, a k * ψ z ^ k := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  have hsub : φ z = (d * pre z) * ((∑' k, a k * ψ z ^ k) - ∑ k ∈ range N, a k * ψ z ^ k) := by
    rw [hφ, hf1, hf2]; ring
  rw [hsub, norm_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_tsum_sub_range_le hM ha hq N)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by rw [norm_mul (pre z)]; ring)

private lemma norm_integral_mul_halfPow_le {t₀ : ℝ} {μ : Measure Circle} (g : Circle → ℂ) (m : ℤ) :
    ‖∫ w, g w * halfPow t₀ (w : ℂ) m ∂μ‖ ≤ ∫ w, ‖g w‖ ∂μ :=
  (norm_integral_le_integral_norm _).trans_eq <|
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- Weighted Carathéodory transform `∫ ((w + z) / (w - z)) * g(w) dμ(w)` on `ℂ`. -/
def weightedHerglotz (μ : Measure Circle) (g : Circle → ℂ) (z : ℂ) : ℂ :=
  ∫ w : Circle, ((w : ℂ) + z) / ((w : ℂ) - z) * g w ∂μ

theorem weightedHerglotz_def (μ : Measure Circle) (g : Circle → ℂ) (z : ℂ) :
    weightedHerglotz μ g z = ∫ w : Circle, ((w : ℂ) + z) / ((w : ℂ) - z) * g w ∂μ := rfl
@[simp, grind =] theorem weightedHerglotz_zero_right (μ : Measure Circle) (z : ℂ) :
    weightedHerglotz μ 0 z = 0 := by simp [weightedHerglotz]
@[simp, grind =] theorem weightedHerglotz_one (μ : Measure Circle) (z : ℂ) :
    weightedHerglotz μ (fun _ ↦ 1) z = μ.herglotzTransform z := by
  simp [weightedHerglotz, Measure.herglotzTransform_def]
@[simp, grind =] theorem weightedHerglotz_zero (μ : Measure Circle) (g : Circle → ℂ) :
    weightedHerglotz μ g 0 = ∫ w : Circle, g w ∂μ :=
  integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
    have := Circle.coe_ne_zero w; simp [this])

/-- Interior power-series expansion of `weightedHerglotz μ g z` on `‖z‖ < 1`. -/
theorem weightedHerglotz_eq_tsum_of_norm_lt_one {μ : Measure Circle} {g : Circle → ℂ}
    (hg : Integrable g μ) {z : ℂ} (hz : ‖z‖ < 1) :
    weightedHerglotz μ g z =
      (∫ w, g w ∂μ) + 2 * ∑' k : ℕ, (∫ w, g w * (w : ℂ) ^ (-((k : ℤ) + 1)) ∂μ) * z ^ (k + 1) := by
  have hnorm : ∀ k : ℕ, ‖z ^ (k + 1)‖ = ‖z‖ ^ (k + 1) := fun _ ↦ norm_pow _ _
  rw [weightedHerglotz_def]
  have hc : (fun w : Circle ↦ ((w : ℂ) + z) / ((w : ℂ) - z) * g w) =
      fun w : Circle ↦ g w + 2 * ∑' k : ℕ, g w * (w : ℂ) ^ (-((k : ℤ) + 1)) * z ^ (k + 1) := by
    funext w; rw [caratheodoryKernel_eq_tsum_of_norm_lt_one w hz, add_mul, one_mul, mul_assoc,
      ← tsum_mul_right]; congr 2; exact tsum_congr fun _ ↦ by ring
  obtain ⟨hi, heq⟩ := integral_tsum_unit hg (fun k ↦ integrable_mul_zpow_circle hg _)
    (fun _ _ ↦ by simp [norm_zpow, Circle.norm_coe]) (c := fun k ↦ z ^ (k + 1))
    (by simp_rw [hnorm]; exact
      (summable_geometric_of_lt_one (norm_nonneg z) hz).comp_injective (add_left_injective 1))
  rw [hc, integral_add hg (hi.const_mul 2), integral_const_mul, heq]

/-- Exterior Laurent-series expansion of `weightedHerglotz μ g z` on `1 < ‖z‖`. -/
theorem weightedHerglotz_eq_tsum_of_one_lt_norm {μ : Measure Circle} {g : Circle → ℂ}
    (hg : Integrable g μ) {z : ℂ} (hz : 1 < ‖z‖) :
    weightedHerglotz μ g z = -(∫ w, g w ∂μ) -
      2 * ∑' k : ℕ, (∫ w, g w * (w : ℂ) ^ ((k : ℤ) + 1) ∂μ) * z ^ (-((k : ℤ) + 1)) := by
  have hnorm : ∀ k : ℕ, ‖z ^ (-((k : ℤ) + 1))‖ = ‖z⁻¹‖ ^ (k + 1) := fun k ↦ by
    have hexp : -((k : ℤ) + 1) = -(((k + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [hexp, zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow, norm_inv]
  rw [weightedHerglotz_def]
  have hc : (fun w : Circle ↦ ((w : ℂ) + z) / ((w : ℂ) - z) * g w) = fun w : Circle ↦
      -g w - 2 * ∑' k : ℕ, g w * (w : ℂ) ^ ((k : ℤ) + 1) * z ^ (-((k : ℤ) + 1)) := by
    funext w; rw [caratheodoryKernel_eq_tsum_of_one_lt_norm w hz, sub_mul, neg_one_mul, mul_assoc,
      ← tsum_mul_right]; congr 2; exact tsum_congr fun _ ↦ by ring
  obtain ⟨hi, heq⟩ := integral_tsum_unit hg (fun k ↦ integrable_mul_zpow_circle hg _)
    (fun _ _ ↦ by simp [norm_zpow, Circle.norm_coe]) (c := fun k ↦ z ^ (-((k : ℤ) + 1)))
    (by simp_rw [hnorm]; exact (summable_geometric_of_lt_one (norm_nonneg _)
      (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz)).comp_injective (add_left_injective 1))
  have hsub := integral_sub (f := fun w : Circle ↦ -g w) hg.neg (hi.const_mul 2)
  rw [hc, hsub, integral_neg, integral_const_mul, heq]

/-- Truncated partial-sum asymptotic at `0` for `weightedHerglotz`. -/
theorem weightedHerglotz_sub_sum_isBigO_nhdsNE_zero {μ : Measure Circle} {g : Circle → ℂ}
    (hg : Integrable g μ) (N : ℕ) :
    (fun z ↦ weightedHerglotz μ g z - ((∫ w, g w ∂μ) +
      2 * ∑ k ∈ range N, (∫ w, g w * (w : ℂ) ^ (-((k : ℤ) + 1)) ∂μ) * z ^ (k + 1)))
      =O[𝓝[≠] (0 : ℂ)] (fun z ↦ z ^ (N + 1)) := by
  have ha : ∀ k : ℕ, ‖∫ w, g w * (w : ℂ) ^ (-((k : ℤ) + 1)) ∂μ‖ ≤ ∫ w, ‖g w‖ ∂μ := fun k ↦ by
    simpa only [halfPow_two_mul 0] using
      norm_integral_mul_halfPow_le (t₀ := 0) (μ := μ) g (2 * -((k : ℤ) + 1))
  simpa only [← pow_succ'] using isBigO_tsum_sub_range (l := 𝓝[≠] (0 : ℂ))
    (pre := fun z ↦ z) (ψ := fun z ↦ z) (c := ∫ w, g w ∂μ) (d := 2)
    (integral_nonneg fun _ ↦ norm_nonneg _) ha N <| by
      filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds (0 : ℂ)
        (by norm_num : (0 : ℝ) < 1 / 2))] with z hzball
      have hzle : ‖z‖ ≤ 1 / 2 := by simpa using hzball
      refine ⟨hzle, ?_⟩
      rw [weightedHerglotz_eq_tsum_of_norm_lt_one hg (hzle.trans_lt (by norm_num))]
      simp_rw [pow_succ']

/-- Truncated partial-sum asymptotic at `∞` for `weightedHerglotz`. -/
theorem weightedHerglotz_sub_sum_isBigO_cobounded {μ : Measure Circle} {g : Circle → ℂ}
    (hg : Integrable g μ) (N : ℕ) :
    (fun z ↦ weightedHerglotz μ g z - (-(∫ w, g w ∂μ) -
      2 * ∑ k ∈ range N, (∫ w, g w * (w : ℂ) ^ ((k : ℤ) + 1) ∂μ) * z ^ (-((k : ℤ) + 1))))
      =O[Bornology.cobounded ℂ] (fun z ↦ z ^ (-((N : ℤ) + 1))) := by
  have ha : ∀ k : ℕ, ‖∫ w, g w * (w : ℂ) ^ ((k : ℤ) + 1) ∂μ‖ ≤ ∫ w, ‖g w‖ ∂μ := fun k ↦ by
    simpa only [halfPow_two_mul 0] using
      norm_integral_mul_halfPow_le (t₀ := 0) (μ := μ) g (2 * ((k : ℤ) + 1))
  have hpow : ∀ (z : ℂ) (k : ℕ), z ^ (-((k : ℤ) + 1)) = z⁻¹ * (z⁻¹) ^ k := fun z k ↦ by
    have hexp : -((k : ℤ) + 1) = -(((k + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [hexp, zpow_neg, zpow_natCast, ← inv_pow, pow_succ']
  simpa only [← hpow] using isBigO_tsum_sub_range (l := Bornology.cobounded ℂ)
    (pre := fun z ↦ z⁻¹) (ψ := fun z ↦ z⁻¹) (c := -(∫ w, g w ∂μ)) (d := -2)
    (integral_nonneg fun _ ↦ norm_nonneg _) ha N <| by
      filter_upwards [eventually_cobounded_le_norm (E := ℂ) 2] with z hz2
      refine ⟨by rw [norm_inv, one_div]; exact inv_anti₀ zero_lt_two hz2, ?_⟩
      rw [weightedHerglotz_eq_tsum_of_one_lt_norm hg (by linarith)]; simp_rw [hpow]; ring

/-- Weighted half-integer Carathéodory transform
`∫ branchSqrt t₀ w * branchSqrt t₀ z / (w - z) * g(w) dμ(w)`. -/
def weightedHalfCaratheodory (t₀ : ℝ) (μ : Measure Circle) (g : Circle → ℂ) (z : ℂ) : ℂ :=
  ∫ w : Circle, branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z) * g w ∂μ

theorem weightedHalfCaratheodory_def (t₀ : ℝ) (μ : Measure Circle) (g : Circle → ℂ) (z : ℂ) :
    weightedHalfCaratheodory t₀ μ g z =
      ∫ w : Circle, branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z) * g w ∂μ := rfl
@[simp, grind =] theorem weightedHalfCaratheodory_zero_right (t₀ : ℝ) (μ : Measure Circle) (z : ℂ) :
    weightedHalfCaratheodory t₀ μ 0 z = 0 := by simp [weightedHalfCaratheodory]
@[simp, grind =] theorem weightedHalfCaratheodory_one (t₀ : ℝ) (μ : Measure Circle) (z : ℂ) :
    weightedHalfCaratheodory t₀ μ (fun _ ↦ 1) z = halfCaratheodoryFun t₀ μ z := by
  simp [weightedHalfCaratheodory, halfCaratheodoryFun_def]
@[simp, grind =] theorem weightedHalfCaratheodory_zero (t₀ : ℝ) (μ : Measure Circle)
    (g : Circle → ℂ) : weightedHalfCaratheodory t₀ μ g 0 = 0 := by simp [weightedHalfCaratheodory]

private lemma halfPow_odd_pos_eq (t₀ : ℝ) (z : ℂ) (k : ℕ) :
    halfPow t₀ z (2 * (k : ℤ) + 1) = branchSqrt t₀ z * z ^ k := by
  have hexp : (2 * (k : ℤ) + 1 : ℤ) = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [halfPow_def, hexp, zpow_natCast, pow_succ, pow_mul, branchSqrt_sq, mul_comm]

/-- Interior series expansion of `weightedHalfCaratheodory t₀ μ g z` on `‖z‖ < 1`. -/
theorem weightedHalfCaratheodory_eq_tsum_of_norm_lt_one (t₀ : ℝ) {μ : Measure Circle}
    {g : Circle → ℂ} (hg : Integrable g μ) {z : ℂ} (hz : ‖z‖ < 1) :
    weightedHalfCaratheodory t₀ μ g z = ∑' k : ℕ,
      (∫ w, g w * halfPow t₀ (w : ℂ) (-(2 * (k : ℤ) + 1)) ∂μ) * halfPow t₀ z (2 * (k : ℤ) + 1) := by
  rw [weightedHalfCaratheodory_def]
  have hc : (fun w : Circle ↦ branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z) * g w) =
      fun w : Circle ↦ ∑' k : ℕ,
        g w * halfPow t₀ (w : ℂ) (-(2 * (k : ℤ) + 1)) * halfPow t₀ z (2 * (k : ℤ) + 1) := by
    funext w; rw [halfCaratheodoryKernel_eq_tsum_of_norm_lt_one t₀ w hz, ← tsum_mul_right]
    exact tsum_congr fun _ ↦ by ring
  obtain ⟨_, heq⟩ := integral_tsum_unit hg (fun _ ↦ integrable_mul_halfPow_circle hg _)
    (fun _ _ ↦ norm_halfPow_circle _ _ _) (c := fun k ↦ halfPow t₀ z (2 * (k : ℤ) + 1))
    (by simpa only [halfPow_odd_pos_eq, norm_mul, norm_branchSqrt, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left _)
  rw [hc, heq]

/-- Exterior series expansion of `weightedHalfCaratheodory t₀ μ g z` on `1 < ‖z‖`. -/
theorem weightedHalfCaratheodory_eq_tsum_of_one_lt_norm (t₀ : ℝ) {μ : Measure Circle}
    {g : Circle → ℂ} (hg : Integrable g μ) {z : ℂ} (hz : 1 < ‖z‖) :
    weightedHalfCaratheodory t₀ μ g z = -∑' k : ℕ,
      (∫ w, g w * halfPow t₀ (w : ℂ) (2 * (k : ℤ) + 1) ∂μ) * halfPow t₀ z (-(2 * (k : ℤ) + 1)) := by
  have hnorm : ∀ k : ℕ, ‖halfPow t₀ z (-(2 * (k : ℤ) + 1))‖ = (Real.sqrt ‖z‖)⁻¹ * ‖z⁻¹‖ ^ k :=
    fun k ↦ by rw [halfPow_neg, norm_inv, halfPow_odd_pos_eq, norm_mul, norm_branchSqrt, norm_pow,
      mul_inv, ← inv_pow, norm_inv]
  rw [weightedHalfCaratheodory_def]
  have hc : (fun w : Circle ↦ branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z) * g w) =
      fun w : Circle ↦ -∑' k : ℕ,
        g w * halfPow t₀ (w : ℂ) (2 * (k : ℤ) + 1) * halfPow t₀ z (-(2 * (k : ℤ) + 1)) := by
    funext w; rw [halfCaratheodoryKernel_eq_tsum_of_one_lt_norm t₀ w hz, neg_mul, ← tsum_mul_right]
    congr 1; exact tsum_congr fun _ ↦ by ring
  obtain ⟨_, heq⟩ := integral_tsum_unit hg (fun _ ↦ integrable_mul_halfPow_circle hg _)
    (fun _ _ ↦ norm_halfPow_circle _ _ _) (c := fun k ↦ halfPow t₀ z (-(2 * (k : ℤ) + 1)))
    (by simp_rw [hnorm]; exact (summable_geometric_of_lt_one (norm_nonneg _)
      (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz)).mul_left _)
  rw [hc, integral_neg, heq]

/-- Truncated partial-sum asymptotic at `0` for `weightedHalfCaratheodory`. -/
theorem weightedHalfCaratheodory_sub_sum_isBigO_nhdsNE_zero (t₀ : ℝ) {μ : Measure Circle}
    {g : Circle → ℂ} (hg : Integrable g μ) (N : ℕ) :
    (fun z ↦ weightedHalfCaratheodory t₀ μ g z - ∑ k ∈ range N,
      (∫ w, g w * halfPow t₀ (w : ℂ) (-(2 * (k : ℤ) + 1)) ∂μ) * halfPow t₀ z (2 * (k : ℤ) + 1))
      =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z (2 * (N : ℤ) + 1)) := by
  simpa only [← halfPow_odd_pos_eq] using isBigO_tsum_sub_range (l := 𝓝[≠] (0 : ℂ))
    (pre := branchSqrt t₀) (ψ := fun z ↦ z) (c := 0) (d := 1)
    (integral_nonneg fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_integral_mul_halfPow_le g (-(2 * (k : ℤ) + 1))) N <| by
      filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds (0 : ℂ)
        (by norm_num : (0 : ℝ) < 1 / 2))] with z hzball
      have hzle : ‖z‖ ≤ 1 / 2 := by simpa using hzball
      refine ⟨hzle, ?_⟩
      rw [weightedHalfCaratheodory_eq_tsum_of_norm_lt_one t₀ hg (hzle.trans_lt (by norm_num))]
      simp_rw [halfPow_odd_pos_eq]; ring

/-- Truncated partial-sum asymptotic at `∞` for `weightedHalfCaratheodory`. -/
theorem weightedHalfCaratheodory_sub_sum_isBigO_cobounded (t₀ : ℝ) {μ : Measure Circle}
    {g : Circle → ℂ} (hg : Integrable g μ) (N : ℕ) :
    (fun z ↦ weightedHalfCaratheodory t₀ μ g z - (-∑ k ∈ range N,
      (∫ w, g w * halfPow t₀ (w : ℂ) (2 * (k : ℤ) + 1) ∂μ) * halfPow t₀ z (-(2 * (k : ℤ) + 1))))
      =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-(2 * (N : ℤ) + 1))) := by
  have hpow : ∀ (z : ℂ) (k : ℕ), halfPow t₀ z (-(2 * (k : ℤ) + 1)) =
      halfPow t₀ z (-1) * (z⁻¹) ^ k := fun z k ↦ by
    rw [halfPow_neg, halfPow_odd_pos_eq, mul_inv, halfPow_neg, halfPow_one, inv_pow]
  simpa only [← hpow] using isBigO_tsum_sub_range (l := Bornology.cobounded ℂ)
    (pre := fun z ↦ halfPow t₀ z (-1)) (ψ := fun z ↦ z⁻¹) (c := 0) (d := -1)
    (integral_nonneg fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_integral_mul_halfPow_le g (2 * (k : ℤ) + 1)) N <| by
      filter_upwards [eventually_cobounded_le_norm (E := ℂ) 2] with z hz2
      refine ⟨by rw [norm_inv, one_div]; exact inv_anti₀ zero_lt_two hz2, ?_⟩
      rw [weightedHalfCaratheodory_eq_tsum_of_one_lt_norm t₀ hg (by linarith)]; simp_rw [hpow]; ring

/-! ### Section 4: Algebraic Cauchy and Carathéodory Divided Differences -/

/-- Exact algebraic quotient of `(w ^ k - z ^ k) / (w - z)` for integer exponents `k : ℤ`. -/
private def monomialCauchyQuot (k : ℤ) (w z : ℂ) : ℂ :=
  match k with
  | Int.ofNat m => ∑ s ∈ range m, w ^ (m - 1 - s) * z ^ s
  | Int.negSucc n =>
    -∑ s ∈ range (n + 1), w ^ (-((s : ℤ) + 1)) * z ^ (-(((n + 1 : ℕ) : ℤ) - (s : ℤ)))

private lemma monomialCauchyQuot_mul_sub {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0) (k : ℤ) :
    monomialCauchyQuot k w z * (w - z) = w ^ k - z ^ k := by
  cases k with
  | ofNat m =>
    simp only [monomialCauchyQuot, Int.ofNat_eq_natCast, zpow_natCast]
    have hcomm : (∑ s ∈ range m, w ^ (m - 1 - s) * z ^ s) =
        ∑ s ∈ range m, w ^ s * z ^ (m - 1 - s) := by
      rw [geom_sum₂_comm]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm, geom_sum₂_mul]
  | negSucc n =>
    simp only [monomialCauchyQuot, Int.negSucc_eq]; set m : ℕ := n + 1
    have hsum : (∑ s ∈ range m, w ^ (-((s : ℤ) + 1)) * z ^ (-((m : ℤ) - (s : ℤ)))) =
        (w⁻¹ * z⁻¹) * ∑ s ∈ range m, (w⁻¹) ^ s * (z⁻¹) ^ (m - 1 - s) := by
      rw [mul_sum]; refine sum_congr rfl fun s hs ↦ ?_
      have hslt : s < m := mem_range.1 hs
      have hexp1 : -((s : ℤ) + 1) = -(((s + 1 : ℕ) : ℤ)) := by omega
      have hexp2 : -((m : ℤ) - (s : ℤ)) = -(((m - 1 - s + 1 : ℕ) : ℤ)) := by omega
      rw [hexp1, hexp2, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow,
        pow_succ', pow_succ']; ring
    have hsub : -(w⁻¹ * z⁻¹ * (w - z)) = w⁻¹ - z⁻¹ := by field_simp [hw, hz]; ring
    calc -(∑ s ∈ range m, w ^ (-((s : ℤ) + 1)) * z ^ (-((m : ℤ) - (s : ℤ)))) * (w - z)
        = (∑ s ∈ range m, (w⁻¹) ^ s * (z⁻¹) ^ (m - 1 - s)) * (-(w⁻¹ * z⁻¹ * (w - z))) := by
            rw [hsum]; ring
      _ = (w⁻¹) ^ m - (z⁻¹) ^ m := by rw [hsub, geom_sum₂_mul]
      _ = w ^ (-(m : ℤ)) - z ^ (-(m : ℤ)) := by simp [zpow_neg, zpow_natCast, inv_pow]

/-- Integrated Cauchy divided-difference polynomial associated with a single monomial `a * T^k`. -/
def monomialCauchyDivDiffPoly (μ : Measure Circle) (g : Circle → ℂ) (k : ℤ) (a : ℂ) :
    LaurentPolynomial ℂ :=
  match k with
  | Int.ofNat m =>
    ∑ s ∈ range m, C (a * ∫ w : Circle, g w * (w : ℂ) ^ (m - 1 - s) ∂μ) * T (s : ℤ)
  | Int.negSucc n => -∑ s ∈ range (n + 1),
      C (a * ∫ w : Circle, g w * (w : ℂ) ^ (-((s : ℤ) + 1)) ∂μ) * T (-(((n + 1 : ℕ) : ℤ) - (s : ℤ)))

theorem monomialCauchyDivDiffPoly_def (μ : Measure Circle) (g : Circle → ℂ) (k : ℤ) (a : ℂ) :
    monomialCauchyDivDiffPoly μ g k a =
      match k with
      | Int.ofNat m =>
        ∑ s ∈ range m, C (a * ∫ w : Circle, g w * (w : ℂ) ^ (m - 1 - s) ∂μ) * T (s : ℤ)
      | Int.negSucc n => -∑ s ∈ range (n + 1),
        C (a * ∫ w : Circle, g w * (w : ℂ) ^ (-((s : ℤ) + 1)) ∂μ) *
          T (-(((n + 1 : ℕ) : ℤ) - (s : ℤ))) := rfl

/-- Integrated Cauchy divided difference `∫ g(w) * (p(w) - p(z)) / (w - z) dμ(w)` in
`LaurentPolynomial ℂ`. -/
def cauchyDivDiffPoly (μ : Measure Circle) (g : Circle → ℂ) (p : LaurentPolynomial ℂ) :
    LaurentPolynomial ℂ := p.coeff.sum (monomialCauchyDivDiffPoly μ g)

theorem cauchyDivDiffPoly_def (μ : Measure Circle) (g : Circle → ℂ) (p : LaurentPolynomial ℂ) :
    cauchyDivDiffPoly μ g p = p.coeff.sum (monomialCauchyDivDiffPoly μ g) := rfl

@[simp, grind =] theorem cauchyDivDiffPoly_zero (μ : Measure Circle) (g : Circle → ℂ) :
    cauchyDivDiffPoly μ g 0 = 0 := by simp [cauchyDivDiffPoly]

private lemma monomialCauchyDivDiffPoly_zero (μ : Measure Circle) (g : Circle → ℂ) (k : ℤ) :
    monomialCauchyDivDiffPoly μ g k 0 = 0 := by cases k <;> simp [monomialCauchyDivDiffPoly]

private lemma monomialCauchyDivDiffPoly_add (μ : Measure Circle) (g : Circle → ℂ) (k : ℤ)
    (a b : ℂ) : monomialCauchyDivDiffPoly μ g k (a + b) =
      monomialCauchyDivDiffPoly μ g k a + monomialCauchyDivDiffPoly μ g k b := by
  cases k <;> simp [monomialCauchyDivDiffPoly, add_mul, sum_add_distrib, neg_add_rev, add_comm]

theorem cauchyDivDiffPoly_add (μ : Measure Circle) (g : Circle → ℂ) (p q : LaurentPolynomial ℂ) :
    cauchyDivDiffPoly μ g (p + q) = cauchyDivDiffPoly μ g p + cauchyDivDiffPoly μ g q :=
  Finsupp.sum_add_index' (monomialCauchyDivDiffPoly_zero μ g) (monomialCauchyDivDiffPoly_add μ g)

theorem memLaurentSpan_cauchyDivDiffPoly (μ : Measure Circle) (g : Circle → ℂ)
    {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) {p : LaurentPolynomial ℂ} (hp : MemLaurentSpan a b p) :
    MemLaurentSpan a (b - 1) (cauchyDivDiffPoly μ g p) := by
  rw [cauchyDivDiffPoly, Finsupp.sum]; refine memLaurentSpan_finsetSum p.coeff.support fun k hk ↦ ?_
  obtain ⟨hak, hkb⟩ := hp k hk
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast] at hkb; refine memLaurentSpan_finsetSum (range m) fun s hs ↦ ?_
    have := mem_range.1 hs; exact memLaurentSpan_C_mul_T (by omega) (by omega) _
  | negSucc n =>
    rw [Int.negSucc_eq] at hak
    refine memLaurentSpan_neg (memLaurentSpan_finsetSum (range (n + 1)) fun s hs ↦ ?_)
    have := mem_range.1 hs; exact memLaurentSpan_C_mul_T (by omega) (by omega) _

private lemma integrable_mul_evalLaurent {μ : Measure Circle} {g : Circle → ℂ}
    (hg : Integrable g μ) (p : LaurentPolynomial ℂ) :
    Integrable (fun w : Circle ↦ g w * evalLaurent p (w : ℂ)) μ := by
  induction p using LaurentPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    have hf : (fun w : Circle ↦ g w * evalLaurent (p₁ + p₂) (w : ℂ)) =
        (fun w : Circle ↦ g w * evalLaurent p₁ (w : ℂ)) +
          fun w : Circle ↦ g w * evalLaurent p₂ (w : ℂ) :=
      funext fun _ ↦ by rw [evalLaurent_add, mul_add]; rfl
    rw [hf]; exact hp₁.add hp₂
  | C_mul_T k a =>
    have hf : (fun w : Circle ↦ g w * evalLaurent (C a * T k) (w : ℂ)) =
        fun w : Circle ↦ a * (g w * (w : ℂ) ^ k) := funext fun _ ↦ by rw [evalLaurent_C_mul_T]; ring
    rw [hf]; exact (integrable_mul_zpow_circle hg k).const_mul a

private lemma integrable_caratheodory_mul {μ : Measure Circle} {h : Circle → ℂ}
    (hh : Integrable h μ) {z : ℂ} (hzw : ‖z‖ ≠ 1) :
    Integrable (fun w : Circle ↦ ((w : ℂ) + z) / ((w : ℂ) - z) * h w) μ := by
  have hf : (fun w : Circle ↦ ((w : ℂ) + z) / ((w : ℂ) - z) * h w) =
      (fun w : Circle ↦ (h w * (w : ℂ) ^ (1 : ℤ)) / ((w : ℂ) - z)) +
        fun w : Circle ↦ (h w * z) / ((w : ℂ) - z) :=
    funext fun w ↦ by rw [Pi.add_apply, zpow_one]; ring
  rw [hf]; exact (integrable_div_circle_sub (integrable_mul_zpow_circle hh 1) hzw).add
    (integrable_div_circle_sub (hh.mul_const z) hzw)

private lemma integrable_cauchy_evalLaurent {μ : Measure Circle} {g : Circle → ℂ}
    (hg : Integrable g μ) (p : LaurentPolynomial ℂ) {z : ℂ} (hzw : ‖z‖ ≠ 1) :
    Integrable
      (fun w : Circle ↦ g w * ((evalLaurent p (w : ℂ) - evalLaurent p z) / ((w : ℂ) - z))) μ := by
  have hf : (fun w : Circle ↦ g w * ((evalLaurent p (w : ℂ) - evalLaurent p z) / ((w : ℂ) - z))) =
      (fun w : Circle ↦ (g w * evalLaurent p (w : ℂ)) / ((w : ℂ) - z)) -
        fun w : Circle ↦ (g w * evalLaurent p z) / ((w : ℂ) - z) :=
    funext fun w ↦ by rw [Pi.sub_apply]; ring
  rw [hf]; exact (integrable_div_circle_sub (integrable_mul_evalLaurent hg p) hzw).sub
    (integrable_div_circle_sub (hg.mul_const (evalLaurent p z)) hzw)

private lemma integral_add_fun {μ : Measure Circle} {f₁ f₂ : Circle → ℂ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) :
    (∫ w : Circle, f₁ w ∂μ) + (∫ w : Circle, f₂ w ∂μ) = ∫ w : Circle, (f₁ w + f₂ w) ∂μ :=
  (integral_add h₁ h₂).symm

private lemma integral_sub_fun {μ : Measure Circle} {f₁ f₂ : Circle → ℂ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) :
    (∫ w : Circle, f₁ w ∂μ) - (∫ w : Circle, f₂ w ∂μ) = ∫ w : Circle, (f₁ w - f₂ w) ∂μ :=
  (integral_sub h₁ h₂).symm

private lemma evalLaurent_sum_integral {μ : Measure Circle} {g : Circle → ℂ} (hg : Integrable g μ)
    (m : ℕ) (ew ez : ℕ → ℤ) (a z : ℂ) :
    evalLaurent (∑ s ∈ range m, C (a * ∫ w : Circle, g w * (w : ℂ) ^ ew s ∂μ) * T (ez s)) z =
      ∫ w : Circle, g w * (a * ∑ s ∈ range m, (w : ℂ) ^ ew s * z ^ ez s) ∂μ := by
  rw [evalLaurent_finsetSum]
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : Integrable
        (fun w : Circle ↦ g w * (a * ∑ s ∈ range m, (w : ℂ) ^ ew s * z ^ ez s)) μ := by
      have hf : (fun w : Circle ↦ g w * (a * ∑ s ∈ range m, (w : ℂ) ^ ew s * z ^ ez s)) =
          fun w : Circle ↦ ∑ s ∈ range m, (a * z ^ ez s) * (g w * (w : ℂ) ^ ew s) :=
        funext fun w ↦ by rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      rw [hf]; exact integrable_finsetSum _ fun _ _ ↦ (integrable_mul_zpow_circle hg _).const_mul _
    have hlast : Integrable (fun w : Circle ↦ g w * (a * ((w : ℂ) ^ ew m * z ^ ez m))) μ := by
      have hf : (fun w : Circle ↦ g w * (a * ((w : ℂ) ^ ew m * z ^ ez m))) =
          fun w : Circle ↦ (a * z ^ ez m) * (g w * (w : ℂ) ^ ew m) := funext fun _ ↦ by ring
      rw [hf]; exact (integrable_mul_zpow_circle hg _).const_mul _
    rw [sum_range_succ, ih, evalLaurent_C_mul_T, ← integral_const_mul, ← integral_mul_const]
    have hlast_eq : (∫ w : Circle, a * (g w * (w : ℂ) ^ ew m) * z ^ ez m ∂μ) =
        ∫ w : Circle, g w * (a * ((w : ℂ) ^ ew m * z ^ ez m)) ∂μ := by congr 1; funext _; ring
    rw [hlast_eq, integral_add_fun hm hlast]; congr 1; funext _; rw [sum_range_succ]; ring

/-- Off-circle integral formula for `evalLaurent (cauchyDivDiffPoly μ g p) z`. -/
theorem evalLaurent_cauchyDivDiffPoly {μ : Measure Circle} {g : Circle → ℂ} (hg : Integrable g μ)
    (p : LaurentPolynomial ℂ) {z : ℂ} (hz0 : z ≠ 0) (hzw : ‖z‖ ≠ 1) :
    evalLaurent (cauchyDivDiffPoly μ g p) z =
      ∫ w : Circle, g w * ((evalLaurent p (w : ℂ) - evalLaurent p z) / ((w : ℂ) - z)) ∂μ := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [cauchyDivDiffPoly_add, evalLaurent_add, hp, hq,
      integral_add_fun (integrable_cauchy_evalLaurent hg p hzw)
        (integrable_cauchy_evalLaurent hg q hzw)]
    congr 1; funext w; rw [evalLaurent_add, evalLaurent_add]; ring
  | C_mul_T k a =>
    rw [← single_eq_C_mul_T, cauchyDivDiffPoly, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (monomialCauchyDivDiffPoly_zero μ g k), single_eq_C_mul_T]
    have hquot : ∀ w : Circle, a * monomialCauchyQuot k (w : ℂ) z =
        (evalLaurent (C a * T k) (w : ℂ) - evalLaurent (C a * T k) z) / ((w : ℂ) - z) := fun w ↦ by
      have hwz : (w : ℂ) - z ≠ 0 := fun h ↦ hzw (by rw [← sub_eq_zero.1 h, Circle.norm_coe])
      rw [← mul_div_cancel_right₀ (a * monomialCauchyQuot k (w : ℂ) z) hwz, mul_assoc,
        monomialCauchyQuot_mul_sub (Circle.coe_ne_zero w) hz0 k, mul_sub, ← evalLaurent_C_mul_T,
        ← evalLaurent_C_mul_T]
    cases k with
    | ofNat m =>
      simp only [monomialCauchyDivDiffPoly]; simp_rw [← zpow_natCast (G := ℂ)]
      rw [evalLaurent_sum_integral hg m (fun s ↦ ((m - 1 - s : ℕ) : ℤ)) (fun s ↦ (s : ℤ)) a z]
      congr 1; funext w; simp_rw [zpow_natCast]; exact congrArg (g w * ·) (hquot w)
    | negSucc n =>
      rw [monomialCauchyDivDiffPoly, evalLaurent_neg,
        evalLaurent_sum_integral hg (n + 1) (fun s ↦ -((s : ℤ) + 1))
          (fun s ↦ -(((n + 1 : ℕ) : ℤ) - (s : ℤ))) a z, ← integral_neg]
      congr 1; funext w
      have hneg_eq : -(g w * (a * ∑ s ∈ range (n + 1),
          (w : ℂ) ^ (-((s : ℤ) + 1)) * z ^ (-(((n + 1 : ℕ) : ℤ) - (s : ℤ))))) =
          g w * (a * monomialCauchyQuot (Int.negSucc n) (w : ℂ) z) := by
        simp only [monomialCauchyQuot]; ring
      rw [hneg_eq, hquot w]

/-- Integrated Carathéodory divided difference
`∫ ((w + z) / (w - z)) * (p(w) - p(z)) * g(w) dμ(w)` in `LaurentPolynomial ℂ`. -/
def caratheodoryDivDiffPoly (μ : Measure Circle) (g : Circle → ℂ)
    (p : LaurentPolynomial ℂ) : LaurentPolynomial ℂ :=
  C (∫ w : Circle, g w * evalLaurent p (w : ℂ) ∂μ) - C (∫ w : Circle, g w ∂μ) * p +
    C 2 * (T 1 * cauchyDivDiffPoly μ g p)

theorem caratheodoryDivDiffPoly_def (μ : Measure Circle) (g : Circle → ℂ)
    (p : LaurentPolynomial ℂ) :
    caratheodoryDivDiffPoly μ g p =
      C (∫ w : Circle, g w * evalLaurent p (w : ℂ) ∂μ) - C (∫ w : Circle, g w ∂μ) * p +
        C 2 * (T 1 * cauchyDivDiffPoly μ g p) := rfl

@[simp, grind =] theorem caratheodoryDivDiffPoly_zero (μ : Measure Circle) (g : Circle → ℂ) :
    caratheodoryDivDiffPoly μ g 0 = 0 := by simp [caratheodoryDivDiffPoly]

theorem memLaurentSpan_caratheodoryDivDiffPoly (μ : Measure Circle) (g : Circle → ℂ)
    {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) {p : LaurentPolynomial ℂ} (hp : MemLaurentSpan a b p) :
    MemLaurentSpan a b (caratheodoryDivDiffPoly μ g p) := by
  have hT := memLaurentSpan_T_mul 1 (memLaurentSpan_cauchyDivDiffPoly μ g ha hb hp)
  refine memLaurentSpan_add (memLaurentSpan_sub (memLaurentSpan_C ha hb _) ?_) ?_
  · rw [← smul_eq_C_mul]; exact memLaurentSpan_smul _ hp
  · rw [← smul_eq_C_mul]; exact memLaurentSpan_smul 2 (memLaurentSpan_mono (by omega) (by omega) hT)

theorem memLaurentSpan_caratheodoryDivDiffPoly_typeI (μ : Measure Circle) (g : Circle → ℂ)
    {ℓ L : ℕ} (hℓL : ℓ ≤ L) {p : LaurentPolynomial ℂ}
    (hp : MemLaurentSpan (-(ℓ : ℤ)) ((ℓ : ℤ) - 1) p) :
    MemLaurentSpan (-(L : ℤ)) ((L : ℤ) - 1) (caratheodoryDivDiffPoly μ g p) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | _
  · rw [eq_zero_of_memLaurentSpan_of_lt (by omega) hp, caratheodoryDivDiffPoly_zero]
    exact memLaurentSpan_zero _ _
  · exact memLaurentSpan_mono (by omega) (by omega)
      (memLaurentSpan_caratheodoryDivDiffPoly μ g (by omega) (by omega) hp)

/-- Off-circle integral formula for `evalLaurent (caratheodoryDivDiffPoly μ g p) z`. -/
theorem evalLaurent_caratheodoryDivDiffPoly {μ : Measure Circle} {g : Circle → ℂ}
    (hg : Integrable g μ) (p : LaurentPolynomial ℂ) {z : ℂ} (hz0 : z ≠ 0) (hzw : ‖z‖ ≠ 1) :
    evalLaurent (caratheodoryDivDiffPoly μ g p) z = ∫ w : Circle,
      ((w : ℂ) + z) / ((w : ℂ) - z) * (evalLaurent p (w : ℂ) - evalLaurent p z) * g w ∂μ := by
  have hgp := integrable_mul_evalLaurent hg p
  have hq := integrable_cauchy_evalLaurent hg p hzw
  have hdiff : Integrable
      (fun w : Circle ↦ g w * evalLaurent p (w : ℂ) - g w * evalLaurent p z) μ :=
    hgp.sub (hg.mul_const _)
  rw [caratheodoryDivDiffPoly, evalLaurent_add, evalLaurent_sub, evalLaurent_C, ← smul_eq_C_mul,
    evalLaurent_smul, ← smul_eq_C_mul, evalLaurent_smul, evalLaurent_mul _ _ hz0, evalLaurent_T,
    zpow_one, evalLaurent_cauchyDivDiffPoly hg p hz0 hzw, ← integral_mul_const,
    ← integral_const_mul z, ← integral_const_mul 2, integral_sub_fun hgp (hg.mul_const _),
    integral_add_fun hdiff ((hq.const_mul z).const_mul 2)]
  congr 1; funext w
  have hwz : (w : ℂ) - z ≠ 0 := fun h ↦ hzw (by rw [← sub_eq_zero.1 h, Circle.norm_coe])
  field_simp [hwz]; ring

theorem evalLaurent_caratheodoryDivDiffPoly_eq_sub {μ : Measure Circle} {g : Circle → ℂ}
    (hg : Integrable g μ) (p : LaurentPolynomial ℂ) {z : ℂ} (hz0 : z ≠ 0) (hzw : ‖z‖ ≠ 1) :
    evalLaurent (caratheodoryDivDiffPoly μ g p) z =
      weightedHerglotz μ (fun w ↦ evalLaurent p (w : ℂ) * g w) z -
        evalLaurent p z * weightedHerglotz μ g z := by
  have hpg : Integrable (fun w : Circle ↦ evalLaurent p (w : ℂ) * g w) μ := by
    have hf : (fun w : Circle ↦ evalLaurent p (w : ℂ) * g w) =
        fun w : Circle ↦ g w * evalLaurent p (w : ℂ) := funext fun _ ↦ mul_comm _ _
    rw [hf]; exact integrable_mul_evalLaurent hg p
  rw [evalLaurent_caratheodoryDivDiffPoly hg p hz0 hzw, weightedHerglotz_def, weightedHerglotz_def,
    ← integral_const_mul, integral_sub_fun (integrable_caratheodory_mul hpg hzw)
      ((integrable_caratheodory_mul hg hzw).const_mul _)]
  congr 1; funext _; ring

private lemma exists_halfSpanEval_odd_halfPow_mul (t₀ : ℝ) {a s : ℤ} (hs : Odd s) {d : ℕ}
    {q : LaurentPolynomial ℂ} (hq : MemLaurentSpan a (a + (d : ℤ) - 1) q) :
    ∃ c : Fin d → ℂ,
      (fun z ↦ halfPow t₀ z s * evalLaurent q z) = halfSpanEval t₀ (2 * a + s) c := by
  obtain ⟨k, rfl⟩ := hs
  obtain ⟨c, hc⟩ := (exists_evalLaurent_memLaurentSpan_iff t₀ a d _).1 ⟨q, hq, rfl⟩
  refine ⟨c, funext fun z ↦ ?_⟩; rw [hc]
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [halfPow_zero_left t₀ (by omega), zero_mul, halfSpanEval_def]
    exact (sum_eq_zero fun _ _ ↦ by rw [halfPow_zero_left t₀ (by omega), mul_zero]).symm
  · rw [halfSpanEval_def, halfSpanEval_def, mul_sum]
    refine sum_congr rfl fun _ _ ↦ ?_; rw [mul_left_comm, ← halfPow_add hz0]; congr 2; ring

private lemma branchSqrt_mul_odd_halfSpanEval (t₀ : ℝ) {M : ℕ} (c : Fin (2 * M + 2) → ℂ)
    {z : ℂ} (hz0 : z ≠ 0) :
    branchSqrt t₀ z * halfSpanEval t₀ (-(2 * (M : ℤ) + 1)) c z =
      evalLaurent (ofHalfSpanCoeff (-(M : ℤ)) c) z := by
  rw [evalLaurent_ofHalfSpanCoeff t₀, halfSpanEval_def, halfSpanEval_def, mul_sum,
    ← halfPow_one t₀ z]
  refine sum_congr rfl fun _ _ ↦ ?_; rw [mul_left_comm, ← halfPow_add hz0]; congr 2; ring

private lemma integrable_halfKernel_mul (t₀ : ℝ) {μ : Measure Circle} {h : Circle → ℂ}
    (hh : Integrable h μ) {z : ℂ} (hzw : ‖z‖ ≠ 1) :
    Integrable
      (fun w : Circle ↦ branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z) * h w) μ := by
  have hf : (fun w : Circle ↦ branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z) * h w) =
      fun w : Circle ↦ branchSqrt t₀ z * ((h w * halfPow t₀ (w : ℂ) 1) / ((w : ℂ) - z)) :=
    funext fun _ ↦ by rw [halfPow_one]; ring
  rw [hf]
  exact (integrable_div_circle_sub (integrable_mul_halfPow_circle (t₀ := t₀) hh 1) hzw).const_mul _

/-- Second-kind half-integer polynomial for odd `|n| = 2 * M + 1` and odd `n_j`. -/
def secondKindOddOdd (t₀ : ℝ) (μ : Measure Circle) {M : ℕ}
    (c : Fin (2 * M + 2) → ℂ) (z : ℂ) : ℂ :=
  halfPow t₀ z (-1) *
    evalLaurent (caratheodoryDivDiffPoly μ (fun _ ↦ 1) (ofHalfSpanCoeff (-(M : ℤ)) c)) z

theorem secondKindOddOdd_def (t₀ : ℝ) (μ : Measure Circle) {M : ℕ}
    (c : Fin (2 * M + 2) → ℂ) (z : ℂ) :
    secondKindOddOdd t₀ μ c z =
      halfPow t₀ z (-1) *
        evalLaurent (caratheodoryDivDiffPoly μ (fun _ ↦ 1) (ofHalfSpanCoeff (-(M : ℤ)) c)) z := rfl

theorem exists_halfSpanEval_secondKindOddOdd (t₀ : ℝ) (μ : Measure Circle) {M : ℕ}
    (c : Fin (2 * M + 2) → ℂ) :
    ∃ d : Fin (2 * M + 2) → ℂ,
      secondKindOddOdd t₀ μ c = halfSpanEval t₀ (-(2 * (M : ℤ) + 1)) d := by
  have hP := memLaurentSpan_mono (le_refl _) (b₂ := (M : ℤ) + 1) (by omega)
    (memLaurentSpan_ofHalfSpanCoeff (-(M : ℤ)) c)
  have hQ := memLaurentSpan_mono (le_refl _) (b₂ := -(M : ℤ) + ((2 * M + 2 : ℕ) : ℤ) - 1) (by omega)
    (memLaurentSpan_caratheodoryDivDiffPoly μ (fun _ ↦ 1) (by omega) (by omega) hP)
  obtain ⟨d, hd⟩ := exists_halfSpanEval_odd_halfPow_mul t₀ (s := -1) ⟨-1, by ring⟩ hQ
  have hstart : 2 * -(M : ℤ) + -1 = -(2 * (M : ℤ) + 1) := by ring
  exact ⟨d, funext fun z ↦ by simpa only [secondKindOddOdd, hstart] using congrFun hd z⟩

theorem secondKindOddOdd_eq_sub (t₀ : ℝ) (μ : Measure Circle) [IsFiniteMeasure μ] {M : ℕ}
    (c : Fin (2 * M + 2) → ℂ) {z : ℂ} (hz0 : z ≠ 0) (hzw : ‖z‖ ≠ 1) :
    secondKindOddOdd t₀ μ c z =
      halfPow t₀ z (-1) * weightedHerglotz μ
        (fun w ↦ branchSqrt t₀ (w : ℂ) * halfSpanEval t₀ (-(2 * (M : ℤ) + 1)) c (w : ℂ)) z -
        halfSpanEval t₀ (-(2 * (M : ℤ) + 1)) c z * μ.herglotzTransform z := by
  rw [secondKindOddOdd, evalLaurent_caratheodoryDivDiffPoly_eq_sub (integrable_const 1) _ hz0 hzw,
    weightedHerglotz_one, mul_sub, ← branchSqrt_mul_odd_halfSpanEval t₀ c hz0]
  congr 1
  · congr 2; ext w; rw [mul_one, branchSqrt_mul_odd_halfSpanEval t₀ c (Circle.coe_ne_zero w)]
  · rw [← halfPow_one t₀ z, ← mul_assoc, ← mul_assoc, ← halfPow_add hz0]; norm_num

/-- Second-kind half-integer polynomial for even `|n| = 2 * M` and odd `n_j`. -/
def secondKindEvenOdd (t₀ : ℝ) (μ : Measure Circle) (p : LaurentPolynomial ℂ) (z : ℂ) : ℂ :=
  branchSqrt t₀ z * evalLaurent (cauchyDivDiffPoly μ (fun w ↦ branchSqrt t₀ (w : ℂ)) p) z

theorem secondKindEvenOdd_def (t₀ : ℝ) (μ : Measure Circle) (p : LaurentPolynomial ℂ) (z : ℂ) :
    secondKindEvenOdd t₀ μ p z =
      branchSqrt t₀ z * evalLaurent (cauchyDivDiffPoly μ (fun w ↦ branchSqrt t₀ (w : ℂ)) p) z :=
  rfl

theorem exists_halfSpanEval_secondKindEvenOdd (t₀ : ℝ) (μ : Measure Circle) {M : ℕ}
    {p : LaurentPolynomial ℂ} (hp : MemLaurentSpan (-(M : ℤ)) (M : ℤ) p) :
    ∃ d : Fin (2 * M) → ℂ, secondKindEvenOdd t₀ μ p = halfSpanEval t₀ (-2 * (M : ℤ) + 1) d := by
  have hQ := memLaurentSpan_mono (le_refl _) (b₂ := -(M : ℤ) + ((2 * M : ℕ) : ℤ) - 1) (by omega)
    (memLaurentSpan_cauchyDivDiffPoly μ (fun w ↦ branchSqrt t₀ (w : ℂ)) (by omega) (by omega) hp)
  obtain ⟨d, hd⟩ := exists_halfSpanEval_odd_halfPow_mul t₀ (s := 1) ⟨0, by ring⟩ hQ
  have hstart : 2 * -(M : ℤ) + 1 = -2 * (M : ℤ) + 1 := by ring
  exact ⟨d, funext fun z ↦ by
    rw [secondKindEvenOdd, ← halfPow_one t₀ z]
    simpa only [hstart] using congrFun hd z⟩

theorem secondKindEvenOdd_eq_sub (t₀ : ℝ) (μ : Measure Circle) [IsFiniteMeasure μ]
    (p : LaurentPolynomial ℂ) {z : ℂ} (hz0 : z ≠ 0) (hzw : ‖z‖ ≠ 1) :
    secondKindEvenOdd t₀ μ p z =
      weightedHalfCaratheodory t₀ μ (fun w ↦ evalLaurent p (w : ℂ)) z -
        evalLaurent p z * halfCaratheodoryFun t₀ μ z := by
  have hsqrt : Integrable (fun w : Circle ↦ branchSqrt t₀ (w : ℂ)) μ := by
    simpa only [halfPow_one] using integrable_halfPow_circle t₀ μ 1
  have hk1 : Integrable
      (fun w : Circle ↦ branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z)) μ := by
    simpa only [mul_one] using integrable_halfKernel_mul t₀ (integrable_const (1 : ℂ)) hzw
  rw [secondKindEvenOdd, evalLaurent_cauchyDivDiffPoly hsqrt p hz0 hzw, ← integral_const_mul,
    weightedHalfCaratheodory_def, halfCaratheodoryFun_def, ← integral_const_mul,
    integral_sub_fun (integrable_halfKernel_mul t₀ (integrable_evalLaurent_circle p μ) hzw)
      (hk1.const_mul _)]
  congr 1; funext _; ring

/-- Second-kind Laurent polynomial for odd `|n| = 2 * M + 1` and even `n_j`. -/
def secondKindOddEven (t₀ : ℝ) (μ : Measure Circle) {M : ℕ}
    (c : Fin (2 * M + 2) → ℂ) : LaurentPolynomial ℂ :=
  cauchyDivDiffPoly μ (fun w ↦ branchSqrt t₀ (w : ℂ)) (ofHalfSpanCoeff (-(M : ℤ)) c)

theorem secondKindOddEven_def (t₀ : ℝ) (μ : Measure Circle) {M : ℕ}
    (c : Fin (2 * M + 2) → ℂ) :
    secondKindOddEven t₀ μ c =
      cauchyDivDiffPoly μ (fun w ↦ branchSqrt t₀ (w : ℂ)) (ofHalfSpanCoeff (-(M : ℤ)) c) := rfl

theorem memLaurentSpan_secondKindOddEven (t₀ : ℝ) (μ : Measure Circle) {M : ℕ}
    (c : Fin (2 * M + 2) → ℂ) :
    MemLaurentSpan (-(M : ℤ)) (M : ℤ) (secondKindOddEven t₀ μ c) := by
  have hP := memLaurentSpan_mono (le_refl _) (b₂ := (M : ℤ) + 1) (by omega)
    (memLaurentSpan_ofHalfSpanCoeff (-(M : ℤ)) c)
  simpa [secondKindOddEven] using memLaurentSpan_cauchyDivDiffPoly μ
    (fun w ↦ branchSqrt t₀ (w : ℂ)) (by omega) (by omega) hP

/-- Off-circle identity expressing `φ(z) G(z) + secondKindOddEven(z)` via `weightedHerglotz`. -/
theorem evalLaurent_secondKindOddEven_add_mul_halfCaratheodoryFun (t₀ : ℝ) (μ : Measure Circle)
    [IsFiniteMeasure μ] {M : ℕ} (c : Fin (2 * M + 2) → ℂ) {z : ℂ} (hz0 : z ≠ 0) (hzw : ‖z‖ ≠ 1) :
    halfSpanEval t₀ (-(2 * (M : ℤ) + 1)) c z * halfCaratheodoryFun t₀ μ z +
        evalLaurent (secondKindOddEven t₀ μ c) z =
      (2 : ℂ)⁻¹ * (weightedHerglotz μ (fun w ↦ halfSpanEval t₀ (-(2 * (M : ℤ) + 1)) c (w : ℂ)) z +
        ∫ w : Circle, halfSpanEval t₀ (-(2 * (M : ℤ) + 1)) c (w : ℂ) ∂μ) := by
  set φ := halfSpanEval t₀ (-(2 * (M : ℤ) + 1)) c
  have hsqrt : Integrable (fun w : Circle ↦ branchSqrt t₀ (w : ℂ)) μ := by
    simpa only [halfPow_one] using integrable_halfPow_circle t₀ μ 1
  have hφ : Integrable (fun w : Circle ↦ φ (w : ℂ)) μ := integrable_halfSpanEval_circle t₀ _ c μ
  have hk1 : Integrable
      (fun w : Circle ↦ branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z)) μ := by
    simpa only [mul_one] using integrable_halfKernel_mul t₀ (integrable_const (1 : ℂ)) hzw
  rw [secondKindOddEven, evalLaurent_cauchyDivDiffPoly hsqrt _ hz0 hzw, halfCaratheodoryFun_def,
    ← integral_const_mul,
    integral_add_fun (hk1.const_mul (φ z)) (integrable_cauchy_evalLaurent hsqrt _ hzw),
    weightedHerglotz_def, integral_add_fun (integrable_caratheodory_mul hφ hzw) hφ,
    ← integral_const_mul]
  congr 1; funext w
  rw [← branchSqrt_mul_odd_halfSpanEval t₀ c (Circle.coe_ne_zero w),
    ← branchSqrt_mul_odd_halfSpanEval t₀ c hz0]
  have hwz : (w : ℂ) - z ≠ 0 := fun h ↦ hzw (by rw [← sub_eq_zero.1 h, Circle.norm_coe])
  have hsq := branchSqrt_sq t₀ (w : ℂ)
  field_simp [hwz]; linear_combination (2 * φ (w : ℂ)) * hsq

end Papers.arxiv_2410_12094
