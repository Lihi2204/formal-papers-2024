module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Arash Javan, Omid
   Hasanzadeh, Ahmad Moussavi, "Rings with $u-1$ Quasinilpotent for Each Unit $u$",
   arXiv:2402.15455v1, https://arxiv.org/abs/2402.15455, DOI:
   https://doi.org/10.1142/s0219498825502470. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import PaperLib.RingTheory.Morita.Context.Defs
public import PaperLib.RingTheory.Noetherian.FormalTriangular
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2402_15455.Defs
import PaperLib.RingTheory.Jacobson.Quotient
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.Idempotents.Corner.Jacobson
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Basic Constructions Preserving Quasinilpotents and UQ Rings

This module formalizes the algebraic constructions and preservation results of Section 2 and the
Jacobson-quotient preliminaries of Section 4 in `arXiv:2402.15455v1` (*Rings with $u - 1$
quasinilpotent for each unit $u$*, by Peter Danchev, Arash Javan, Omid Hasanzadeh, and Ahmad
Moussavi), proved under standard Lean axioms.

## Main declarations

- `isGoodSubring_polynomial_C_range`, `isGoodSubring_powerSeries_C_range`,
  `not_isGoodSubring_coeToPowerSeries_int`, `IsGoodSubring.isQuasinilpotent`,
  `IsGoodSubring.quasinilpotentSet_inter_subset`, `IsGoodSubring.isUQRing`: good subrings,
  constant-subring examples and counterexample, quasinilpotent restriction, and UQ inheritance.
- `isQuasinilpotent_pi_iff`, `quasinilpotentSet_pi`, `isUQRing_pi_iff`, `isUQRing_prod_iff`,
  `tailConstantSubring`, `isUQRing_tailConstantSubring_iff`: direct products and the tail-constant
  subring $\mathcal{R}[R, S]$.
- `isQuasinilpotent_corner_iff`, `IsIdempotentElem.isUQRing_corner`: quasinilpotent elements and
  UQ preservation for corner rings $e R e$.
- `trivSqZeroExtEquivConstDiagFormalTriangular`, `trivSqZeroExtSelfEquivQuotXSq`,
  `OffDiagBimodule`, `trivialMoritaMatrixRingEquiv`, `formalTriangularEquivTrivSqZeroExt`:
  ring isomorphisms for trivial extensions, $R[X] / \langle X^2 \rangle$, trivial Morita contexts,
  and formal triangular matrix rings.
- `isQuasinilpotent_trivSqZeroExt_of_fst`, `isQuasinilpotent_trivSqZeroExt_iff`,
  `isQuasinilpotent_formalTriangular_of_fst_of_snd`, `isQuasinilpotent_formalTriangular_iff`,
  `isQuasinilpotent_upperTriangularSubring_of_diag`, `isQuasinilpotent_upperTriangularSubring_iff`,
  `isQuasinilpotent_quotient_span_X_pow_of_constantCoeff`,
  `isQuasinilpotent_quotient_span_X_pow_iff`,
  `isQuasinilpotent_powerSeries_of_constantCoeff`, `isQuasinilpotent_powerSeries_iff`,
  `isUQRing_trivSqZeroExt_iff`, `isUQRing_formalTriangular_iff`,
  `isUQRing_upperTriangularSubring_iff`, `isUQRing_quotient_span_X_pow_iff`,
  `isUQRing_powerSeries_iff`: quasinilpotent sets and UQ characterizations.
- `isQuasinilpotent_of_quotient_mk`, `isQuasinilpotent_add_of_quotient_mk`,
  `isUQRing_of_quotient`, `isUJRing_iff_quotient`: quotients modulo two-sided ideals
  $I \subseteq J(R)$.

## Source correspondence

- `main.tex` Section 2, line 263: `isGoodSubring_polynomial_C_range`,
  `isGoodSubring_powerSeries_C_range`, `not_isGoodSubring_coeToPowerSeries_int`
  (`arXiv:2402.15455v1`).
- `main.tex` Lemmas 2.2–2.3 (`\label{good subring}`, lines 269–279):
  `IsGoodSubring.isQuasinilpotent`, `IsGoodSubring.quasinilpotentSet_inter_subset`,
  `IsGoodSubring.isUQRing` (`arXiv:2402.15455v1`).
- `main.tex` Lemmas 2.4–2.5 (`\label{prod}`, lines 281–297) and Corollary 2.6
  (lines 299–305): `isQuasinilpotent_pi_iff`, `quasinilpotentSet_pi`, `isUQRing_pi_iff`,
  `tailConstantSubring`, `mem_tailConstantSubring_iff_exists_one_le`,
  `isUQRing_tailConstantSubring_iff` (`arXiv:2402.15455v1`).
- `main.tex` Lemma 2.7 (`\label{corner}`, lines 307–313): `isQuasinilpotent_corner_iff`,
  `IsIdempotentElem.isUQRing_corner` (`arXiv:2402.15455v1`).
- `main.tex` Section 2 (lines 315–329), Lemma 2.8 (`\label{basic property}`, lines 333–371), and
  Corollary 2.9 (`\label{cor five}`, lines 375–391):
  `trivSqZeroExtEquivConstDiagFormalTriangular`, `trivSqZeroExtSelfEquivQuotXSq`,
  `OffDiagBimodule`, `trivialMoritaMatrixRingEquiv`, `isUQRing_trivSqZeroExt_iff`,
  `isUQRing_formalTriangular_iff`, `isUQRing_upperTriangularSubring_iff`,
  `isUQRing_quotient_span_X_pow_iff`, `isUQRing_powerSeries_iff` (`arXiv:2402.15455v1`).
- `main.tex` Lemma 4.1 (`\label{QNR}`, lines 781–793) and Corollary 4.2 (`\label{factor UQ}`,
  lines 795–801): `isQuasinilpotent_of_quotient_mk`, `isQuasinilpotent_add_of_quotient_mk`,
  `isUQRing_of_quotient`, `isUJRing_iff_quotient` (`arXiv:2402.15455v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_15455

open MulOpposite Polynomial

/-! ### Good subrings -/

section GoodSubrings

private theorem isGoodSubring_range_of_leftInverse {R T : Type*} [Ring R] [Ring T]
    (i : R →+* T) (p : T →+* R) (hpi : ∀ r : R, p (i r) = r) :
    IsGoodSubring i.range := by
  rw [isGoodSubring_iff]
  rintro ⟨_, r, rfl⟩ hs
  have hr : IsUnit r := by simpa [hpi r] using hs.map p
  exact hr.map i.rangeRestrict

private def ringEquivRangeOfLeftInverse {R T : Type*} [Ring R] [Ring T]
    (i : R →+* T) (p : T →+* R) (hpi : ∀ r : R, p (i r) = r) :
    R ≃+* i.range where
  toFun := i.rangeRestrict
  invFun s := p s.1
  left_inv := hpi
  right_inv s := by rcases s with ⟨_, r, rfl⟩; exact Subtype.ext (congr_arg i (hpi r))
  map_mul' := map_mul i.rangeRestrict
  map_add' := map_add i.rangeRestrict

/-- Constant polynomials form a good subring of $R[X]$. -/
theorem isGoodSubring_polynomial_C_range (R : Type*) [Ring R] :
    IsGoodSubring (Polynomial.C.range : Subring R[X]) :=
  isGoodSubring_range_of_leftInverse (Polynomial.C : R →+* R[X]) Polynomial.constantCoeff
    fun r ↦ by simp

/-- Constant formal power series form a good subring of $R\llbracket X \rrbracket$. -/
theorem isGoodSubring_powerSeries_C_range (R : Type*) [Ring R] :
    IsGoodSubring ((PowerSeries.C : R →+* PowerSeries R).range) :=
  isGoodSubring_range_of_leftInverse (PowerSeries.C : R →+* PowerSeries R)
    PowerSeries.constantCoeff PowerSeries.constantCoeff_C

/-- The image of $\mathbb{Z}[X]$ in $\mathbb{Z}\llbracket X \rrbracket$ is not a good subring,
because $1 + X$ is a unit in $\mathbb{Z}\llbracket X \rrbracket$ but not in $\mathbb{Z}[X]$. -/
theorem not_isGoodSubring_coeToPowerSeries_int :
    ¬ IsGoodSubring (Polynomial.coeToPowerSeries.ringHom.range : Subring (PowerSeries ℤ)) := by
  intro hgood
  let Rng : Subring (PowerSeries ℤ) := (Polynomial.coeToPowerSeries.ringHom (R := ℤ)).range
  let p : ℤ[X] := 1 + Polynomial.X
  let φ : PowerSeries ℤ := Polynomial.coeToPowerSeries.ringHom p
  have hunit : IsUnit φ := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hc : PowerSeries.constantCoeff φ = 1 := by simp [φ, p]
    exact hc ▸ isUnit_one
  rcases isGoodSubring_iff.mp hgood ⟨φ, p, rfl⟩ hunit with ⟨u, hu⟩
  rcases (↑u⁻¹ : Rng).2 with ⟨q, hq⟩
  have hmul : ((p * q : ℤ[X]) : PowerSeries ℤ) = 1 := by
    have hval : (u : Rng).1 * (↑u⁻¹ : Rng).1 = 1 := congr_arg Subtype.val u.mul_inv
    rw [hu, ← hq] at hval
    simpa [φ, Polynomial.coe_mul] using hval
  have hpq : p * q = 1 := by
    ext n
    have hn := congr_arg (PowerSeries.coeff n) hmul
    rwa [Polynomial.coeff_coe, PowerSeries.coeff_one, ← Polynomial.coeff_one] at hn
  have heval := congr_arg (Polynomial.eval (-1 : ℤ)) hpq
  simp [p] at heval

variable {R : Type*} [Ring R]

/-- If $S$ is a good subring of $R$, every element of $S$ that is quasinilpotent in $R$ is
quasinilpotent in $S$. -/
theorem IsGoodSubring.isQuasinilpotent {S : Subring R} (hS : IsGoodSubring S) {s : S}
    (hs : Ring.IsQuasinilpotent (s : R)) : Ring.IsQuasinilpotent s := by
  rw [Ring.isQuasinilpotent_iff_one_sub]
  intro x hx
  have hxR : (s : R) * (x : R) = (x : R) * (s : R) :=
    congr_arg Subtype.val (Ring.mem_commutant_iff.mp hx)
  have hu : IsUnit ((1 - s * x : S) : R) := by
    simpa using Ring.isQuasinilpotent_iff_one_sub.mp hs (x : R) (Ring.mem_commutant_iff.mpr hxR)
  exact isGoodSubring_iff.mp hS (1 - s * x) hu

/-- Set-inclusion form $QN(R) \cap S \subseteq QN(S)$ for a good subring $S \le R$. -/
theorem IsGoodSubring.quasinilpotentSet_inter_subset {S : Subring R} (hS : IsGoodSubring S) :
    Ring.quasinilpotentSet R ∩ (S : Set R) ⊆ Subtype.val '' Ring.quasinilpotentSet S := by
  rintro r ⟨hrQ, hrS⟩
  rw [Ring.mem_quasinilpotentSet_iff] at hrQ
  exact ⟨⟨r, hrS⟩, Ring.mem_quasinilpotentSet_iff.mpr (hS.isQuasinilpotent hrQ), rfl⟩

/-- Every good subring of a UQ ring is a UQ ring. -/
theorem IsGoodSubring.isUQRing {S : Subring R} (hS : IsGoodSubring S) [IsUQRing R] :
    IsUQRing S where
  isQuasinilpotent_sub_one u hu := by
    have huR : IsUnit (u : R) := hu.map S.subtype
    have hqR : Ring.IsQuasinilpotent ((u - 1 : S) : R) := by
      simpa using IsUQRing.isQuasinilpotent_sub_one (R := R) huR
    exact hS.isQuasinilpotent hqR

private theorem isUQRing_of_leftInverse {T : Type*} [Ring T]
    (i : R →+* T) (p : T →+* R) (hpi : ∀ r : R, p (i r) = r) [IsUQRing T] :
    IsUQRing R :=
  have hRange : IsUQRing i.range := (isGoodSubring_range_of_leftInverse i p hpi).isUQRing
  (isUQRing_ringEquiv_iff (ringEquivRangeOfLeftInverse i p hpi)).mpr hRange

end GoodSubrings

/-! ### Direct products and the tail-constant subring $\mathcal{R}[R, S]$ -/

section DirectProducts

/-- An element of an indexed direct product $\prod_{i \in I} R_i$ is quasinilpotent if and only if
each coordinate is quasinilpotent. -/
theorem isQuasinilpotent_pi_iff {I : Type*} {R : I → Type*} [∀ i, Ring (R i)]
    {f : ∀ i, R i} :
    Ring.IsQuasinilpotent f ↔ ∀ i, Ring.IsQuasinilpotent (f i) := by
  constructor
  · intro hf i
    rw [Ring.isQuasinilpotent_iff_one_sub]
    intro x hx
    classical
    let g : ∀ j, R j := fun j ↦ if h : j = i then h ▸ x else 0
    have hcomm : g ∈ Ring.commutant f := by
      rw [Ring.mem_commutant_iff]
      ext j
      by_cases hj : j = i
      · subst hj; simpa [g] using Ring.mem_commutant_iff.mp hx
      · simp [g, hj]
    have hu : IsUnit (1 - f * g) := Ring.isQuasinilpotent_iff_one_sub.mp hf g hcomm
    simpa [g] using (Pi.isUnit_iff.mp hu) i
  · intro hf
    rw [Ring.isQuasinilpotent_iff_one_sub]
    intro g hcomm
    rw [Pi.isUnit_iff]
    intro i
    have hcomm_i : g i ∈ Ring.commutant (f i) :=
      Ring.mem_commutant_iff.mpr (congr_fun (Ring.mem_commutant_iff.mp hcomm) i)
    exact Ring.isQuasinilpotent_iff_one_sub.mp (hf i) (g i) hcomm_i

/-- In an indexed direct product of rings, $QN(\prod_{i \in I} R_i) = \prod_{i \in I} QN(R_i)$. -/
theorem quasinilpotentSet_pi {I : Type*} (R : I → Type*) [∀ i, Ring (R i)] :
    Ring.quasinilpotentSet (∀ i, R i) =
      Set.pi Set.univ fun i ↦ Ring.quasinilpotentSet (R i) := by
  ext f
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Ring.mem_quasinilpotentSet_iff]
  exact isQuasinilpotent_pi_iff

/-- An element $(a, b) \in R \times S$ is quasinilpotent if and only if $a \in QN(R)$ and
$b \in QN(S)$. -/
theorem isQuasinilpotent_prod_iff {R S : Type*} [Ring R] [Ring S] {x : R × S} :
    Ring.IsQuasinilpotent x ↔ Ring.IsQuasinilpotent x.1 ∧ Ring.IsQuasinilpotent x.2 := by
  simp only [Ring.isQuasinilpotent_iff_one_sub, Ring.mem_commutant_iff]
  constructor
  · intro hx
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hc : x * (a, (0 : S)) = (a, (0 : S)) * x := Prod.ext ha (by simp)
      exact (Prod.isUnit_iff.mp (hx (a, 0) hc)).1
    · have hc : x * ((0 : R), b) = ((0 : R), b) * x := Prod.ext (by simp) hb
      exact (Prod.isUnit_iff.mp (hx (0, b) hc)).2
  · rintro ⟨hx1, hx2⟩ y hy
    exact Prod.isUnit_iff.mpr
      ⟨hx1 y.1 (congr_arg Prod.fst hy), hx2 y.2 (congr_arg Prod.snd hy)⟩

/-- For a binary product of rings, $QN(R \times S) = QN(R) \times QN(S)$. -/
theorem quasinilpotentSet_prod (R S : Type*) [Ring R] [Ring S] :
    Ring.quasinilpotentSet (R × S) = Ring.quasinilpotentSet R ×ˢ Ring.quasinilpotentSet S := by
  ext x
  simp only [Set.mem_prod, Ring.mem_quasinilpotentSet_iff]
  exact isQuasinilpotent_prod_iff

/-- A direct product $\prod_{i \in I} R_i$ of rings is UQ if and only if each factor $R_i$ is
UQ. -/
theorem isUQRing_pi_iff {I : Type*} {R : I → Type*} [∀ i, Ring (R i)] :
    IsUQRing (∀ i, R i) ↔ ∀ i, IsUQRing (R i) := by
  constructor
  · intro h i
    classical
    refine ⟨fun u hu ↦ ?_⟩
    let v : ∀ j, R j := fun j ↦ if hj : j = i then hj ▸ u else 1
    have hv : IsUnit v := Pi.isUnit_iff.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [v] using hu
      · simp [v, hj]
    have hqi := (isQuasinilpotent_pi_iff.mp (h.isQuasinilpotent_sub_one hv)) i
    simpa [v] using hqi
  · intro h
    exact ⟨fun u hu ↦ isQuasinilpotent_pi_iff.mpr fun i ↦
      (h i).isQuasinilpotent_sub_one ((Pi.isUnit_iff.mp hu) i)⟩

/-- Direct product of UQ rings is a UQ ring. -/
instance instIsUQRingPi {I : Type*} {R : I → Type*} [∀ i, Ring (R i)] [h : ∀ i, IsUQRing (R i)] :
    IsUQRing (∀ i, R i) :=
  isUQRing_pi_iff.mpr h

/-- A binary product $R \times S$ of rings is UQ if and only if $R$ and $S$ are UQ. -/
theorem isUQRing_prod_iff {R S : Type*} [Ring R] [Ring S] :
    IsUQRing (R × S) ↔ IsUQRing R ∧ IsUQRing S := by
  constructor
  · intro h
    refine ⟨⟨fun u hu ↦ ?_⟩, ⟨fun v hv ↦ ?_⟩⟩
    · have hu' : IsUnit (u, (1 : S)) := Prod.isUnit_iff.mpr ⟨hu, isUnit_one⟩
      exact (isQuasinilpotent_prod_iff.mp (h.isQuasinilpotent_sub_one hu')).1
    · have hv' : IsUnit ((1 : R), v) := Prod.isUnit_iff.mpr ⟨isUnit_one, hv⟩
      exact (isQuasinilpotent_prod_iff.mp (h.isQuasinilpotent_sub_one hv')).2
  · rintro ⟨hR, hS⟩
    refine ⟨fun u hu ↦ isQuasinilpotent_prod_iff.mpr ?_⟩
    rcases Prod.isUnit_iff.mp hu with ⟨hu1, hu2⟩
    exact ⟨hR.isQuasinilpotent_sub_one hu1, hS.isQuasinilpotent_sub_one hu2⟩

/-- Binary product of UQ rings is a UQ ring. -/
instance instIsUQRingProd {R S : Type*} [Ring R] [Ring S] [IsUQRing R] [IsUQRing S] :
    IsUQRing (R × S) :=
  isUQRing_prod_iff.mpr ⟨‹_›, ‹_›⟩

/-- A direct product $\prod_{i \in I} R_i$ of rings is UJ if and only if each factor $R_i$ is
UJ. -/
theorem isUJRing_pi_iff {I : Type*} {R : I → Type*} [∀ i, Ring (R i)] :
    IsUJRing (∀ i, R i) ↔ ∀ i, IsUJRing (R i) := by
  constructor
  · intro h i
    classical
    refine ⟨fun u hu ↦ ?_⟩
    let v : ∀ j, R j := fun j ↦ if hj : j = i then hj ▸ u else 1
    have hv : IsUnit v := Pi.isUnit_iff.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [v] using hu
      · simp [v, hj]
    have hj := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp
      (h.sub_one_mem_jacobson hv)
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
    intro y
    let w : ∀ j, R j := fun j ↦ if hk : j = i then hk ▸ y else 0
    simpa [v, w] using (Pi.isUnit_iff.mp (hj w)) i
  · intro h
    refine ⟨fun u hu ↦ ?_⟩
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
    intro y
    exact Pi.isUnit_iff.mpr fun i ↦
      (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp
        ((h i).sub_one_mem_jacobson ((Pi.isUnit_iff.mp hu) i))) (y i)

/-- Direct product of UJ rings is a UJ ring. -/
instance instIsUJRingPi {I : Type*} {R : I → Type*} [∀ i, Ring (R i)] [h : ∀ i, IsUJRing (R i)] :
    IsUJRing (∀ i, R i) :=
  isUJRing_pi_iff.mpr h

/-- The tail-constant subring $\mathcal{R}[R, S] \le \prod_{k \in \mathbb{N}} R$ consisting of
sequences in $R$ that are eventually constant with constant value in the subring $S \le R$. -/
def tailConstantSubring (R : Type*) [Ring R] (S : Subring R) : Subring (ℕ → R) where
  carrier := {f : ℕ → R | ∃ n : ℕ, ∃ s ∈ S, ∀ k ≥ n, f k = s}
  zero_mem' := ⟨0, 0, S.zero_mem, fun _ _ ↦ rfl⟩
  one_mem' := ⟨0, 1, S.one_mem, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨n₁, s₁, hs₁, hf⟩ ⟨n₂, s₂, hs₂, hg⟩
    refine ⟨max n₁ n₂, s₁ + s₂, S.add_mem hs₁ hs₂, fun k hk ↦ ?_⟩
    simp [hf k ((le_max_left n₁ n₂).trans hk), hg k ((le_max_right n₁ n₂).trans hk)]
  neg_mem' := by
    rintro f ⟨n, s, hs, hf⟩
    exact ⟨n, -s, S.neg_mem hs, fun k hk ↦ by simp [hf k hk]⟩
  mul_mem' := by
    rintro f g ⟨n₁, s₁, hs₁, hf⟩ ⟨n₂, s₂, hs₂, hg⟩
    refine ⟨max n₁ n₂, s₁ * s₂, S.mul_mem hs₁ hs₂, fun k hk ↦ ?_⟩
    simp [hf k ((le_max_left n₁ n₂).trans hk), hg k ((le_max_right n₁ n₂).trans hk)]

theorem tailConstantSubring_def (R : Type*) [Ring R] (S : Subring R) :
    (tailConstantSubring R S : Set (ℕ → R)) =
      {f : ℕ → R | ∃ n : ℕ, ∃ s ∈ S, ∀ k ≥ n, f k = s} := by rfl

@[simp]
theorem mem_tailConstantSubring_iff {R : Type*} [Ring R] {S : Subring R} {f : ℕ → R} :
    f ∈ tailConstantSubring R S ↔ ∃ n : ℕ, ∃ s ∈ S, ∀ k ≥ n, f k = s := by rfl

/-- Equivalence between the threshold $n \ge 0$ and the threshold $n \ge 1$ in the definition of
$\mathcal{R}[R, S] = \{(r_1, \dots, r_n, s, s, \dots) : r_i \in R, s \in S, n \ge 1\}$. -/
theorem mem_tailConstantSubring_iff_exists_one_le {R : Type*} [Ring R] {S : Subring R}
    {f : ℕ → R} :
    f ∈ tailConstantSubring R S ↔ ∃ n ≥ 1, ∃ s ∈ S, ∀ k ≥ n, f k = s := by
  rw [mem_tailConstantSubring_iff]
  exact ⟨fun ⟨n, s, hs, hf⟩ ↦
    ⟨max n 1, le_max_right n 1, s, hs, fun k hk ↦ hf k ((le_max_left n 1).trans hk)⟩,
    fun ⟨n, _, s, hs, hf⟩ ↦ ⟨n, s, hs, hf⟩⟩

/-- Peeling off the initial coordinate gives a ring equivalence
$\mathcal{R}[R, S] \simeq R \times \mathcal{R}[R, S]$. -/
def tailConstantSubringSplitEquiv (R : Type*) [Ring R] (S : Subring R) :
    tailConstantSubring R S ≃+* R × tailConstantSubring R S where
  toFun f := (f.1 0, ⟨fun k ↦ f.1 (k + 1), by
    rcases f.2 with ⟨n, s, hs, hf⟩
    exact ⟨n, s, hs, fun k hk ↦ hf (k + 1) (by omega)⟩⟩)
  invFun p := ⟨fun k ↦ match k with | 0 => p.1 | k + 1 => p.2.1 k, by
    rcases p.2.2 with ⟨n, s, hs, hg⟩
    refine ⟨n + 1, s, hs, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    exact hg m (by omega)⟩
  left_inv f := by ext k; cases k <;> rfl
  right_inv p := by rcases p with ⟨r, g⟩; ext <;> rfl
  map_mul' _ _ := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl

/-- Constant-sequence embedding $S \to \mathcal{R}[R, S]$. -/
def constTailRingHom (R : Type*) [Ring R] (S : Subring R) :
    S →+* tailConstantSubring R S where
  toFun s := ⟨fun _ ↦ (s : R), ⟨0, s, s.2, fun _ _ ↦ rfl⟩⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

@[simp]
theorem constTailRingHom_apply {R : Type*} [Ring R] {S : Subring R} (s : S) (k : ℕ) :
    (constTailRingHom R S s : ℕ → R) k = (s : R) := by rfl

private theorem isUnit_tailConstantSubring_iff_of_tail {R : Type*} [Ring R] {S : Subring R}
    {f : tailConstantSubring R S} {n : ℕ} {s : R} (hs : s ∈ S)
    (htail : ∀ k ≥ n, f.1 k = s) :
    IsUnit f ↔ (∀ k < n, IsUnit (f.1 k)) ∧ IsUnit (⟨s, hs⟩ : S) := by
  constructor
  · rintro ⟨u, rfl⟩
    let uinv : tailConstantSubring R S := ↑u⁻¹
    rcases uinv.2 with ⟨m, t, ht, hgtail⟩
    have hmul1 : ∀ k, u.1.1 k * uinv.1 k = 1 := fun k ↦
      congr_fun (congr_arg Subtype.val u.mul_inv) k
    have hmul2 : ∀ k, uinv.1 k * u.1.1 k = 1 := fun k ↦
      congr_fun (congr_arg Subtype.val u.inv_mul) k
    refine ⟨fun k _ ↦ ⟨⟨u.1.1 k, uinv.1 k, hmul1 k, hmul2 k⟩, rfl⟩, ?_⟩
    let K := max n m
    have hst : s * t = 1 := by
      simpa [htail K (le_max_left n m), hgtail K (le_max_right n m)] using hmul1 K
    have hts : t * s = 1 := by
      simpa [htail K (le_max_left n m), hgtail K (le_max_right n m)] using hmul2 K
    exact ⟨⟨⟨s, hs⟩, ⟨t, ht⟩, Subtype.ext hst, Subtype.ext hts⟩, rfl⟩
  · rintro ⟨hinit, hsU⟩
    let sinv : S := ↑hsU.unit⁻¹
    have hmul1 : s * sinv.1 = 1 := congr_arg Subtype.val hsU.mul_val_inv
    have hmul2 : sinv.1 * s = 1 := congr_arg Subtype.val hsU.val_inv_mul
    let g : ℕ → R := fun k ↦ if hk : k < n then ↑(hinit k hk).unit⁻¹ else sinv.1
    have hg : g ∈ tailConstantSubring R S :=
      ⟨n, sinv.1, sinv.2, fun k hk ↦ by simp [g, not_lt.mpr hk]⟩
    refine ⟨⟨f, ⟨g, hg⟩, ?_, ?_⟩, rfl⟩
    · ext k
      by_cases hk : k < n
      · simp [g, hk]
      · simp [g, hk, htail k (not_lt.mp hk), hmul1]
    · ext k
      by_cases hk : k < n
      · simp [g, hk]
      · simp [g, hk, htail k (not_lt.mp hk), hmul2]

/-- Constant sequences with values in $S$ form a good subring of $\mathcal{R}[R, S]$. -/
theorem isGoodSubring_constTailRingHom_range (R : Type*) [Ring R] (S : Subring R) :
    IsGoodSubring (constTailRingHom R S).range := by
  rw [isGoodSubring_iff]
  rintro ⟨_, s, rfl⟩ hf
  have hs : IsUnit s :=
    ((isUnit_tailConstantSubring_iff_of_tail s.2 (n := 0) fun _ _ ↦ rfl).mp hf).2
  exact hs.map (constTailRingHom R S).rangeRestrict

/-- The tail-constant subring $\mathcal{R}[R, S]$ is a UQ ring if and only if both $R$ and $S$
are UQ rings. -/
theorem isUQRing_tailConstantSubring_iff {R : Type*} [Ring R] (S : Subring R) :
    IsUQRing (tailConstantSubring R S) ↔ IsUQRing R ∧ IsUQRing S := by
  constructor
  · intro hUQ
    have hProd : IsUQRing (R × tailConstantSubring R S) :=
      (isUQRing_ringEquiv_iff (tailConstantSubringSplitEquiv R S)).mp hUQ
    have hRange : IsUQRing (constTailRingHom R S).range :=
      (isGoodSubring_constTailRingHom_range R S).isUQRing
    let equivS : S ≃+* (constTailRingHom R S).range :=
      { toFun := (constTailRingHom R S).rangeRestrict
        invFun := fun f ↦ ⟨f.1.1 0, by
          rcases f.2 with ⟨s, hs⟩
          have h0 : (s : R) = f.1.1 0 := congr_fun (congr_arg Subtype.val hs) 0
          exact h0 ▸ s.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun f ↦ by rcases f with ⟨_, s, rfl⟩; rfl
        map_mul' := fun x y ↦ map_mul (constTailRingHom R S).rangeRestrict x y
        map_add' := fun x y ↦ map_add (constTailRingHom R S).rangeRestrict x y }
    exact ⟨(isUQRing_prod_iff.mp hProd).1, (isUQRing_ringEquiv_iff equivS).mpr hRange⟩
  · rintro ⟨hR, hS⟩
    refine ⟨fun u hu ↦ ?_⟩
    rcases u.2 with ⟨n, s, hs, hutail⟩
    rcases (isUnit_tailConstantSubring_iff_of_tail hs hutail).mp hu with ⟨hu_init, hsU⟩
    rw [Ring.isQuasinilpotent_iff_one_sub]
    intro x hx
    rcases x.2 with ⟨m, y, hy, hxtail⟩
    let M := max n m
    have htail_val : (1 : R) - (s - 1) * y ∈ S :=
      S.sub_mem S.one_mem (S.mul_mem (S.sub_mem hs S.one_mem) hy)
    have htail_eq : ∀ k ≥ M, (1 - (u - 1) * x).1 k = 1 - (s - 1) * y := fun k hk ↦ by
      simp [hutail k ((le_max_left n m).trans hk), hxtail k ((le_max_right n m).trans hk)]
    rw [isUnit_tailConstantSubring_iff_of_tail htail_val htail_eq]
    refine ⟨fun k _ ↦ ?_, ?_⟩
    · have huk : IsUnit (u.1 k) := by
        by_cases hkn : k < n
        · exact hu_init k hkn
        · rw [hutail k (not_lt.mp hkn)]; exact hsU.map S.subtype
      have hqk := hR.isQuasinilpotent_sub_one huk
      have hcomm_k : x.1 k ∈ Ring.commutant (u.1 k - 1) := Ring.mem_commutant_iff.mpr <|
        congr_fun (congr_arg Subtype.val (Ring.mem_commutant_iff.mp hx)) k
      simpa using Ring.isQuasinilpotent_iff_one_sub.mp hqk (x.1 k) hcomm_k
    · have hqS := hS.isQuasinilpotent_sub_one hsU
      have hcomm_M : (⟨y, hy⟩ : S) ∈ Ring.commutant ((⟨s, hs⟩ : S) - 1) :=
        Ring.mem_commutant_iff.mpr <| Subtype.ext <| by
          simpa [hutail M (le_max_left n m), hxtail M (le_max_right n m)] using
            congr_fun (congr_arg Subtype.val (Ring.mem_commutant_iff.mp hx)) M
      exact Ring.isQuasinilpotent_iff_one_sub.mp hqS ⟨y, hy⟩ hcomm_M

end DirectProducts

/-! ### Corner rings -/

section CornerRings

variable {R : Type*} [Ring R]

/-- An element $x \in e R e$ is quasinilpotent in the corner ring $e R e$ if and only if $x$ is
quasinilpotent in $R$, i.e., $QN(e R e) = QN(R) \cap e R e$. -/
theorem isQuasinilpotent_corner_iff {e : R} (he : IsIdempotentElem e) {x : he.Corner} :
    Ring.IsQuasinilpotent x ↔ Ring.IsQuasinilpotent x.1 := by
  simp only [Ring.isQuasinilpotent_iff_one_sub, Ring.mem_commutant_iff]
  constructor
  · intro hx r hr
    have h_ere_x : (e * r * e) * x.1 = x.1 * r := by
      calc
        (e * r * e) * x.1 = e * (r * (e * x.1)) := by simp only [mul_assoc]
        _ = e * (r * x.1) := by rw [he.mul_corner_val]
        _ = (e * x.1) * r := by rw [← hr, mul_assoc]
        _ = x.1 * r := by rw [he.mul_corner_val]
    have h_x_ere : x.1 * (e * r * e) = x.1 * r := by
      calc
        x.1 * (e * r * e) = ((x.1 * e) * r) * e := by simp only [mul_assoc]
        _ = (x.1 * r) * e := by rw [he.corner_val_mul]
        _ = r * (x.1 * e) := by rw [hr, mul_assoc]
        _ = x.1 * r := by rw [he.corner_val_mul, ← hr]
    have hcomm : x * he.compress r = he.compress r * x := Subtype.ext <| by
      simp only [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress, h_ere_x, h_x_ere]
    have huR := he.isUnit_corner_iff.mp (hx (he.compress r) hcomm)
    have heq : 1 - e + ((1 : he.Corner) - x * he.compress r).1 = 1 - x.1 * r := by
      simp only [IsIdempotentElem.Corner.val_sub, IsIdempotentElem.Corner.val_one,
        IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress, h_x_ere]
      abel
    rwa [heq] at huR
  · intro hx y hy
    have hyR : x.1 * y.1 = y.1 * x.1 := congr_arg Subtype.val hy
    rw [he.isUnit_corner_iff]
    have heq : 1 - e + ((1 : he.Corner) - x * y).1 = 1 - x.1 * y.1 := by
      simp only [IsIdempotentElem.Corner.val_sub, IsIdempotentElem.Corner.val_one,
        IsIdempotentElem.Corner.val_mul]
      abel
    rw [heq]
    exact hx y.1 hyR

/-- Set-equality form $QN(e R e) = QN(R) \cap e R e$ for an idempotent $e \in R$. -/
theorem quasinilpotentSet_corner {e : R} (he : IsIdempotentElem e) :
    Ring.quasinilpotentSet he.Corner = (fun y : he.Corner ↦ y.1) ⁻¹' Ring.quasinilpotentSet R := by
  ext x
  simp only [Ring.mem_quasinilpotentSet_iff, Set.mem_preimage]
  exact isQuasinilpotent_corner_iff he

/-- If $R$ is a UQ ring and $e \in R$ is an idempotent, then the corner ring $e R e$ is a UQ
ring. -/
theorem IsIdempotentElem.isUQRing_corner [IsUQRing R] {e : R} (he : IsIdempotentElem e) :
    IsUQRing he.Corner where
  isQuasinilpotent_sub_one u hu := by
    have huR : IsUnit (1 - e + u.1) := he.isUnit_corner_iff.mp hu
    have hqR := IsUQRing.isQuasinilpotent_sub_one (R := R) huR
    rw [isQuasinilpotent_corner_iff he]
    have heq : (u - 1 : he.Corner).1 = (1 - e + u.1) - 1 := by
      simp only [IsIdempotentElem.Corner.val_sub, IsIdempotentElem.Corner.val_one]
      abel
    rwa [heq]

end CornerRings

/-! ### Trivial extensions, Morita contexts, triangular matrices, and power series -/

section ExtensionsAndMatrixRings

/-- The constant-diagonal subring $\left\{\begin{pmatrix} r & m \\ 0 & r \end{pmatrix}\right\}$
inside $\begin{pmatrix} R & M \\ 0 & R \end{pmatrix}$. -/
def constDiagFormalTriangularSubring (R M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] :
    Subring (FormalTriangular R R M) where
  carrier := {x : FormalTriangular R R M | x.fst = x.snd}
  zero_mem' := rfl
  one_mem' := rfl
  add_mem' {a b} ha hb := by change a.fst + b.fst = a.snd + b.snd; rw [ha, hb]
  neg_mem' {a} ha := by change -a.fst = -a.snd; rw [ha]
  mul_mem' {a b} ha hb := by change a.fst * b.fst = a.snd * b.snd; rw [ha, hb]

/-- Ring isomorphism between the trivial extension $T(R, M)$ and the constant-diagonal subring of
$\begin{pmatrix} R & M \\ 0 & R \end{pmatrix}$. -/
def trivSqZeroExtEquivConstDiagFormalTriangular (R M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] :
    TrivSqZeroExt R M ≃+* constDiagFormalTriangularSubring R M where
  toFun x := ⟨⟨x.fst, x.snd, x.fst⟩, rfl⟩
  invFun y := TrivSqZeroExt.inl y.1.fst + TrivSqZeroExt.inr y.1.offDiag
  left_inv x := by ext <;> simp
  right_inv y := by
    apply Subtype.ext
    have hy : y.1.fst = y.1.snd := y.2
    ext <;> simp [hy]
  map_mul' x y := by ext <;> simp [TrivSqZeroExt.snd_mul, add_comm]
  map_add' x y := by ext <;> simp

private noncomputable def upperToeplitzTwoEquivTrivSqZeroExtSelf (R : Type*) [Ring R] :
    Matrix.upperToeplitzSubring 2 R ≃+* TrivSqZeroExt R R where
  toFun M := TrivSqZeroExt.inl (M.1 0 0) + TrivSqZeroExt.inr (M.1 0 1)
  invFun x := Matrix.polyToUpperToeplitzRingHom 2 R
    (Polynomial.C x.fst + Polynomial.C x.snd * Polynomial.X)
  left_inv M := by
    rcases Matrix.mem_upperToeplitzSubring.mp M.2 with ⟨hup, htoep⟩
    apply Subtype.ext
    ext i j
    rw [Matrix.polyToUpperToeplitzRingHom_apply]
    fin_cases i <;> fin_cases j
    · simp
    · simp
    · simpa using (hup (by decide : (0 : Fin 2) < 1)).symm
    · simpa using (htoep 1 1 0 0 le_rfl le_rfl rfl).symm
  right_inv x := by
    ext
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      rw [Matrix.polyToUpperToeplitzRingHom_apply]; simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      rw [Matrix.polyToUpperToeplitzRingHom_apply]; simp
  map_mul' M N := by
    rcases Matrix.mem_upperToeplitzSubring.mp N.2 with ⟨hNup, hNtoep⟩
    have hN10 : N.1 1 0 = 0 := hNup (by decide : (0 : Fin 2) < 1)
    have hN11 : N.1 1 1 = N.1 0 0 := hNtoep 1 1 0 0 le_rfl le_rfl rfl
    ext
    · simp [Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hN10]
    · simp [Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hN11, TrivSqZeroExt.snd_mul,
        add_comm]
  map_add' M N := by ext <;> simp

/-- Ring isomorphism $T(R, R) \simeq R[X] / \langle X^2 \rangle$ for any ring $R$. -/
noncomputable def trivSqZeroExtSelfEquivQuotXSq (R : Type*) [Ring R] :
    TrivSqZeroExt R R ≃+* R[X] ⧸ TwoSidedIdeal.span ({Polynomial.X ^ 2} : Set R[X]) :=
  (upperToeplitzTwoEquivTrivSqZeroExtSelf R).symm.trans (Matrix.upperToeplitzQuotientEquiv 2 R)

/-- Off-diagonal bimodule carrier $P \oplus Q$ for a Morita context across rings $A$ and $B$,
equipped with the $(A \times B, A \times B)$-bimodule action
$(a, b) \cdot (p, q) = (a \cdot p, b \cdot q)$ and
$(p, q) \cdot (a, b) = (p \cdot b, q \cdot a)$. -/
@[ext]
structure OffDiagBimodule (P Q : Type*) where
  /-- Top-right $(1, 2)$ component in $P$. -/
  tr : P
  /-- Bottom-left $(2, 1)$ component in $Q$. -/
  bl : Q

namespace OffDiagBimodule

/-- Zero element of `OffDiagBimodule P Q`. -/
instance instZero {P Q : Type*} [Zero P] [Zero Q] : Zero (OffDiagBimodule P Q) := ⟨⟨0, 0⟩⟩
/-- Componentwise addition on `OffDiagBimodule P Q`. -/
instance instAdd {P Q : Type*} [Add P] [Add Q] : Add (OffDiagBimodule P Q) :=
  ⟨fun x y ↦ ⟨x.tr + y.tr, x.bl + y.bl⟩⟩
/-- Componentwise negation on `OffDiagBimodule P Q`. -/
instance instNeg {P Q : Type*} [Neg P] [Neg Q] : Neg (OffDiagBimodule P Q) :=
  ⟨fun x ↦ ⟨-x.tr, -x.bl⟩⟩
/-- Componentwise subtraction on `OffDiagBimodule P Q`. -/
instance instSub {P Q : Type*} [Sub P] [Sub Q] : Sub (OffDiagBimodule P Q) :=
  ⟨fun x y ↦ ⟨x.tr - y.tr, x.bl - y.bl⟩⟩

@[simp] theorem zero_tr {P Q : Type*} [Zero P] [Zero Q] : (0 : OffDiagBimodule P Q).tr = 0 := by
  rfl
@[simp] theorem zero_bl {P Q : Type*} [Zero P] [Zero Q] : (0 : OffDiagBimodule P Q).bl = 0 := by
  rfl
@[simp] theorem add_tr {P Q : Type*} [Add P] [Add Q] (x y : OffDiagBimodule P Q) :
    (x + y).tr = x.tr + y.tr := by rfl
@[simp] theorem add_bl {P Q : Type*} [Add P] [Add Q] (x y : OffDiagBimodule P Q) :
    (x + y).bl = x.bl + y.bl := by rfl
@[simp] theorem neg_tr {P Q : Type*} [Neg P] [Neg Q] (x : OffDiagBimodule P Q) :
    (-x).tr = -x.tr := by rfl
@[simp] theorem neg_bl {P Q : Type*} [Neg P] [Neg Q] (x : OffDiagBimodule P Q) :
    (-x).bl = -x.bl := by rfl

/-- Abelian group structure on `OffDiagBimodule P Q`. -/
instance instAddCommGroup {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] :
    AddCommGroup (OffDiagBimodule P Q) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n x := ⟨n • x.tr, n • x.bl⟩
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  zsmul n x := ⟨n • x.tr, n • x.bl⟩
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  add_comm _ _ := by ext <;> exact add_comm _ _

/-- Left $(A \times B)$-module structure $(a, b) \cdot (p, q) = (a \cdot p, b \cdot q)$. -/
instance instModuleLeft {A B P Q : Type*} [Semiring A] [Semiring B]
    [AddCommGroup P] [AddCommGroup Q] [Module A P] [Module B Q] :
    Module (A × B) (OffDiagBimodule P Q) where
  smul ab x := ⟨ab.1 • x.tr, ab.2 • x.bl⟩
  one_smul _ := by ext <;> exact one_smul _ _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul _ _

@[simp]
theorem left_smul_tr {A B P Q : Type*} [Semiring A] [Semiring B]
    [AddCommGroup P] [AddCommGroup Q] [Module A P] [Module B Q]
    (ab : A × B) (x : OffDiagBimodule P Q) : (ab • x).tr = ab.1 • x.tr := by rfl

@[simp]
theorem left_smul_bl {A B P Q : Type*} [Semiring A] [Semiring B]
    [AddCommGroup P] [AddCommGroup Q] [Module A P] [Module B Q]
    (ab : A × B) (x : OffDiagBimodule P Q) : (ab • x).bl = ab.2 • x.bl := by rfl

/-- Right $(A \times B)$-scalar action $(p, q) \cdot (a, b) = (p \cdot b, q \cdot a)$. -/
instance instSMulRight {A B P Q : Type*} [SMul Bᵐᵒᵖ P] [SMul Aᵐᵒᵖ Q] :
    SMul (A × B)ᵐᵒᵖ (OffDiagBimodule P Q) :=
  ⟨fun ab x ↦ ⟨op ab.unop.2 • x.tr, op ab.unop.1 • x.bl⟩⟩

@[simp]
theorem right_smul_tr {A B P Q : Type*} [SMul Bᵐᵒᵖ P] [SMul Aᵐᵒᵖ Q]
    (ab : (A × B)ᵐᵒᵖ) (x : OffDiagBimodule P Q) :
    (ab • x).tr = op ab.unop.2 • x.tr := by rfl

@[simp]
theorem right_smul_bl {A B P Q : Type*} [SMul Bᵐᵒᵖ P] [SMul Aᵐᵒᵖ Q]
    (ab : (A × B)ᵐᵒᵖ) (x : OffDiagBimodule P Q) :
    (ab • x).bl = op ab.unop.1 • x.bl := by rfl

/-- Right $(A \times B)$-module structure $(p, q) \cdot (a, b) = (p \cdot b, q \cdot a)$. -/
instance instModuleRight {A B P Q : Type*} [Semiring A] [Semiring B]
    [AddCommGroup P] [AddCommGroup Q] [Module Bᵐᵒᵖ P] [Module Aᵐᵒᵖ Q] :
    Module (A × B)ᵐᵒᵖ (OffDiagBimodule P Q) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [MulOpposite.unop_mul, MulOpposite.op_mul, mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add]
  add_smul _ _ _ := by ext <;> simp [MulOpposite.unop_add, MulOpposite.op_add, add_smul]
  zero_smul _ := by ext <;> simp

/-- Bimodule compatibility between the left and right $(A \times B)$-actions on
`OffDiagBimodule P Q`. -/
instance instSMulCommClass {A B P Q : Type*} [Semiring A] [Semiring B]
    [AddCommGroup P] [AddCommGroup Q] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
    [Module B Q] [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q] :
    SMulCommClass (A × B) (A × B)ᵐᵒᵖ (OffDiagBimodule P Q) where
  smul_comm _ _ _ := by ext <;> exact smul_comm _ _ _

end OffDiagBimodule

/-- A trivial Morita context (one whose pairings $M \times N \to A$ and $N \times M \to B$ vanish)
is isomorphic as a ring to the trivial extension $T(A \times B, M \oplus N)$. -/
def trivialMoritaMatrixRingEquiv {R₀ A B P Q : Type*} [CommSemiring R₀]
    [Ring A] [Algebra R₀ A] [Ring B] [Algebra R₀ B]
    [AddCommGroup P] [Module R₀ P] [Module A P] [Module Bᵐᵒᵖ P]
    [AddCommGroup Q] [Module R₀ Q] [Module B Q] [Module Aᵐᵒᵖ Q]
    (C : Algebra.MoritaPairing R₀ A B P Q) (hfst : C.fstPairing = 0) (hsnd : C.sndPairing = 0) :
    C.MatrixRing ≃+* TrivSqZeroExt (A × B) (OffDiagBimodule P Q) where
  toFun x := TrivSqZeroExt.inl (x.tl, x.br) + TrivSqZeroExt.inr ⟨x.tr, x.bl⟩
  invFun y := ⟨y.fst.1, y.snd.tr, y.snd.bl, y.fst.2⟩
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_mul' x y := by ext <;> simp [hfst, hsnd, TrivSqZeroExt.snd_mul, add_comm]
  map_add' x y := by ext <;> simp

/-- Ring isomorphism $\begin{pmatrix} R & N \\ 0 & S \end{pmatrix} \simeq T(R \times S, N)$ between
the formal triangular matrix ring and the trivial extension of $R \times S$ by $N$. -/
def formalTriangularEquivTrivSqZeroExt (R S N : Type*) [Ring R] [Ring S] [AddCommGroup N]
    [Module R N] [Module Sᵐᵒᵖ N] :
    FormalTriangular R S N ≃+* TrivSqZeroExt (R × S) (OffDiagBimodule N Unit) where
  toFun x := TrivSqZeroExt.inl (x.fst, x.snd) + TrivSqZeroExt.inr ⟨x.offDiag, ()⟩
  invFun y := ⟨y.fst.1, y.snd.tr, y.fst.2⟩
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_mul' x y := by ext <;> simp [TrivSqZeroExt.snd_mul, add_comm]
  map_add' x y := by ext <;> simp

@[simp]
theorem formalTriangularEquivTrivSqZeroExt_fst {R S N : Type*} [Ring R] [Ring S] [AddCommGroup N]
    [Module R N] [Module Sᵐᵒᵖ N] (x : FormalTriangular R S N) :
    (formalTriangularEquivTrivSqZeroExt R S N x).fst = (x.fst, x.snd) := by
  simp [formalTriangularEquivTrivSqZeroExt]

/-! #### (1) Trivial extensions $T(R, M)$ -/

section TrivSqZeroExt

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [SMulCommClass R Rᵐᵒᵖ M]

/-- If $r \in QN(R)$, then $(r, m) \in QN(T(R, M))$ for every $m \in M$. -/
theorem isQuasinilpotent_trivSqZeroExt_of_fst {x : TrivSqZeroExt R M}
    (hx : Ring.IsQuasinilpotent x.fst) : Ring.IsQuasinilpotent x := by
  rw [Ring.isQuasinilpotent_iff_one_sub]
  intro y hy
  have hcomm : y.fst ∈ Ring.commutant x.fst :=
    Ring.mem_commutant_iff.mpr (congr_arg TrivSqZeroExt.fst (Ring.mem_commutant_iff.mp hy))
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  simpa using Ring.isQuasinilpotent_iff_one_sub.mp hx y.fst hcomm

/-- Set-inclusion form $\{(r, m) \in T(R, M) : r \in QN(R)\} \subseteq QN(T(R, M))$. -/
theorem subset_quasinilpotentSet_trivSqZeroExt :
    {x : TrivSqZeroExt R M | x.fst ∈ Ring.quasinilpotentSet R} ⊆
      Ring.quasinilpotentSet (TrivSqZeroExt R M) := by
  intro x hx
  rw [Ring.mem_quasinilpotentSet_iff]
  exact isQuasinilpotent_trivSqZeroExt_of_fst (Ring.mem_quasinilpotentSet_iff.mp hx)

/-- When $R$ is a UQ ring, $(r, m) \in QN(T(R, M))$ if and only if $r \in QN(R)$. -/
theorem isQuasinilpotent_trivSqZeroExt_iff [IsUQRing R] {x : TrivSqZeroExt R M} :
    Ring.IsQuasinilpotent x ↔ Ring.IsQuasinilpotent x.fst := by
  refine ⟨fun hx ↦ ?_, isQuasinilpotent_trivSqZeroExt_of_fst⟩
  have hu : IsUnit (1 + x.fst) := by
    have h1 := isQuasinilpotent_isUnit_one_add hx
    rwa [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one] at h1
  simpa using IsUQRing.isQuasinilpotent_sub_one (R := R) hu

/-- Equality $QN(T(R, M)) = \{(r, m) \in T(R, M) : r \in QN(R)\}$ when $R$ is a UQ ring. -/
theorem quasinilpotentSet_trivSqZeroExt [IsUQRing R] :
    Ring.quasinilpotentSet (TrivSqZeroExt R M) =
      {x : TrivSqZeroExt R M | x.fst ∈ Ring.quasinilpotentSet R} := by
  ext x
  simp only [Ring.mem_quasinilpotentSet_iff, Set.mem_ofPred_eq]
  exact isQuasinilpotent_trivSqZeroExt_iff (x := x)

/-- The embedded base ring $R \simeq T(R, 0) \le T(R, M)$ is a good subring of $T(R, M)$. -/
theorem isGoodSubring_trivSqZeroExt_inlHom_range :
    IsGoodSubring (TrivSqZeroExt.inlHom R M).range := by
  rw [isGoodSubring_iff]
  rintro ⟨_, r, rfl⟩ hx
  have hr : IsUnit r := by simpa [TrivSqZeroExt.inlHom_apply] using hx
  exact hr.map (TrivSqZeroExt.inlHom R M).rangeRestrict

/-- The trivial extension $T(R, M)$ over a UQ ring $R$ is a UQ ring. -/
instance instIsUQRingTrivSqZeroExt [IsUQRing R] : IsUQRing (TrivSqZeroExt R M) where
  isQuasinilpotent_sub_one u hu := by
    apply isQuasinilpotent_trivSqZeroExt_of_fst
    simpa using IsUQRing.isQuasinilpotent_sub_one (R := R)
      (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp hu)

/-- The trivial extension $T(R, M)$ is a UQ ring if and only if $R$ is a UQ ring. -/
theorem isUQRing_trivSqZeroExt_iff :
    IsUQRing (TrivSqZeroExt R M) ↔ IsUQRing R := by
  refine ⟨fun hUQ ↦ ?_, fun _ ↦ instIsUQRingTrivSqZeroExt⟩
  let fstHom : TrivSqZeroExt R M →+* R :=
    { toFun := TrivSqZeroExt.fst
      map_one' := TrivSqZeroExt.fst_one
      map_mul' := TrivSqZeroExt.fst_mul
      map_zero' := TrivSqZeroExt.fst_zero
      map_add' := TrivSqZeroExt.fst_add }
  exact isUQRing_of_leftInverse (TrivSqZeroExt.inlHom R M) fstHom fun _ ↦ rfl

end TrivSqZeroExt

/-! #### (2) Formal triangular matrix rings $\begin{pmatrix} R & N \\ 0 & S \end{pmatrix}$ -/

section FormalTriangular

variable {R S N : Type*} [Ring R] [Ring S] [AddCommGroup N] [Module R N] [Module Sᵐᵒᵖ N]
  [SMulCommClass R Sᵐᵒᵖ N]

/-- An element of $\begin{pmatrix} R & N \\ 0 & S \end{pmatrix}$ is a unit if and only if both
diagonal entries are units. -/
theorem isUnit_formalTriangular_iff {x : FormalTriangular R S N} :
    IsUnit x ↔ IsUnit x.fst ∧ IsUnit x.snd := by
  rw [← MulEquiv.isUnit_map (formalTriangularEquivTrivSqZeroExt R S N),
    TrivSqZeroExt.isUnit_iff_isUnit_fst, formalTriangularEquivTrivSqZeroExt_fst, Prod.isUnit_iff]

/-- If $r \in QN(R)$ and $s \in QN(S)$, then $\begin{pmatrix} r & m \\ 0 & s \end{pmatrix}$ is
quasinilpotent in $\begin{pmatrix} R & N \\ 0 & S \end{pmatrix}$. -/
theorem isQuasinilpotent_formalTriangular_of_fst_of_snd {x : FormalTriangular R S N}
    (hr : Ring.IsQuasinilpotent x.fst) (hs : Ring.IsQuasinilpotent x.snd) :
    Ring.IsQuasinilpotent x := by
  rw [← (formalTriangularEquivTrivSqZeroExt R S N).isQuasinilpotent_iff]
  apply isQuasinilpotent_trivSqZeroExt_of_fst
  rw [formalTriangularEquivTrivSqZeroExt_fst, isQuasinilpotent_prod_iff]
  exact ⟨hr, hs⟩

/-- Set-inclusion form
$\left\{\begin{pmatrix} r & m \\ 0 & s \end{pmatrix} : r \in QN(R), s \in QN(S)\right\} \subseteq
QN\left(\begin{pmatrix} R & N \\ 0 & S \end{pmatrix}\right)$. -/
theorem subset_quasinilpotentSet_formalTriangular :
    {x : FormalTriangular R S N |
      x.fst ∈ Ring.quasinilpotentSet R ∧ x.snd ∈ Ring.quasinilpotentSet S} ⊆
      Ring.quasinilpotentSet (FormalTriangular R S N) := by
  rintro x ⟨hr, hs⟩
  rw [Ring.mem_quasinilpotentSet_iff] at hr hs ⊢
  exact isQuasinilpotent_formalTriangular_of_fst_of_snd hr hs

/-- When $R$ and $S$ are UQ rings, $\begin{pmatrix} r & m \\ 0 & s \end{pmatrix}$ is
quasinilpotent if and only if $r \in QN(R)$ and $s \in QN(S)$. -/
theorem isQuasinilpotent_formalTriangular_iff [IsUQRing R] [IsUQRing S]
    {x : FormalTriangular R S N} :
    Ring.IsQuasinilpotent x ↔ Ring.IsQuasinilpotent x.fst ∧ Ring.IsQuasinilpotent x.snd := by
  rw [← (formalTriangularEquivTrivSqZeroExt R S N).isQuasinilpotent_iff,
    isQuasinilpotent_trivSqZeroExt_iff, formalTriangularEquivTrivSqZeroExt_fst,
    isQuasinilpotent_prod_iff]

/-- Equality of $QN\left(\begin{pmatrix} R & N \\ 0 & S \end{pmatrix}\right)$ when $R$ and $S$
are UQ rings. -/
theorem quasinilpotentSet_formalTriangular [IsUQRing R] [IsUQRing S] :
    Ring.quasinilpotentSet (FormalTriangular R S N) =
      {x : FormalTriangular R S N |
        x.fst ∈ Ring.quasinilpotentSet R ∧ x.snd ∈ Ring.quasinilpotentSet S} := by
  ext x
  simp only [Ring.mem_quasinilpotentSet_iff, Set.mem_ofPred_eq]
  exact isQuasinilpotent_formalTriangular_iff (x := x)

/-- The formal triangular matrix ring $\begin{pmatrix} R & N \\ 0 & S \end{pmatrix}$ is a UQ ring
if and only if both $R$ and $S$ are UQ rings. -/
theorem isUQRing_formalTriangular_iff :
    IsUQRing (FormalTriangular R S N) ↔ IsUQRing R ∧ IsUQRing S := by
  rw [isUQRing_ringEquiv_iff (formalTriangularEquivTrivSqZeroExt R S N),
    isUQRing_trivSqZeroExt_iff, isUQRing_prod_iff]

/-- Formal triangular matrix ring over UQ rings $R$ and $S$ is a UQ ring. -/
instance instIsUQRingFormalTriangular [IsUQRing R] [IsUQRing S] :
    IsUQRing (FormalTriangular R S N) :=
  isUQRing_formalTriangular_iff.mpr ⟨‹_›, ‹_›⟩

end FormalTriangular

/-! #### (3) Upper triangular matrix rings $T_n(R)$ -/

section UpperTriangular

variable {n : ℕ} {R : Type*} [Ring R]

/-- An upper triangular $n \times n$ matrix $A \in T_n(R)$ is a unit in $T_n(R)$ if and only if
every diagonal entry $A_{i i}$ is a unit in $R$. -/
theorem isUnit_upperTriangularSubring_iff {A : Matrix.upperTriangularSubring (Fin n) R} :
    IsUnit A ↔ ∀ i : Fin n, IsUnit (A.1 i i) := by
  have hA : A.1.BlockTriangular id := Matrix.mem_upperTriangularSubring.mp A.2
  rw [← hA.exists_blockTriangular_inv_iff_forall_diag]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(↑u⁻¹ : Matrix.upperTriangularSubring (Fin n) R).1,
      Matrix.mem_upperTriangularSubring.mp (↑u⁻¹ : Matrix.upperTriangularSubring (Fin n) R).2,
      congrArg Subtype.val u.mul_inv, congrArg Subtype.val u.inv_mul⟩
  · rintro ⟨V, hV, hAV, hVA⟩
    exact ⟨⟨A, ⟨V, Matrix.mem_upperTriangularSubring.mpr hV⟩,
      Subtype.ext hAV, Subtype.ext hVA⟩, rfl⟩

/-- If every diagonal entry $A_{i i}$ of $A \in T_n(R)$ lies in $QN(R)$, then $A \in QN(T_n(R))$. -/
theorem isQuasinilpotent_upperTriangularSubring_of_diag
    {A : Matrix.upperTriangularSubring (Fin n) R}
    (hdiag : ∀ i : Fin n, Ring.IsQuasinilpotent (A.1 i i)) :
    Ring.IsQuasinilpotent A := by
  rw [Ring.isQuasinilpotent_iff_one_sub]
  intro B hcomm
  rw [isUnit_upperTriangularSubring_iff]
  intro i
  have hA := Matrix.mem_upperTriangularSubring.mp A.2
  have hB := Matrix.mem_upperTriangularSubring.mp B.2
  have hAB : B.1 i i ∈ Ring.commutant (A.1 i i) := by
    rw [Ring.mem_commutant_iff]
    have hcomm_eq : A * B = B * A := Ring.mem_commutant_iff.mp hcomm
    have heq := congr_fun (congr_fun (congr_arg Subtype.val hcomm_eq) i) i
    simpa [Subring.coe_mul, Matrix.mul_apply_diag_of_isUpperTriangular hA hB i,
      Matrix.mul_apply_diag_of_isUpperTriangular hB hA i] using heq
  have hu := Ring.isQuasinilpotent_iff_one_sub.mp (hdiag i) (B.1 i i) hAB
  simpa [Matrix.mul_apply_diag_of_isUpperTriangular hA hB i] using hu

/-- Set-inclusion form $\{(a_{i j}) \in T_n(R) : \forall i, a_{i i} \in QN(R)\} \subseteq
QN(T_n(R))$. -/
theorem subset_quasinilpotentSet_upperTriangularSubring :
    {A : Matrix.upperTriangularSubring (Fin n) R |
      ∀ i : Fin n, A.1 i i ∈ Ring.quasinilpotentSet R} ⊆
      Ring.quasinilpotentSet (Matrix.upperTriangularSubring (Fin n) R) := by
  intro A hA
  rw [Ring.mem_quasinilpotentSet_iff]
  exact isQuasinilpotent_upperTriangularSubring_of_diag fun i ↦
    Ring.mem_quasinilpotentSet_iff.mp (hA i)

/-- When $R$ is a UQ ring, $A \in T_n(R)$ is quasinilpotent if and only if each diagonal entry
$A_{i i}$ lies in $QN(R)$. -/
theorem isQuasinilpotent_upperTriangularSubring_iff [IsUQRing R]
    {A : Matrix.upperTriangularSubring (Fin n) R} :
    Ring.IsQuasinilpotent A ↔ ∀ i : Fin n, Ring.IsQuasinilpotent (A.1 i i) := by
  refine ⟨fun hA i ↦ ?_, isQuasinilpotent_upperTriangularSubring_of_diag⟩
  have hu : IsUnit (1 + A.1 i i) := by
    simpa using (isUnit_upperTriangularSubring_iff.mp (isQuasinilpotent_isUnit_one_add hA)) i
  simpa using IsUQRing.isQuasinilpotent_sub_one (R := R) hu

/-- Equality $QN(T_n(R)) = \{(a_{i j}) \in T_n(R) : \forall i, a_{i i} \in QN(R)\}$ when $R$ is a
UQ ring. -/
theorem quasinilpotentSet_upperTriangularSubring [IsUQRing R] :
    Ring.quasinilpotentSet (Matrix.upperTriangularSubring (Fin n) R) =
      {A : Matrix.upperTriangularSubring (Fin n) R |
        ∀ i : Fin n, A.1 i i ∈ Ring.quasinilpotentSet R} := by
  ext A
  simp only [Ring.mem_quasinilpotentSet_iff, Set.mem_ofPred_eq]
  exact isQuasinilpotent_upperTriangularSubring_iff (A := A)

/-- Over a UQ ring $R$, the upper triangular matrix ring $T_n(R)$ is a UQ ring. -/
instance instIsUQRingUpperTriangularSubring [IsUQRing R] :
    IsUQRing (Matrix.upperTriangularSubring (Fin n) R) where
  isQuasinilpotent_sub_one U hU := by
    apply isQuasinilpotent_upperTriangularSubring_of_diag
    intro i
    have hui : IsUnit (U.1 i i) := (isUnit_upperTriangularSubring_iff.mp hU) i
    simpa using IsUQRing.isQuasinilpotent_sub_one (R := R) hui

/-- For $n \ge 1$, the upper triangular matrix ring $T_n(R)$ is a UQ ring if and only if $R$ is a
UQ ring. -/
theorem isUQRing_upperTriangularSubring_iff [NeZero n] :
    IsUQRing (Matrix.upperTriangularSubring (Fin n) R) ↔ IsUQRing R := by
  refine ⟨fun hUQ ↦ ?_, fun _ ↦ instIsUQRingUpperTriangularSubring⟩
  let scalarDiag : R →+* Matrix.upperTriangularSubring (Fin n) R :=
    { toFun := fun r ↦ ⟨Matrix.diagonal fun _ ↦ r,
        Matrix.mem_upperTriangularSubring.mpr (Matrix.blockTriangular_diagonal _)⟩
      map_one' := Subtype.ext Matrix.diagonal_one
      map_mul' := fun _ _ ↦ Subtype.ext (Matrix.diagonal_mul_diagonal _ _).symm
      map_zero' := Subtype.ext Matrix.diagonal_zero
      map_add' := fun _ _ ↦ Subtype.ext (Matrix.diagonal_add _ _).symm }
  let diagZero : Matrix.upperTriangularSubring (Fin n) R →+* R :=
    { toFun := fun M ↦ M.1 0 0
      map_one' := Matrix.one_apply_eq 0
      map_mul' := fun M N ↦ Matrix.mul_apply_diag_of_isUpperTriangular
        (Matrix.mem_upperTriangularSubring.mp M.2) (Matrix.mem_upperTriangularSubring.mp N.2) 0
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact isUQRing_of_leftInverse scalarDiag diagZero fun _ ↦ Matrix.diagonal_apply_eq _ 0

end UpperTriangular

/-! #### (4) Truncated polynomial rings $R[X] / \langle X^n \rangle$ -/

section TruncatedPolynomials

private theorem upperToeplitz_le_upperTriangular (n : ℕ) (R : Type*) [Ring R] :
    Matrix.upperToeplitzSubring n R ≤ Matrix.upperTriangularSubring (Fin n) R :=
  Matrix.upperToeplitzSubring_le_constDiagUpperTriangularSubring.trans
    Matrix.constDiagUpperTriangularSubring_le_upperTriangularSubring

/-- The upper-Toeplitz subring $V_n(R)$ viewed as a subring of $T_n(R)$. -/
def upperToeplitzInUpperTriangularSubring (n : ℕ) (R : Type*) [Ring R] :
    Subring (Matrix.upperTriangularSubring (Fin n) R) :=
  (Subring.inclusion (upperToeplitz_le_upperTriangular n R)).range

/-- An upper-Toeplitz matrix $M \in V_n(R)$ ($n \ge 1$) is a unit in $V_n(R)$ if and only if its
constant diagonal entry $M_{0 0}$ is a unit in $R$. -/
theorem isUnit_upperToeplitzSubring_iff {n : ℕ} [NeZero n] {R : Type*} [Ring R]
    {M : Matrix.upperToeplitzSubring n R} :
    IsUnit M ↔ IsUnit (M.1 0 0) := by
  let incl := Subring.inclusion (upperToeplitz_le_upperTriangular n R)
  constructor
  · intro hM
    exact (isUnit_upperTriangularSubring_iff.mp (hM.map incl)) 0
  · intro h0
    let u := h0.unit
    let D : Matrix.upperToeplitzSubring n R :=
      Matrix.polyToUpperToeplitzRingHom n R (Polynomial.C (u : R))
    let Dinv : Matrix.upperToeplitzSubring n R :=
      Matrix.polyToUpperToeplitzRingHom n R (Polynomial.C (↑u⁻¹ : R))
    have hDDinv : D * Dinv = 1 := by simp only [D, Dinv, ← map_mul, Units.mul_inv, map_one]
    have hDinvD : Dinv * D = 1 := by simp only [D, Dinv, ← map_mul, Units.inv_mul, map_one]
    have hDu : IsUnit D := ⟨⟨D, Dinv, hDDinv, hDinvD⟩, rfl⟩
    let N : Matrix.upperToeplitzSubring n R := 1 - Dinv * M
    have hN0 : N.1 0 0 = 0 := by
      have hDinv0 : Dinv.1 0 0 = ↑u⁻¹ := by
        rw [Matrix.polyToUpperToeplitzRingHom_apply]; simp
      have hmul0 : (Dinv.1 * M.1) 0 0 = Dinv.1 0 0 * M.1 0 0 :=
        Matrix.mul_apply_diag_of_isUpperTriangular
          (Matrix.mem_upperToeplitzSubring.mp Dinv.2).1
          (Matrix.mem_upperToeplitzSubring.mp M.2).1 0
      change (1 - Dinv.1 * M.1) 0 0 = 0
      rw [Matrix.sub_apply, Matrix.one_apply_eq, hmul0, hDinv0]
      exact sub_eq_zero.mpr (Units.inv_mul u).symm
    have hNdiag : ∀ i : Fin n, N.1 i i = 0 := fun i ↦ by
      rw [(Matrix.mem_constDiagUpperTriangularSubring.mp
        (Matrix.upperToeplitzSubring_le_constDiagUpperTriangularSubring N.2)).2 i 0, hN0]
    have hNil : IsNilpotent N := ⟨n, Subtype.ext <| by
      simpa [Fintype.card_fin] using
        Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero
          (Matrix.mem_upperToeplitzSubring.mp N.2).1 hNdiag⟩
    have h1N : IsUnit (Dinv * M) := by simpa [N] using hNil.isUnit_one_sub
    have hM_eq : M = D * (Dinv * M) := by rw [← mul_assoc, hDDinv, one_mul]
    exact hM_eq ▸ hDu.mul h1N

/-- The Toeplitz copy of $R[X] / \langle X^n \rangle$ inside $T_n(R)$ is a good subring of
$T_n(R)$. -/
theorem isGoodSubring_upperToeplitzInUpperTriangularSubring (n : ℕ) (R : Type*) [Ring R] :
    IsGoodSubring (upperToeplitzInUpperTriangularSubring n R) := by
  rw [isGoodSubring_iff]
  rcases eq_or_ne n 0 with rfl | hn
  · have : Subsingleton (upperToeplitzInUpperTriangularSubring 0 R) :=
      ⟨fun a b ↦ Subtype.ext (Subtype.ext (Matrix.ext fun i ↦ Fin.elim0 i))⟩
    intro s _
    exact Subsingleton.elim s 1 ▸ isUnit_one
  · have : NeZero n := ⟨hn⟩
    rintro ⟨_, M, rfl⟩ hA
    have hM : IsUnit M :=
      isUnit_upperToeplitzSubring_iff.mpr ((isUnit_upperTriangularSubring_iff.mp hA) 0)
    exact hM.map (Subring.inclusion (upperToeplitz_le_upperTriangular n R)).rangeRestrict

/-- Constant-coefficient ring homomorphism $R[X] / \langle X^n \rangle \to R$ for $n \ge 1$. -/
noncomputable def truncPolyConstantCoeff (n : ℕ) [NeZero n] (R : Type*) [Ring R] :
    (R[X] ⧸ TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X])) →+* R where
  toFun q := ((Matrix.upperToeplitzQuotientEquiv n R).symm q).1 0 0
  map_one' := by simp [RingEquiv.map_one]
  map_mul' q₁ q₂ := by
    rw [map_mul]
    exact Matrix.mul_apply_diag_of_isUpperTriangular
      (Matrix.mem_upperToeplitzSubring.mp
        ((Matrix.upperToeplitzQuotientEquiv n R).symm q₁).2).1
      (Matrix.mem_upperToeplitzSubring.mp
        ((Matrix.upperToeplitzQuotientEquiv n R).symm q₂).2).1 0
  map_zero' := by simp
  map_add' q₁ q₂ := by rw [map_add]; rfl

section TruncatedPolynomialsAPI

variable {n : ℕ} [NeZero n] {R : Type*} [Ring R]

@[simp]
theorem truncPolyConstantCoeff_mk (p : R[X]) :
    truncPolyConstantCoeff n R
      (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X])) p) =
      p.coeff 0 := by
  simp [truncPolyConstantCoeff, Matrix.polyToUpperToeplitzRingHom_apply]

/-- For $n \ge 1$, an element of $R[X] / \langle X^n \rangle$ is a unit if and only if its
constant coefficient is a unit in $R$. -/
theorem isUnit_quotient_span_X_pow_iff
    {q : R[X] ⧸ TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X])} :
    IsUnit q ↔ IsUnit (truncPolyConstantCoeff n R q) := by
  rw [← MulEquiv.isUnit_map (Matrix.upperToeplitzQuotientEquiv n R).symm,
    isUnit_upperToeplitzSubring_iff]
  rfl

/-- For $n \ge 1$, if the constant coefficient of $q \in R[X] / \langle X^n \rangle$ belongs to
$QN(R)$, then $q \in QN(R[X] / \langle X^n \rangle)$. -/
theorem isQuasinilpotent_quotient_span_X_pow_of_constantCoeff
    {q : R[X] ⧸ TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X])}
    (hq : Ring.IsQuasinilpotent (truncPolyConstantCoeff n R q)) :
    Ring.IsQuasinilpotent q := by
  let M : Matrix.upperToeplitzSubring n R := (Matrix.upperToeplitzQuotientEquiv n R).symm q
  let incl := Subring.inclusion (upperToeplitz_le_upperTriangular n R)
  have hdiag : ∀ i : Fin n, Ring.IsQuasinilpotent ((incl M).1 i i) := fun i ↦ by
    have hconst : M.1 i i = M.1 0 0 :=
      (Matrix.mem_constDiagUpperTriangularSubring.mp
        (Matrix.upperToeplitzSubring_le_constDiagUpperTriangularSubring M.2)).2 i 0
    change Ring.IsQuasinilpotent (M.1 i i)
    rwa [hconst]
  have hqRange : Ring.IsQuasinilpotent (incl.rangeRestrict M) :=
    (isGoodSubring_upperToeplitzInUpperTriangularSubring n R).isQuasinilpotent
      (isQuasinilpotent_upperTriangularSubring_of_diag hdiag)
  let equivRange : Matrix.upperToeplitzSubring n R ≃+* upperToeplitzInUpperTriangularSubring n R :=
    { toFun := incl.rangeRestrict
      invFun := fun x ↦ ⟨x.1.1, by
        rcases x.2 with ⟨y, hy⟩
        have hval : y.1 = x.1.1 := congr_arg Subtype.val hy
        exact hval ▸ y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun x ↦ by rcases x with ⟨_, y, rfl⟩; rfl
      map_mul' := fun x y ↦ map_mul incl.rangeRestrict x y
      map_add' := fun x y ↦ map_add incl.rangeRestrict x y }
  have hqM : Ring.IsQuasinilpotent M := equivRange.isQuasinilpotent_iff.mp hqRange
  simpa [M] using (Matrix.upperToeplitzQuotientEquiv n R).isQuasinilpotent_iff.mpr hqM

/-- Coset form: for $n \ge 1$ and $p \in R[X]$, if $p_0 \in QN(R)$ then the class of $p$ in
$R[X] / \langle X^n \rangle$ is quasinilpotent. -/
theorem isQuasinilpotent_mk_span_X_pow_of_coeff_zero {p : R[X]}
    (hp : Ring.IsQuasinilpotent (p.coeff 0)) :
    Ring.IsQuasinilpotent
      (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X])) p) :=
  isQuasinilpotent_quotient_span_X_pow_of_constantCoeff (by simpa using hp)

/-- Set-inclusion form $\{q \in R[X] / \langle X^n \rangle : a_0(q) \in QN(R)\} \subseteq
QN(R[X] / \langle X^n \rangle)$ for $n \ge 1$. -/
theorem subset_quasinilpotentSet_quotient_span_X_pow :
    {q : R[X] ⧸ TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X]) |
      truncPolyConstantCoeff n R q ∈ Ring.quasinilpotentSet R} ⊆
      Ring.quasinilpotentSet (R[X] ⧸ TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X])) :=
  fun _ hq ↦ Ring.mem_quasinilpotentSet_iff.mpr
    (isQuasinilpotent_quotient_span_X_pow_of_constantCoeff (Ring.mem_quasinilpotentSet_iff.mp hq))

/-- For $n \ge 1$ over a UQ ring $R$, an element of $R[X] / \langle X^n \rangle$ is
quasinilpotent if and only if its constant coefficient lies in $QN(R)$. -/
theorem isQuasinilpotent_quotient_span_X_pow_iff [IsUQRing R]
    {q : R[X] ⧸ TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X])} :
    Ring.IsQuasinilpotent q ↔ Ring.IsQuasinilpotent (truncPolyConstantCoeff n R q) := by
  refine ⟨fun hq ↦ ?_, isQuasinilpotent_quotient_span_X_pow_of_constantCoeff⟩
  have hu : IsUnit (1 - truncPolyConstantCoeff n R q) := by
    simpa [map_sub, map_one] using
      isUnit_quotient_span_X_pow_iff.mp (isQuasinilpotent_isUnit_one_sub hq)
  simpa using IsUQRing.isQuasinilpotent_one_sub (R := R) hu

/-- Coset form of the quasinilpotent equivalence in $R[X] / \langle X^n \rangle$ ($n \ge 1$) over
a UQ ring $R$. -/
theorem isQuasinilpotent_mk_span_X_pow_iff [IsUQRing R] {p : R[X]} :
    Ring.IsQuasinilpotent
      (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X])) p) ↔
      Ring.IsQuasinilpotent (p.coeff 0) := by
  rw [isQuasinilpotent_quotient_span_X_pow_iff, truncPolyConstantCoeff_mk]

/-- Equality $QN(R[X] / \langle X^n \rangle) = \{q : a_0(q) \in QN(R)\}$ ($n \ge 1$) when $R$ is
a UQ ring. -/
theorem quasinilpotentSet_quotient_span_X_pow [IsUQRing R] :
    Ring.quasinilpotentSet (R[X] ⧸ TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X])) =
      {q : R[X] ⧸ TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X]) |
        truncPolyConstantCoeff n R q ∈ Ring.quasinilpotentSet R} := by
  ext q
  simp only [Ring.mem_quasinilpotentSet_iff, Set.mem_ofPred_eq]
  exact isQuasinilpotent_quotient_span_X_pow_iff (q := q)

/-- Over a UQ ring $R$, the truncated polynomial ring $R[X] / \langle X^n \rangle$ ($n \ge 1$) is
a UQ ring. -/
instance instIsUQRingQuotientSpanXPow [IsUQRing R] :
    IsUQRing (R[X] ⧸ TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X])) where
  isQuasinilpotent_sub_one u hu := by
    apply isQuasinilpotent_quotient_span_X_pow_of_constantCoeff
    simpa [map_sub, map_one] using
      IsUQRing.isQuasinilpotent_sub_one (R := R) (isUnit_quotient_span_X_pow_iff.mp hu)

/-- For $n \ge 1$, the truncated polynomial ring $R[X] / \langle X^n \rangle$ is a UQ ring if and
only if $R$ is a UQ ring. -/
theorem isUQRing_quotient_span_X_pow_iff :
    IsUQRing (R[X] ⧸ TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X])) ↔ IsUQRing R := by
  refine ⟨fun hUQ ↦ ?_, fun _ ↦ instIsUQRingQuotientSpanXPow⟩
  let constHom : R →+* R[X] ⧸ TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X]) :=
    (TwoSidedIdeal.Quotient.mkRingHom
      (TwoSidedIdeal.span ({Polynomial.X ^ n} : Set R[X]))).comp Polynomial.C
  exact isUQRing_of_leftInverse constHom (truncPolyConstantCoeff n R) fun r ↦ by
    simp [constHom, TwoSidedIdeal.Quotient.coe_mkRingHom]

end TruncatedPolynomialsAPI

end TruncatedPolynomials

/-! #### (5) Formal power series rings $R\llbracket X \rrbracket$ -/

section PowerSeries

variable {R : Type*} [Ring R]

/-- If the constant coefficient of $\varphi \in R\llbracket X \rrbracket$ belongs to $QN(R)$, then
$\varphi \in QN(R\llbracket X \rrbracket)$. -/
theorem isQuasinilpotent_powerSeries_of_constantCoeff {φ : PowerSeries R}
    (hφ : Ring.IsQuasinilpotent (PowerSeries.constantCoeff φ)) :
    Ring.IsQuasinilpotent φ := by
  rw [Ring.isQuasinilpotent_iff_one_sub]
  intro ψ hcomm
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hcomm0 : PowerSeries.constantCoeff ψ ∈ Ring.commutant (PowerSeries.constantCoeff φ) := by
    rw [Ring.mem_commutant_iff, ← map_mul, ← map_mul, Ring.mem_commutant_iff.mp hcomm]
  simpa using Ring.isQuasinilpotent_iff_one_sub.mp hφ (PowerSeries.constantCoeff ψ) hcomm0

/-- Set-inclusion form $\{\varphi \in R\llbracket X \rrbracket : a_0(\varphi) \in QN(R)\}
\subseteq QN(R\llbracket X \rrbracket)$. -/
theorem subset_quasinilpotentSet_powerSeries :
    {φ : PowerSeries R | PowerSeries.constantCoeff φ ∈ Ring.quasinilpotentSet R} ⊆
      Ring.quasinilpotentSet (PowerSeries R) := fun _ hφ ↦
  Ring.mem_quasinilpotentSet_iff.mpr
    (isQuasinilpotent_powerSeries_of_constantCoeff (Ring.mem_quasinilpotentSet_iff.mp hφ))

/-- When $R$ is a UQ ring, $\varphi \in R\llbracket X \rrbracket$ is quasinilpotent if and only if
its constant coefficient lies in $QN(R)$. -/
theorem isQuasinilpotent_powerSeries_iff [IsUQRing R] {φ : PowerSeries R} :
    Ring.IsQuasinilpotent φ ↔ Ring.IsQuasinilpotent (PowerSeries.constantCoeff φ) := by
  refine ⟨fun hφ ↦ ?_, isQuasinilpotent_powerSeries_of_constantCoeff⟩
  have hu : IsUnit (1 + PowerSeries.constantCoeff φ) := by
    simpa using PowerSeries.isUnit_iff_constantCoeff.mp (isQuasinilpotent_isUnit_one_add hφ)
  simpa using IsUQRing.isQuasinilpotent_sub_one (R := R) hu

/-- Equality $QN(R\llbracket X \rrbracket) = \{\varphi \in R\llbracket X \rrbracket :
a_0(\varphi) \in QN(R)\}$ when $R$ is a UQ ring. -/
theorem quasinilpotentSet_powerSeries [IsUQRing R] :
    Ring.quasinilpotentSet (PowerSeries R) =
      {φ : PowerSeries R | PowerSeries.constantCoeff φ ∈ Ring.quasinilpotentSet R} := by
  ext φ
  simp only [Ring.mem_quasinilpotentSet_iff, Set.mem_ofPred_eq]
  exact isQuasinilpotent_powerSeries_iff (φ := φ)

/-- Over a UQ ring $R$, the formal power series ring $R\llbracket X \rrbracket$ is a UQ ring. -/
instance instIsUQRingPowerSeries [IsUQRing R] : IsUQRing (PowerSeries R) where
  isQuasinilpotent_sub_one φ hφ := by
    apply isQuasinilpotent_powerSeries_of_constantCoeff
    have hu0 : IsUnit (PowerSeries.constantCoeff φ) :=
      PowerSeries.isUnit_iff_constantCoeff.mp hφ
    simpa using IsUQRing.isQuasinilpotent_sub_one (R := R) hu0

/-- The formal power series ring $R\llbracket X \rrbracket$ is a UQ ring if and only if $R$ is a
UQ ring. -/
theorem isUQRing_powerSeries_iff :
    IsUQRing (PowerSeries R) ↔ IsUQRing R :=
  ⟨fun _ ↦ isUQRing_of_leftInverse (PowerSeries.C : R →+* PowerSeries R)
    PowerSeries.constantCoeff PowerSeries.constantCoeff_C,
   fun _ ↦ instIsUQRingPowerSeries⟩

end PowerSeries

end ExtensionsAndMatrixRings

/-! ### Quotients modulo two-sided ideals contained in $J(R)$ -/

section JacobsonQuotients

variable {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]

/-- For a two-sided ideal $I \subseteq J(R)$, the coset $\overline{a} \in R / I$ is a unit if and
only if $a$ is a unit in $R$. -/
theorem isUnit_quotient_mk_iff (hI : I ≤ Ring.jacobson R) {a : R} :
    IsUnit (Ideal.Quotient.mk I a) ↔ IsUnit a :=
  Ring.isUnit_quotient_mk_iff_of_le_jacobson hI

/-- For a two-sided ideal $I \subseteq J(R)$, $\overline{a} \in J(R / I)$ if and only if
$a \in J(R)$. -/
theorem mem_jacobson_quotient_mk_iff (hI : I ≤ Ring.jacobson R) {a : R} :
    Ideal.Quotient.mk I a ∈ Ring.jacobson (R ⧸ I) ↔ a ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  constructor
  · intro h y
    have hy := h (Ideal.Quotient.mk I y)
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), ← map_add, isUnit_quotient_mk_iff hI] at hy
    exact hy
  · intro h ybar
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ybar
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), ← map_add, isUnit_quotient_mk_iff hI]
    exact h y

/-- If $I \subseteq J(R)$ is a two-sided ideal and $\overline{q} \in QN(R / I)$, then
$q \in QN(R)$. -/
theorem isQuasinilpotent_of_quotient_mk (hI : I ≤ Ring.jacobson R) {q : R}
    (hq : Ring.IsQuasinilpotent (Ideal.Quotient.mk I q)) : Ring.IsQuasinilpotent q := by
  rw [Ring.isQuasinilpotent_iff_one_sub]
  intro p hp
  have hpbar : Ideal.Quotient.mk I p ∈ Ring.commutant (Ideal.Quotient.mk I q) := by
    rw [Ring.mem_commutant_iff, ← map_mul, ← map_mul, Ring.mem_commutant_iff.mp hp]
  have hu := Ring.isQuasinilpotent_iff_one_sub.mp hq (Ideal.Quotient.mk I p) hpbar
  rw [← map_mul, ← map_one (Ideal.Quotient.mk I), ← map_sub, isUnit_quotient_mk_iff hI] at hu
  exact hu

/-- If $I \subseteq J(R)$ is a two-sided ideal, $\overline{q} \in QN(R / I)$, and $p \in I$, then
$q + p \in QN(R)$. -/
theorem isQuasinilpotent_add_of_quotient_mk (hI : I ≤ Ring.jacobson R) {q p : R}
    (hq : Ring.IsQuasinilpotent (Ideal.Quotient.mk I q)) (hp : p ∈ I) :
    Ring.IsQuasinilpotent (q + p) := by
  apply isQuasinilpotent_of_quotient_mk hI
  have hp0 : Ideal.Quotient.mk I p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
  simpa [map_add, hp0] using hq

/-- If $I \subseteq J(R)$ is a two-sided ideal and $R / I$ is a UQ ring, then $R$ is a UQ ring. -/
theorem isUQRing_of_quotient (hI : I ≤ Ring.jacobson R) [IsUQRing (R ⧸ I)] : IsUQRing R where
  isQuasinilpotent_sub_one u hu := by
    have hubar : IsUnit (Ideal.Quotient.mk I u) := hu.map (Ideal.Quotient.mk I)
    have hqbar : Ring.IsQuasinilpotent (Ideal.Quotient.mk I (u - 1)) := by
      simpa [map_sub, map_one] using IsUQRing.isQuasinilpotent_sub_one (R := R ⧸ I) hubar
    exact isQuasinilpotent_of_quotient_mk hI hqbar

/-- If $R / J(R)$ is a UQ ring, then $R$ is a UQ ring. -/
theorem isUQRing_of_quotient_jacobson [IsUQRing (R ⧸ Ring.jacobson R)] : IsUQRing R :=
  isUQRing_of_quotient le_rfl

/-- For a two-sided ideal $I \subseteq J(R)$, $R$ is a UJ ring if and only if $R / I$ is a UJ
ring. -/
theorem isUJRing_iff_quotient (hI : I ≤ Ring.jacobson R) :
    IsUJRing R ↔ IsUJRing (R ⧸ I) := by
  rw [isUJRing_iff, isUJRing_iff]
  constructor
  · intro h ubar hubar
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective ubar
    have hu : IsUnit u := (isUnit_quotient_mk_iff hI).mp hubar
    rw [← map_one (Ideal.Quotient.mk I), ← map_sub, mem_jacobson_quotient_mk_iff hI]
    exact h hu
  · intro h u hu
    have hubar : IsUnit (Ideal.Quotient.mk I u) := hu.map (Ideal.Quotient.mk I)
    have hm := h hubar
    rwa [← map_one (Ideal.Quotient.mk I), ← map_sub, mem_jacobson_quotient_mk_iff hI] at hm

/-- A ring $R$ is a UJ ring if and only if $R / J(R)$ is a UJ ring. -/
theorem isUJRing_iff_quotient_jacobson :
    IsUJRing R ↔ IsUJRing (R ⧸ Ring.jacobson R) :=
  isUJRing_iff_quotient le_rfl

end JacobsonQuotients

end Papers.arxiv_2402_15455

end
