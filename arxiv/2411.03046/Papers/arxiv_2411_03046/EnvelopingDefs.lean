module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Chen, Chuangchuang Kang, Jiafeng Lü,
   "Universal enveloping algebras of weighted differential Poisson algebras", arXiv:2411.03046
   (v1), https://arxiv.org/abs/2411.03046. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Poisson.Enveloping
public import Papers.arxiv_2411_03046.Defs

/-!
# Universal Enveloping Algebras and P-Triples of Weighted Differential Poisson Algebras

Building on the canonical Oh–Umirbaev universal enveloping algebra carrier
`LinearMap.PoissonEnveloping` (`PaperLib.RingTheory.Poisson.Enveloping`) and the weighted
differential Poisson algebra hierarchy (`Papers.arxiv_2411_03046.Defs`), this module formalizes
the first half of Section 3 of `arXiv:2411.03046v1`, proved under standard Lean axioms:

- Unique `λ`-differential and modified `λ`-differential algebra operators `envelopingLambdaDiff`
  and `envelopingModLambdaDiff` on `B.PoissonEnveloping` extending `d` on both `M`-generators and
  `H`-generators (`B.poissonEnvelopingM (d a)` and `B.poissonEnvelopingH (d a)`), constructed via a
  weighted semidirect `R`-algebra lift of `B.poissonEnvelopingLift`.
- `P`-triples `IsLambdaPTriple` and `IsModLambdaPTriple` into associative unital `R`-algebras, the
  canonical `P`-triple structure on `B.PoissonEnveloping`, and the shift equivalence
  `isModLambdaPTriple_iff_add_smul_id`.
- Universal bi-commuting lift and uniqueness (`lambdaPTripleLift`,
  `existsUnique_lambdaPTriple_hom`, `modLambdaPTripleLift`,
  `existsUnique_modLambdaPTriple_hom`) of (modified) `λ`-differential algebra homomorphisms out of
  `B.PoissonEnveloping`.
- Genuine characteristic-zero Darboux counterexample witnessing that `B.PoissonEnveloping` is
  non-commutative while requiring the target algebra in a `P`-triple to be commutative forces every
  `P`-triple of `(K[q, p], darbouxBracket, 0)` to collapse to the zero ring.

## Main declarations

- `envelopingLambdaDiff`, `envelopingLambdaDiff_isLambdaDiffOp`, `envelopingLambdaDiff_m`,
  `envelopingLambdaDiff_h`, `eq_envelopingLambdaDiff`, `existsUnique_envelopingLambdaDiff`,
  `IsLambdaDP.existsUnique_envelopingLambdaDiff`.
- `envelopingModLambdaDiff`, `envelopingModLambdaDiff_def`,
  `envelopingModLambdaDiff_add_smul_id`, `envelopingModLambdaDiff_isModLambdaDiffOp`,
  `envelopingModLambdaDiff_m`, `envelopingModLambdaDiff_h`, `eq_envelopingModLambdaDiff`,
  `existsUnique_envelopingModLambdaDiff`, `IsModLambdaDP.existsUnique_envelopingModLambdaDiff`.
- `IsLambdaPTriple`, `IsModLambdaPTriple`, `isModLambdaPTriple_iff_add_smul_id`,
  `isLambdaPTriple_enveloping`, `isModLambdaPTriple_enveloping`,
  `subsingleton_of_comm_lambdaPTriple_darboux`,
  `darboux_enveloping_noncomm_and_comm_ptriple_subsingleton`.
- `lambdaPTripleLift`, `existsUnique_lambdaPTriple_hom`,
  `modLambdaPTripleLift`, `existsUnique_modLambdaPTriple_hom`.

## Source correspondence

From `main.tex` (`arXiv:2411.03046v1`):
- `\label{def:Uni-enve-alg}` (`main.tex:1368-1384`, `\label{eq:rela-M-pro}`–
  `\label{eq:rela-M-unit}`): represented directly by `LinearMap.PoissonEnveloping`,
  `LinearMap.poissonEnvelopingM`, and `LinearMap.poissonEnvelopingH`.
- `\label{pro:uni-enve-alg}` (`main.tex:1386-1433`): `envelopingLambdaDiff`,
  `envelopingModLambdaDiff`, `existsUnique_envelopingLambdaDiff`,
  `existsUnique_envelopingModLambdaDiff`.
- `\label{defi:P-triple}` (`main.tex:1435-1445`) and `\label{rmk:ex-triple}` (`main.tex:1462-1464`):
  `IsLambdaPTriple`, `IsModLambdaPTriple`, `isLambdaPTriple_enveloping`,
  `isModLambdaPTriple_enveloping`.
- `\label{thm:bi-commute}` (`main.tex:1466-1504`): `lambdaPTripleLift`,
  `existsUnique_lambdaPTriple_hom`, `modLambdaPTripleLift`, `existsUnique_modLambdaPTriple_hom`.

## Formalization Notes

See `README.md#formalization-notes`. In `(P1)` of `\label{defi:P-triple}`, the target algebra
must be an associative (not necessarily commutative) (modified) `λ`-differential `R`-algebra so
that `(A^{ue}, M, H)` in `\label{rmk:ex-triple}` is a valid `P`-triple; see
`darboux_enveloping_noncomm_and_comm_ptriple_subsingleton`.
-/

public section

namespace Papers.arxiv_2411_03046

/-! ### 1. Weighted semidirect algebra and differential structure on `B.PoissonEnveloping` -/

section SemidirectConstruction

variable {R E : Type*}

/-- File-local weighted tangent/semidirect `R`-algebra on `E × E` with multiplication
`(x₁, x₂) * (y₁, y₂) = (x₁ * y₁, x₂ * y₁ + x₁ * y₂ + lam • (x₂ * y₂))`, encoding `λ`-differential
operators on `E` as algebra sections of the first projection. -/
private structure LambdaDiffSemidirect (lam : R) (E : Type*) where
  fst : E
  snd : E

private theorem LambdaDiffSemidirect.ext {lam : R} {x y : LambdaDiffSemidirect lam E}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h₁; cases h₂; rfl

section RingOps

variable [Ring E]

private instance (lam : R) : Zero (LambdaDiffSemidirect lam E) := ⟨⟨0, 0⟩⟩
private instance (lam : R) : One (LambdaDiffSemidirect lam E) := ⟨⟨1, 0⟩⟩
private instance (lam : R) : Add (LambdaDiffSemidirect lam E) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
private instance (lam : R) : Neg (LambdaDiffSemidirect lam E) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
private instance (lam : R) : Sub (LambdaDiffSemidirect lam E) :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
private instance (lam : R) : SMul ℕ (LambdaDiffSemidirect lam E) :=
  ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩
private instance (lam : R) : SMul ℤ (LambdaDiffSemidirect lam E) :=
  ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩
private instance (lam : R) : NatCast (LambdaDiffSemidirect lam E) := ⟨fun n ↦ ⟨n, 0⟩⟩
private instance (lam : R) : IntCast (LambdaDiffSemidirect lam E) := ⟨fun n ↦ ⟨n, 0⟩⟩

@[simp] private lemma fst_zero (lam : R) : (0 : LambdaDiffSemidirect lam E).fst = 0 := rfl
@[simp] private lemma snd_zero (lam : R) : (0 : LambdaDiffSemidirect lam E).snd = 0 := rfl
@[simp] private lemma fst_one (lam : R) : (1 : LambdaDiffSemidirect lam E).fst = 1 := rfl
@[simp] private lemma snd_one (lam : R) : (1 : LambdaDiffSemidirect lam E).snd = 0 := rfl
@[simp] private lemma fst_add {lam : R} (x y : LambdaDiffSemidirect lam E) :
    (x + y).fst = x.fst + y.fst := rfl
@[simp] private lemma snd_add {lam : R} (x y : LambdaDiffSemidirect lam E) :
    (x + y).snd = x.snd + y.snd := rfl
@[simp] private lemma fst_sub {lam : R} (x y : LambdaDiffSemidirect lam E) :
    (x - y).fst = x.fst - y.fst := rfl
@[simp] private lemma snd_sub {lam : R} (x y : LambdaDiffSemidirect lam E) :
    (x - y).snd = x.snd - y.snd := rfl

private instance instAddCommGroupLambdaDiffSemidirect (lam : R) :
    AddCommGroup (LambdaDiffSemidirect lam E) where
  add_assoc x y z := LambdaDiffSemidirect.ext (add_assoc x.fst y.fst z.fst)
    (add_assoc x.snd y.snd z.snd)
  zero_add x := LambdaDiffSemidirect.ext (zero_add x.fst) (zero_add x.snd)
  add_zero x := LambdaDiffSemidirect.ext (add_zero x.fst) (add_zero x.snd)
  nsmul n x := n • x
  nsmul_zero x := LambdaDiffSemidirect.ext (zero_smul ℕ x.fst) (zero_smul ℕ x.snd)
  nsmul_succ n x := LambdaDiffSemidirect.ext (succ_nsmul x.fst n) (succ_nsmul x.snd n)
  zsmul n x := n • x
  zsmul_zero' x := LambdaDiffSemidirect.ext (zero_smul ℤ x.fst) (zero_smul ℤ x.snd)
  zsmul_succ' n x := LambdaDiffSemidirect.ext (SubNegMonoid.zsmul_succ' n x.fst)
    (SubNegMonoid.zsmul_succ' n x.snd)
  zsmul_neg' n x := LambdaDiffSemidirect.ext (SubNegMonoid.zsmul_neg' n x.fst)
    (SubNegMonoid.zsmul_neg' n x.snd)
  neg_add_cancel x := LambdaDiffSemidirect.ext (neg_add_cancel x.fst) (neg_add_cancel x.snd)
  add_comm x y := LambdaDiffSemidirect.ext (add_comm x.fst y.fst) (add_comm x.snd y.snd)
  sub_eq_add_neg x y := LambdaDiffSemidirect.ext (sub_eq_add_neg x.fst y.fst)
    (sub_eq_add_neg x.snd y.snd)

variable [CommRing R] [Algebra R E]

private instance (lam : R) : SMul R (LambdaDiffSemidirect lam E) :=
  ⟨fun r x ↦ ⟨r • x.fst, r • x.snd⟩⟩
private instance (lam : R) : Mul (LambdaDiffSemidirect lam E) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, x.snd * y.fst + x.fst * y.snd + lam • (x.snd * y.snd)⟩⟩

@[simp] private lemma fst_smul {lam : R} (r : R) (x : LambdaDiffSemidirect lam E) :
    (r • x).fst = r • x.fst := rfl
@[simp] private lemma snd_smul {lam : R} (r : R) (x : LambdaDiffSemidirect lam E) :
    (r • x).snd = r • x.snd := rfl
@[simp] private lemma fst_mul {lam : R} (x y : LambdaDiffSemidirect lam E) :
    (x * y).fst = x.fst * y.fst := rfl
@[simp] private lemma snd_mul {lam : R} (x y : LambdaDiffSemidirect lam E) :
    (x * y).snd = x.snd * y.fst + x.fst * y.snd + lam • (x.snd * y.snd) := rfl

private instance instRingLambdaDiffSemidirect (lam : R) :
    Ring (LambdaDiffSemidirect lam E) where
  left_distrib x y z := LambdaDiffSemidirect.ext (mul_add x.fst y.fst z.fst)
    (by simp only [snd_mul, fst_add, snd_add, mul_add, smul_add]; abel)
  right_distrib x y z := LambdaDiffSemidirect.ext (add_mul x.fst y.fst z.fst)
    (by simp only [snd_mul, fst_add, snd_add, add_mul, smul_add]; abel)
  zero_mul x := LambdaDiffSemidirect.ext (zero_mul x.fst) (by simp)
  mul_zero x := LambdaDiffSemidirect.ext (mul_zero x.fst) (by simp)
  mul_assoc x y z := LambdaDiffSemidirect.ext (mul_assoc x.fst y.fst z.fst) (by
    simp only [snd_mul, fst_mul, add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_assoc]
    abel)
  one_mul x := LambdaDiffSemidirect.ext (one_mul x.fst) (by simp)
  mul_one x := LambdaDiffSemidirect.ext (mul_one x.fst) (by simp)
  natCast_zero := LambdaDiffSemidirect.ext Nat.cast_zero rfl
  natCast_succ n := LambdaDiffSemidirect.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := LambdaDiffSemidirect.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := LambdaDiffSemidirect.ext (Int.cast_negSucc n) neg_zero.symm

private instance instModuleLambdaDiffSemidirect (lam : R) :
    Module R (LambdaDiffSemidirect lam E) where
  one_smul x := LambdaDiffSemidirect.ext (one_smul R x.fst) (one_smul R x.snd)
  mul_smul r s x := LambdaDiffSemidirect.ext (mul_smul r s x.fst) (mul_smul r s x.snd)
  smul_zero r := LambdaDiffSemidirect.ext (smul_zero r) (smul_zero r)
  smul_add r x y := LambdaDiffSemidirect.ext (smul_add r x.fst y.fst) (smul_add r x.snd y.snd)
  add_smul r s x := LambdaDiffSemidirect.ext (add_smul r s x.fst) (add_smul r s x.snd)
  zero_smul x := LambdaDiffSemidirect.ext (zero_smul R x.fst) (zero_smul R x.snd)

private instance instAlgebraLambdaDiffSemidirect (lam : R) :
    Algebra R (LambdaDiffSemidirect lam E) :=
  Algebra.ofModule
    (fun r x y ↦ LambdaDiffSemidirect.ext (smul_mul_assoc r x.fst y.fst)
      (by simp only [snd_mul, fst_smul, snd_smul, smul_mul_assoc, smul_add, smul_comm lam r]))
    (fun r x y ↦ LambdaDiffSemidirect.ext (mul_smul_comm r x.fst y.fst)
      (by simp only [snd_mul, fst_smul, snd_smul, mul_smul_comm, smul_add, smul_comm lam r]))

@[simp] private lemma fst_algebraMap (lam r : R) :
    (algebraMap R (LambdaDiffSemidirect lam E) r).fst = algebraMap R E r :=
  (Algebra.algebraMap_eq_smul_one r).symm
@[simp] private lemma snd_algebraMap (lam r : R) :
    (algebraMap R (LambdaDiffSemidirect lam E) r).snd = 0 := smul_zero r

private def fstSemidirectAlgHom (lam : R) : LambdaDiffSemidirect lam E →ₐ[R] E where
  toFun x := x.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := fst_algebraMap lam r

@[simp] private lemma fstSemidirectAlgHom_apply {lam : R} (x : LambdaDiffSemidirect lam E) :
    fstSemidirectAlgHom lam x = x.fst := rfl

private def sndSemidirectLinearMap (lam : R) : LambdaDiffSemidirect lam E →ₗ[R] E where
  toFun x := x.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private lemma sndSemidirectLinearMap_apply {lam : R} (x : LambdaDiffSemidirect lam E) :
    sndSemidirectLinearMap lam x = x.snd := rfl

end RingOps

end SemidirectConstruction

section EnvelopingDifferential

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

private def semidirectGenM (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hd : IsLambdaDiffOp lam d) : A →ₐ[R] LambdaDiffSemidirect lam B.PoissonEnveloping where
  toFun a := ⟨B.poissonEnvelopingM a, B.poissonEnvelopingM (d a)⟩
  map_one' := LambdaDiffSemidirect.ext (by simp) (by simp [hd.map_one])
  map_mul' a b := LambdaDiffSemidirect.ext (by simp) (by simp [hd.map_mul a b])
  map_zero' := LambdaDiffSemidirect.ext (by simp) (by simp)
  map_add' a b := LambdaDiffSemidirect.ext (by simp) (by simp)
  commutes' r := LambdaDiffSemidirect.ext (by simp) (by simp [hd.map_algebraMap r])

@[simp] private lemma fst_semidirectGenM (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hd : IsLambdaDiffOp lam d) (a : A) :
    (semidirectGenM lam B d hd a).fst = B.poissonEnvelopingM a := rfl
@[simp] private lemma snd_semidirectGenM (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hd : IsLambdaDiffOp lam d) (a : A) :
    (semidirectGenM lam B d hd a).snd = B.poissonEnvelopingM (d a) := rfl

private def semidirectGenH (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    A →ₗ[R] LambdaDiffSemidirect lam B.PoissonEnveloping where
  toFun a := ⟨B.poissonEnvelopingH a, B.poissonEnvelopingH (d a)⟩
  map_add' a b := LambdaDiffSemidirect.ext (by simp) (by simp)
  map_smul' r a := LambdaDiffSemidirect.ext (by simp) (by simp)

@[simp] private lemma fst_semidirectGenH (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (a : A) : (semidirectGenH lam B d a).fst = B.poissonEnvelopingH a := rfl
@[simp] private lemma snd_semidirectGenH (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (a : A) : (semidirectGenH lam B d a).snd = B.poissonEnvelopingH (d a) := rfl

private theorem isPoissonEnvelopingPair_semidirectGen (lam : R) (B : A →ₗ[R] A →ₗ[R] A)
    (d : A →ₗ[R] A) (hd : IsLambdaDiffOp lam d) (hB : IsLambdaDiffBracket lam B d) :
    B.IsPoissonEnvelopingPair (semidirectGenM lam B d hd) (semidirectGenH lam B d) := by
  have hB' := (isLambdaDiffBracket_iff lam B d).mp hB
  rw [LinearMap.isPoissonEnvelopingPair_iff]
  refine ⟨fun a b ↦ LambdaDiffSemidirect.ext (by simp) ?_,
    fun a b ↦ LambdaDiffSemidirect.ext (by simp) ?_,
    fun a b ↦ LambdaDiffSemidirect.ext (by simp) ?_⟩
  · simp only [snd_semidirectGenH, snd_sub, snd_mul, fst_semidirectGenH,
      hB' a b, map_add, map_smul, B.poissonEnvelopingH_bracket, smul_sub]
    abel
  · simp only [snd_semidirectGenM, snd_sub, snd_mul, fst_semidirectGenM,
      fst_semidirectGenH, snd_semidirectGenH, hB' a b, map_add, AlgHom.map_smul_of_tower,
      B.poissonEnvelopingM_bracket, smul_sub]
    abel
  · simp only [snd_semidirectGenH, snd_add, snd_mul, fst_semidirectGenM,
      snd_semidirectGenM, fst_semidirectGenH, hd.map_mul a b, map_add, map_smul,
      B.poissonEnvelopingH_mul, smul_add]
    abel

private def envelopingSemidirectLift (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hd : IsLambdaDiffOp lam d) (hB : IsLambdaDiffBracket lam B d) :
    B.PoissonEnveloping →ₐ[R] LambdaDiffSemidirect lam B.PoissonEnveloping :=
  B.poissonEnvelopingLift (semidirectGenM lam B d hd) (semidirectGenH lam B d)
    (isPoissonEnvelopingPair_semidirectGen lam B d hd hB)

private theorem fst_envelopingSemidirectLift (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hd : IsLambdaDiffOp lam d) (hB : IsLambdaDiffBracket lam B d) (u : B.PoissonEnveloping) :
    (envelopingSemidirectLift lam B d hd hB u).fst = u := by
  have hcomp :
      (fstSemidirectAlgHom lam).comp (envelopingSemidirectLift lam B d hd hB) =
        AlgHom.id R B.PoissonEnveloping :=
    LinearMap.poissonEnveloping_algHom_ext
      (fun a ↦ by simp [envelopingSemidirectLift])
      (fun a ↦ by simp [envelopingSemidirectLift])
  exact AlgHom.congr_fun hcomp u

/-- Canonical `λ`-differential operator `D` on `B.PoissonEnveloping` extending `d : A →ₗ[R] A` via
`D (M_a) = M_{d a}` and `D (H_a) = H_{d a}`, constructed under standard Lean axioms. -/
def envelopingLambdaDiff (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hd : IsLambdaDiffOp lam d) (hB : IsLambdaDiffBracket lam B d) :
    B.PoissonEnveloping →ₗ[R] B.PoissonEnveloping :=
  (sndSemidirectLinearMap lam).comp (envelopingSemidirectLift lam B d hd hB).toLinearMap

/-- Evaluation of `envelopingLambdaDiff` on multiplicative generators `M_a`. -/
@[simp, grind =]
theorem envelopingLambdaDiff_m (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hd : IsLambdaDiffOp lam d) (hB : IsLambdaDiffBracket lam B d) (a : A) :
    envelopingLambdaDiff lam B d hd hB (B.poissonEnvelopingM a) = B.poissonEnvelopingM (d a) := by
  simp [envelopingLambdaDiff, envelopingSemidirectLift]

/-- Evaluation of `envelopingLambdaDiff` on Hamiltonian generators `H_a`. -/
@[simp, grind =]
theorem envelopingLambdaDiff_h (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hd : IsLambdaDiffOp lam d) (hB : IsLambdaDiffBracket lam B d) (a : A) :
    envelopingLambdaDiff lam B d hd hB (B.poissonEnvelopingH a) = B.poissonEnvelopingH (d a) := by
  simp [envelopingLambdaDiff, envelopingSemidirectLift]

/-- The induced operator `envelopingLambdaDiff` makes `B.PoissonEnveloping` a `λ`-differential
`R`-algebra, proved under standard Lean axioms. -/
theorem envelopingLambdaDiff_isLambdaDiffOp (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hd : IsLambdaDiffOp lam d) (hB : IsLambdaDiffBracket lam B d) :
    IsLambdaDiffOp lam (envelopingLambdaDiff lam B d hd hB) := by
  rw [isLambdaDiffOp_iff]
  refine ⟨by simp [envelopingLambdaDiff], fun u v ↦ ?_⟩
  simp [envelopingLambdaDiff, fst_envelopingSemidirectLift]

@[simp, grind =]
theorem envelopingLambdaDiff_one (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hd : IsLambdaDiffOp lam d) (hB : IsLambdaDiffBracket lam B d) :
    envelopingLambdaDiff lam B d hd hB 1 = 0 :=
  (envelopingLambdaDiff_isLambdaDiffOp lam B d hd hB).map_one

/-- Uniqueness of the `λ`-differential operator on `B.PoissonEnveloping` extending `d` on `M` and
`H`, proved under standard Lean axioms. -/
theorem eq_envelopingLambdaDiff {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (hd : IsLambdaDiffOp lam d) (hB : IsLambdaDiffBracket lam B d)
    {D' : B.PoissonEnveloping →ₗ[R] B.PoissonEnveloping} (hD' : IsLambdaDiffOp lam D')
    (hm : ∀ a : A, D' (B.poissonEnvelopingM a) = B.poissonEnvelopingM (d a))
    (hh : ∀ a : A, D' (B.poissonEnvelopingH a) = B.poissonEnvelopingH (d a)) :
    D' = envelopingLambdaDiff lam B d hd hB := by
  have hD := envelopingLambdaDiff_isLambdaDiffOp lam B d hd hB
  refine LinearMap.ext <| B.poissonEnveloping_induction
    (fun r ↦ by rw [hD'.map_algebraMap, hD.map_algebraMap])
    (fun a ↦ by rw [hm a, envelopingLambdaDiff_m])
    (fun a ↦ by rw [hh a, envelopingLambdaDiff_h])
    (fun u v hu hv ↦ by rw [hD'.map_mul, hD.map_mul, hu, hv])
    (fun u v hu hv ↦ by rw [map_add, map_add, hu, hv])

/-- Existence and uniqueness of the `λ`-differential operator on `B.PoissonEnveloping` satisfying
`D (M_a) = M_{d a}` and `D (H_a) = H_{d a}`, proved under standard Lean axioms. -/
theorem existsUnique_envelopingLambdaDiff (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hd : IsLambdaDiffOp lam d) (hB : IsLambdaDiffBracket lam B d) :
    ∃! D : B.PoissonEnveloping →ₗ[R] B.PoissonEnveloping,
      IsLambdaDiffOp lam D ∧
        (∀ a : A, D (B.poissonEnvelopingM a) = B.poissonEnvelopingM (d a)) ∧
        (∀ a : A, D (B.poissonEnvelopingH a) = B.poissonEnvelopingH (d a)) :=
  ⟨envelopingLambdaDiff lam B d hd hB,
    ⟨envelopingLambdaDiff_isLambdaDiffOp lam B d hd hB,
      envelopingLambdaDiff_m lam B d hd hB, envelopingLambdaDiff_h lam B d hd hB⟩,
    fun _ ⟨hD', hm, hh⟩ ↦ eq_envelopingLambdaDiff hd hB hD' hm hh⟩

/-- Specialization of `existsUnique_envelopingLambdaDiff` to a `λ`-DP algebra `(A, B, d)`. -/
theorem IsLambdaDP.existsUnique_envelopingLambdaDiff {lam : R} {B : A →ₗ[R] A →ₗ[R] A}
    {d : A →ₗ[R] A} (hA : IsLambdaDP lam B d) :
    ∃! D : B.PoissonEnveloping →ₗ[R] B.PoissonEnveloping,
      IsLambdaDiffOp lam D ∧
        (∀ a : A, D (B.poissonEnvelopingM a) = B.poissonEnvelopingM (d a)) ∧
        (∀ a : A, D (B.poissonEnvelopingH a) = B.poissonEnvelopingH (d a)) :=
  Papers.arxiv_2411_03046.existsUnique_envelopingLambdaDiff lam B d
    ((isLambdaDP_iff lam B d).mp hA).2.1 ((isLambdaDP_iff lam B d).mp hA).2.2

/-- Canonical modified `λ`-differential operator `D` on `B.PoissonEnveloping` extending
`d : A →ₗ[R] A` via `D (M_a) = M_{d a}` and `D (H_a) = H_{d a}`, obtained by shifting the
unweighted enveloping derivation of `d + lam • id` by `-lam • id`. -/
def envelopingModLambdaDiff (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hd : IsModLambdaDiffOp lam d) (hB : IsModLambdaDiffBracket lam B d) :
    B.PoissonEnveloping →ₗ[R] B.PoissonEnveloping :=
  envelopingLambdaDiff (0 : R) B (d + lam • LinearMap.id)
    ((isModLambdaDiffOp_iff_add_smul_id lam d).mp hd)
    ((isModLambdaDiffBracket_iff_add_smul_id lam B d).mp hB) -
    lam • LinearMap.id

/-- Definitional unfolding of `envelopingModLambdaDiff`. -/
theorem envelopingModLambdaDiff_def (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hd : IsModLambdaDiffOp lam d) (hB : IsModLambdaDiffBracket lam B d) :
    envelopingModLambdaDiff lam B d hd hB =
      envelopingLambdaDiff (0 : R) B (d + lam • LinearMap.id)
        ((isModLambdaDiffOp_iff_add_smul_id lam d).mp hd)
        ((isModLambdaDiffBracket_iff_add_smul_id lam B d).mp hB) -
        lam • LinearMap.id := by rfl

/-- Shifting `envelopingModLambdaDiff` by `+ lam • id` recovers the unweighted enveloping
derivation of `d + lam • id`. -/
theorem envelopingModLambdaDiff_add_smul_id (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hd : IsModLambdaDiffOp lam d) (hB : IsModLambdaDiffBracket lam B d) :
    envelopingModLambdaDiff lam B d hd hB + lam • LinearMap.id =
      envelopingLambdaDiff (0 : R) B (d + lam • LinearMap.id)
        ((isModLambdaDiffOp_iff_add_smul_id lam d).mp hd)
        ((isModLambdaDiffBracket_iff_add_smul_id lam B d).mp hB) :=
  sub_add_cancel _ _

/-- The induced operator `envelopingModLambdaDiff` makes `B.PoissonEnveloping` a modified
`λ`-differential `R`-algebra, proved under standard Lean axioms. -/
theorem envelopingModLambdaDiff_isModLambdaDiffOp (lam : R) (B : A →ₗ[R] A →ₗ[R] A)
    (d : A →ₗ[R] A) (hd : IsModLambdaDiffOp lam d) (hB : IsModLambdaDiffBracket lam B d) :
    IsModLambdaDiffOp lam (envelopingModLambdaDiff lam B d hd hB) :=
  (envelopingLambdaDiff_isLambdaDiffOp (0 : R) B (d + lam • LinearMap.id) _
    _).sub_smul_id_isModLambdaDiffOp lam

/-- Evaluation of `envelopingModLambdaDiff` on multiplicative generators `M_a`. -/
@[simp, grind =]
theorem envelopingModLambdaDiff_m (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hd : IsModLambdaDiffOp lam d) (hB : IsModLambdaDiffBracket lam B d) (a : A) :
    envelopingModLambdaDiff lam B d hd hB (B.poissonEnvelopingM a) =
      B.poissonEnvelopingM (d a) := by
  rw [envelopingModLambdaDiff_def]
  simp

/-- Evaluation of `envelopingModLambdaDiff` on Hamiltonian generators `H_a`. -/
@[simp, grind =]
theorem envelopingModLambdaDiff_h (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hd : IsModLambdaDiffOp lam d) (hB : IsModLambdaDiffBracket lam B d) (a : A) :
    envelopingModLambdaDiff lam B d hd hB (B.poissonEnvelopingH a) =
      B.poissonEnvelopingH (d a) := by
  rw [envelopingModLambdaDiff_def]
  simp

/-- Uniqueness of the modified `λ`-differential operator on `B.PoissonEnveloping` extending `d` on
`M` and `H`, proved under standard Lean axioms. -/
theorem eq_envelopingModLambdaDiff {lam : R} {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A}
    (hd : IsModLambdaDiffOp lam d) (hB : IsModLambdaDiffBracket lam B d)
    {D' : B.PoissonEnveloping →ₗ[R] B.PoissonEnveloping} (hD' : IsModLambdaDiffOp lam D')
    (hm : ∀ a : A, D' (B.poissonEnvelopingM a) = B.poissonEnvelopingM (d a))
    (hh : ∀ a : A, D' (B.poissonEnvelopingH a) = B.poissonEnvelopingH (d a)) :
    D' = envelopingModLambdaDiff lam B d hd hB := by
  have hshift :
      D' + lam • LinearMap.id =
        envelopingLambdaDiff (0 : R) B (d + lam • LinearMap.id)
          ((isModLambdaDiffOp_iff_add_smul_id lam d).mp hd)
          ((isModLambdaDiffBracket_iff_add_smul_id lam B d).mp hB) :=
    eq_envelopingLambdaDiff _ _ ((isModLambdaDiffOp_iff_add_smul_id lam D').mp hD')
      (fun a ↦ by simp [hm a])
      (fun a ↦ by simp [hh a])
  rw [envelopingModLambdaDiff_def, ← hshift, add_sub_cancel_right]

/-- Existence and uniqueness of the modified `λ`-differential operator on `B.PoissonEnveloping`
satisfying `D (M_a) = M_{d a}` and `D (H_a) = H_{d a}`, proved under standard Lean axioms. -/
theorem existsUnique_envelopingModLambdaDiff (lam : R) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A)
    (hd : IsModLambdaDiffOp lam d) (hB : IsModLambdaDiffBracket lam B d) :
    ∃! D : B.PoissonEnveloping →ₗ[R] B.PoissonEnveloping,
      IsModLambdaDiffOp lam D ∧
        (∀ a : A, D (B.poissonEnvelopingM a) = B.poissonEnvelopingM (d a)) ∧
        (∀ a : A, D (B.poissonEnvelopingH a) = B.poissonEnvelopingH (d a)) :=
  ⟨envelopingModLambdaDiff lam B d hd hB,
    ⟨envelopingModLambdaDiff_isModLambdaDiffOp lam B d hd hB,
      envelopingModLambdaDiff_m lam B d hd hB, envelopingModLambdaDiff_h lam B d hd hB⟩,
    fun _ ⟨hD', hm, hh⟩ ↦ eq_envelopingModLambdaDiff hd hB hD' hm hh⟩

/-- Specialization of `existsUnique_envelopingModLambdaDiff` to a `λ`-mDP algebra `(A, B, d)`. -/
theorem IsModLambdaDP.existsUnique_envelopingModLambdaDiff {lam : R} {B : A →ₗ[R] A →ₗ[R] A}
    {d : A →ₗ[R] A} (hA : IsModLambdaDP lam B d) :
    ∃! D : B.PoissonEnveloping →ₗ[R] B.PoissonEnveloping,
      IsModLambdaDiffOp lam D ∧
        (∀ a : A, D (B.poissonEnvelopingM a) = B.poissonEnvelopingM (d a)) ∧
        (∀ a : A, D (B.poissonEnvelopingH a) = B.poissonEnvelopingH (d a)) :=
  Papers.arxiv_2411_03046.existsUnique_envelopingModLambdaDiff lam B d
    ((isModLambdaDP_iff lam B d).mp hA).2.1 ((isModLambdaDP_iff lam B d).mp hA).2.2

end EnvelopingDifferential

/-! ### 2. `P`-triples, canonical enveloping `P`-triple, and commutativity counterexample -/

section PTriples

variable {R A C : Type*} [CommRing R] [CommRing A] [Algebra R A] [Ring C] [Algebra R C]

/-- A `λ`-differential `P`-triple `(C, dC, f, g)` for `(A, BA, dA)` into an associative unital
`R`-algebra `C`: `dC` is a `λ`-differential operator on `C`, `f : A →ₐ[R] C` and `g : A →ₗ[R] C`
intertwine `dA` with `dC`, and `(f, g)` satisfies the commutator, module-derivation, and Leibniz
identities `BA.IsPoissonEnvelopingPair f g`. -/
def IsLambdaPTriple (lam : R) (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (dC : C →ₗ[R] C) (f : A →ₐ[R] C) (g : A →ₗ[R] C) : Prop :=
  IsLambdaDiffOp lam dC ∧
    IsLambdaDiffAlgHom dA dC f ∧
    (∀ a : A, g (dA a) = dC (g a)) ∧
    BA.IsPoissonEnvelopingPair f g

/-- Definitional unfolding of `IsLambdaPTriple`. -/
theorem isLambdaPTriple_def (lam : R) (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (dC : C →ₗ[R] C) (f : A →ₐ[R] C) (g : A →ₗ[R] C) :
    IsLambdaPTriple lam BA dA dC f g =
      (IsLambdaDiffOp lam dC ∧
        IsLambdaDiffAlgHom dA dC f ∧
        (∀ a : A, g (dA a) = dC (g a)) ∧
        BA.IsPoissonEnvelopingPair f g) := by rfl

/-- Characterization of `IsLambdaPTriple`. -/
@[simp, grind =]
theorem isLambdaPTriple_iff (lam : R) (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (dC : C →ₗ[R] C) (f : A →ₐ[R] C) (g : A →ₗ[R] C) :
    IsLambdaPTriple lam BA dA dC f g ↔
      IsLambdaDiffOp lam dC ∧
        IsLambdaDiffAlgHom dA dC f ∧
        (∀ a : A, g (dA a) = dC (g a)) ∧
        BA.IsPoissonEnvelopingPair f g := by rfl

/-- A modified `λ`-differential `P`-triple `(C, dC, f, g)` for `(A, BA, dA)` into an associative
unital `R`-algebra `C`. -/
def IsModLambdaPTriple (lam : R) (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (dC : C →ₗ[R] C) (f : A →ₐ[R] C) (g : A →ₗ[R] C) : Prop :=
  IsModLambdaDiffOp lam dC ∧
    IsLambdaDiffAlgHom dA dC f ∧
    (∀ a : A, g (dA a) = dC (g a)) ∧
    BA.IsPoissonEnvelopingPair f g

/-- Definitional unfolding of `IsModLambdaPTriple`. -/
theorem isModLambdaPTriple_def (lam : R) (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (dC : C →ₗ[R] C) (f : A →ₐ[R] C) (g : A →ₗ[R] C) :
    IsModLambdaPTriple lam BA dA dC f g =
      (IsModLambdaDiffOp lam dC ∧
        IsLambdaDiffAlgHom dA dC f ∧
        (∀ a : A, g (dA a) = dC (g a)) ∧
        BA.IsPoissonEnvelopingPair f g) := by rfl

/-- Characterization of `IsModLambdaPTriple`. -/
@[simp, grind =]
theorem isModLambdaPTriple_iff (lam : R) (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (dC : C →ₗ[R] C) (f : A →ₐ[R] C) (g : A →ₗ[R] C) :
    IsModLambdaPTriple lam BA dA dC f g ↔
      IsModLambdaDiffOp lam dC ∧
        IsLambdaDiffAlgHom dA dC f ∧
        (∀ a : A, g (dA a) = dC (g a)) ∧
        BA.IsPoissonEnvelopingPair f g := by rfl

/-- Shifting both `dA` and `dC` by `+ lam • id` identifies modified `λ`-differential `P`-triples
with unweighted (`0`-)differential `P`-triples, proved under standard Lean axioms. -/
theorem isModLambdaPTriple_iff_add_smul_id (lam : R) (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (dC : C →ₗ[R] C) (f : A →ₐ[R] C) (g : A →ₗ[R] C) :
    IsModLambdaPTriple lam BA dA dC f g ↔
      IsLambdaPTriple (0 : R) BA (dA + lam • LinearMap.id) (dC + lam • LinearMap.id) f g := by
  simp only [isModLambdaPTriple_iff, isLambdaPTriple_iff, isModLambdaDiffOp_iff_add_smul_id,
    isLambdaDiffAlgHom_iff, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_add, AlgHom.map_smul_of_tower, LinearMap.map_smul, add_left_inj]

/-- The universal enveloping algebra `BA.PoissonEnveloping` together with `envelopingLambdaDiff`,
`BA.poissonEnvelopingM`, and `BA.poissonEnvelopingH` forms a canonical `λ`-differential `P`-triple
of `(A, BA, dA)`, proved under standard Lean axioms. -/
theorem isLambdaPTriple_enveloping (lam : R) (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (hdA : IsLambdaDiffOp lam dA) (hBA : IsLambdaDiffBracket lam BA dA) :
    IsLambdaPTriple lam BA dA (envelopingLambdaDiff lam BA dA hdA hBA)
      BA.poissonEnvelopingM BA.poissonEnvelopingH :=
  ⟨envelopingLambdaDiff_isLambdaDiffOp lam BA dA hdA hBA,
    (isLambdaDiffAlgHom_iff _ _ _).mpr fun a ↦ (envelopingLambdaDiff_m lam BA dA hdA hBA a).symm,
    fun a ↦ (envelopingLambdaDiff_h lam BA dA hdA hBA a).symm,
    BA.isPoissonEnvelopingPair_canonical⟩

/-- The universal enveloping algebra `BA.PoissonEnveloping` together with `envelopingModLambdaDiff`,
`BA.poissonEnvelopingM`, and `BA.poissonEnvelopingH` forms a canonical modified `λ`-differential
`P`-triple of `(A, BA, dA)`, proved under standard Lean axioms. -/
theorem isModLambdaPTriple_enveloping (lam : R) (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (hdA : IsModLambdaDiffOp lam dA) (hBA : IsModLambdaDiffBracket lam BA dA) :
    IsModLambdaPTriple lam BA dA (envelopingModLambdaDiff lam BA dA hdA hBA)
      BA.poissonEnvelopingM BA.poissonEnvelopingH :=
  ⟨envelopingModLambdaDiff_isModLambdaDiffOp lam BA dA hdA hBA,
    (isLambdaDiffAlgHom_iff _ _ _).mpr fun a ↦
      (envelopingModLambdaDiff_m lam BA dA hdA hBA a).symm,
    fun a ↦ (envelopingModLambdaDiff_h lam BA dA hdA hBA a).symm,
    BA.isPoissonEnvelopingPair_canonical⟩

end PTriples

section CommutativityCounterexample

/-- Any `λ`-differential `P`-triple from `(MvPolynomial (Unit ⊕ Unit) K, darbouxBracket K Unit)`
into a *commutative* `K`-algebra `C` forces `1 = 0` in `C` (`Subsingleton C`), proved under
standard Lean axioms. -/
theorem subsingleton_of_comm_lambdaPTriple_darboux (K : Type*) [CommRing K]
    {C : Type*} [CommRing C] [Algebra K C] {lam : K}
    {dA : MvPolynomial (Unit ⊕ Unit) K →ₗ[K] MvPolynomial (Unit ⊕ Unit) K}
    {dC : C →ₗ[K] C} {f : MvPolynomial (Unit ⊕ Unit) K →ₐ[K] C}
    {g : MvPolynomial (Unit ⊕ Unit) K →ₗ[K] C}
    (hP : IsLambdaPTriple lam (MvPolynomial.darbouxBracket K Unit) dA dC f g) :
    Subsingleton C := by
  have hpair := ((isLambdaPTriple_iff _ _ _ _ _ _).mp hP).2.2.2
  have hrel := ((LinearMap.isPoissonEnvelopingPair_iff _ f g).mp hpair).2.1
    (MvPolynomial.X (Sum.inl ())) (MvPolynomial.X (Sum.inr ()))
  rw [MvPolynomial.darbouxBracket_X_inl_X_inr_self, map_one, mul_comm, sub_self] at hrel
  exact subsingleton_of_zero_eq_one hrel.symm

/-- Combined counterexample over any nontrivial commutative ring `K` (in particular any
characteristic-zero field): `(K[q, p], darbouxBracket, 0)` is a genuine `λ`-DP algebra whose
universal enveloping algebra is nontrivial and non-commutative, whereas imposing commutativity on
the target algebra collapses every `P`-triple to `Subsingleton`, proved under standard Lean
axioms. -/
theorem darboux_enveloping_noncomm_and_comm_ptriple_subsingleton (K : Type*) [CommRing K]
    [Nontrivial K] (lam : K) :
    let B := MvPolynomial.darbouxBracket K Unit
    IsLambdaDP lam B 0 ∧
      Nontrivial B.PoissonEnveloping ∧
      (∃ u v : B.PoissonEnveloping, u * v ≠ v * u) ∧
      ∀ (C : Type*) [CommRing C] [Algebra K C] (dC : C →ₗ[K] C)
        (f : MvPolynomial (Unit ⊕ Unit) K →ₐ[K] C)
        (g : MvPolynomial (Unit ⊕ Unit) K →ₗ[K] C),
        IsLambdaPTriple lam B 0 dC f g → Subsingleton C := by
  refine ⟨?_, LinearMap.nontrivial_poissonEnveloping_darbouxBracket K Unit,
    LinearMap.exists_mul_ne_mul_poissonEnveloping_darbouxBracket K Unit,
    fun C _ _ dC f g hP ↦ subsingleton_of_comm_lambdaPTriple_darboux K hP⟩
  rw [isLambdaDP_iff]
  exact ⟨MvPolynomial.isPoissonBracket_darbouxBracket K Unit, isLambdaDiffOp_zero lam,
    (isLambdaDiffBracket_iff lam _ 0).mpr fun _ _ ↦ by simp⟩

end CommutativityCounterexample

/-! ### 3. Universal bi-commuting lift of `P`-triples out of `B.PoissonEnveloping` -/

section UniversalBiCommuting

variable {R A C : Type*} [CommRing R] [CommRing A] [Algebra R A] [Ring C] [Algebra R C]

/-- Generator criterion for `IsLambdaDiffAlgHom` out of `B.PoissonEnveloping` in the
`λ`-differential case, proved under standard Lean axioms. -/
theorem isLambdaDiffAlgHom_of_enveloping {lam : R} {B : A →ₗ[R] A →ₗ[R] A}
    {D₁ : B.PoissonEnveloping →ₗ[R] B.PoissonEnveloping} {D₂ : C →ₗ[R] C}
    (hD₁ : IsLambdaDiffOp lam D₁) (hD₂ : IsLambdaDiffOp lam D₂)
    {φ : B.PoissonEnveloping →ₐ[R] C}
    (hm : ∀ a : A, φ (D₁ (B.poissonEnvelopingM a)) = D₂ (φ (B.poissonEnvelopingM a)))
    (hh : ∀ a : A, φ (D₁ (B.poissonEnvelopingH a)) = D₂ (φ (B.poissonEnvelopingH a))) :
    IsLambdaDiffAlgHom D₁ D₂ φ := by
  rw [isLambdaDiffAlgHom_iff]
  refine B.poissonEnveloping_induction
    (fun r ↦ by rw [hD₁.map_algebraMap, map_zero, AlgHom.commutes, hD₂.map_algebraMap])
    hm hh
    (fun u v hu hv ↦ by
      rw [hD₁.map_mul, map_add, map_add, map_mul, map_mul, AlgHom.map_smul_of_tower, map_mul,
        hu, hv, map_mul, hD₂.map_mul])
    (fun u v hu hv ↦ by rw [map_add, map_add, hu, hv, map_add, map_add])

/-- Generator criterion for `IsLambdaDiffAlgHom` out of `B.PoissonEnveloping` in the modified
`λ`-differential case, proved under standard Lean axioms. -/
theorem isModLambdaDiffAlgHom_of_enveloping {lam : R} {B : A →ₗ[R] A →ₗ[R] A}
    {D₁ : B.PoissonEnveloping →ₗ[R] B.PoissonEnveloping} {D₂ : C →ₗ[R] C}
    (hD₁ : IsModLambdaDiffOp lam D₁) (hD₂ : IsModLambdaDiffOp lam D₂)
    {φ : B.PoissonEnveloping →ₐ[R] C}
    (hm : ∀ a : A, φ (D₁ (B.poissonEnvelopingM a)) = D₂ (φ (B.poissonEnvelopingM a)))
    (hh : ∀ a : A, φ (D₁ (B.poissonEnvelopingH a)) = D₂ (φ (B.poissonEnvelopingH a))) :
    IsLambdaDiffAlgHom D₁ D₂ φ := by
  have hmain := isLambdaDiffAlgHom_of_enveloping
    ((isModLambdaDiffOp_iff_add_smul_id lam D₁).mp hD₁)
    ((isModLambdaDiffOp_iff_add_smul_id lam D₂).mp hD₂) (φ := φ)
    (fun a ↦ by simp [hm a])
    (fun a ↦ by simp [hh a])
  rw [isLambdaDiffAlgHom_iff] at hmain ⊢
  intro u
  have hu := hmain u
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
    AlgHom.map_smul_of_tower] at hu
  exact add_right_cancel hu

/-- Canonical `λ`-differential `R`-algebra homomorphism `BA.PoissonEnveloping →ₐ[R] C` induced by
a `λ`-differential `P`-triple `(C, dC, f, g)`. -/
def lambdaPTripleLift {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {dC : C →ₗ[R] C} {f : A →ₐ[R] C} {g : A →ₗ[R] C}
    (hP : IsLambdaPTriple lam BA dA dC f g) : BA.PoissonEnveloping →ₐ[R] C :=
  BA.poissonEnvelopingLift f g ((isLambdaPTriple_iff lam BA dA dC f g).mp hP).2.2.2

/-- Definitional unfolding of `lambdaPTripleLift`. -/
theorem lambdaPTripleLift_def {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {dC : C →ₗ[R] C} {f : A →ₐ[R] C} {g : A →ₗ[R] C}
    (hP : IsLambdaPTriple lam BA dA dC f g) :
    lambdaPTripleLift hP =
      BA.poissonEnvelopingLift f g ((isLambdaPTriple_iff lam BA dA dC f g).mp hP).2.2.2 := by rfl

@[simp, grind =]
theorem lambdaPTripleLift_m {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {dC : C →ₗ[R] C} {f : A →ₐ[R] C} {g : A →ₗ[R] C}
    (hP : IsLambdaPTriple lam BA dA dC f g) (a : A) :
    lambdaPTripleLift hP (BA.poissonEnvelopingM a) = f a :=
  BA.poissonEnvelopingLift_m f g _ a

@[simp, grind =]
theorem lambdaPTripleLift_h {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {dC : C →ₗ[R] C} {f : A →ₐ[R] C} {g : A →ₗ[R] C}
    (hP : IsLambdaPTriple lam BA dA dC f g) (a : A) :
    lambdaPTripleLift hP (BA.poissonEnvelopingH a) = g a :=
  BA.poissonEnvelopingLift_h f g _ a

/-- `lambdaPTripleLift hP` intertwines `envelopingLambdaDiff` with `dC`, proved under standard
Lean axioms. -/
theorem lambdaPTripleLift_isLambdaDiffAlgHom {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    (hdA : IsLambdaDiffOp lam dA) (hBA : IsLambdaDiffBracket lam BA dA)
    {dC : C →ₗ[R] C} {f : A →ₐ[R] C} {g : A →ₗ[R] C}
    (hP : IsLambdaPTriple lam BA dA dC f g) :
    IsLambdaDiffAlgHom (envelopingLambdaDiff lam BA dA hdA hBA) dC (lambdaPTripleLift hP) := by
  obtain ⟨hdC, hf, hg, _⟩ := (isLambdaPTriple_iff lam BA dA dC f g).mp hP
  exact isLambdaDiffAlgHom_of_enveloping
    (envelopingLambdaDiff_isLambdaDiffOp lam BA dA hdA hBA) hdC
    (fun a ↦ by simp [(isLambdaDiffAlgHom_iff dA dC f).mp hf a])
    (fun a ↦ by simp [hg a])

/-- Universal property of `BA.PoissonEnveloping` for `λ`-differential `P`-triples: for every
`P`-triple `(C, dC, f, g)` of `(A, BA, dA)`, there exists a unique `λ`-differential algebra
homomorphism `φ : BA.PoissonEnveloping →ₐ[R] C` such that `φ ∘ M = f` and `φ ∘ H = g`, proved
under standard Lean axioms. -/
theorem existsUnique_lambdaPTriple_hom {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    (hdA : IsLambdaDiffOp lam dA) (hBA : IsLambdaDiffBracket lam BA dA)
    {dC : C →ₗ[R] C} {f : A →ₐ[R] C} {g : A →ₗ[R] C}
    (hP : IsLambdaPTriple lam BA dA dC f g) :
    ∃! φ : BA.PoissonEnveloping →ₐ[R] C,
      IsLambdaDiffAlgHom (envelopingLambdaDiff lam BA dA hdA hBA) dC φ ∧
        φ.comp BA.poissonEnvelopingM = f ∧
        φ.toLinearMap.comp BA.poissonEnvelopingH = g := by
  refine ⟨lambdaPTripleLift hP,
    ⟨lambdaPTripleLift_isLambdaDiffAlgHom hdA hBA hP,
      BA.poissonEnvelopingLift_comp_m f g _,
      BA.poissonEnvelopingLift_comp_h f g _⟩, ?_⟩
  rintro φ ⟨_, hφm, hφh⟩
  exact LinearMap.poissonEnveloping_algHom_ext
    (fun a ↦ by simpa using AlgHom.congr_fun hφm a)
    (fun a ↦ by simpa using LinearMap.congr_fun hφh a)

/-- Canonical modified `λ`-differential `R`-algebra homomorphism `BA.PoissonEnveloping →ₐ[R] C`
induced by a modified `λ`-differential `P`-triple `(C, dC, f, g)`. -/
def modLambdaPTripleLift {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {dC : C →ₗ[R] C} {f : A →ₐ[R] C} {g : A →ₗ[R] C}
    (hP : IsModLambdaPTriple lam BA dA dC f g) : BA.PoissonEnveloping →ₐ[R] C :=
  BA.poissonEnvelopingLift f g ((isModLambdaPTriple_iff lam BA dA dC f g).mp hP).2.2.2

/-- Definitional unfolding of `modLambdaPTripleLift`. -/
theorem modLambdaPTripleLift_def {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {dC : C →ₗ[R] C} {f : A →ₐ[R] C} {g : A →ₗ[R] C}
    (hP : IsModLambdaPTriple lam BA dA dC f g) :
    modLambdaPTripleLift hP =
      BA.poissonEnvelopingLift f g
        ((isModLambdaPTriple_iff lam BA dA dC f g).mp hP).2.2.2 := by rfl

@[simp, grind =]
theorem modLambdaPTripleLift_m {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {dC : C →ₗ[R] C} {f : A →ₐ[R] C} {g : A →ₗ[R] C}
    (hP : IsModLambdaPTriple lam BA dA dC f g) (a : A) :
    modLambdaPTripleLift hP (BA.poissonEnvelopingM a) = f a :=
  BA.poissonEnvelopingLift_m f g _ a

@[simp, grind =]
theorem modLambdaPTripleLift_h {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    {dC : C →ₗ[R] C} {f : A →ₐ[R] C} {g : A →ₗ[R] C}
    (hP : IsModLambdaPTriple lam BA dA dC f g) (a : A) :
    modLambdaPTripleLift hP (BA.poissonEnvelopingH a) = g a :=
  BA.poissonEnvelopingLift_h f g _ a

/-- `modLambdaPTripleLift hP` intertwines `envelopingModLambdaDiff` with `dC`, proved under
standard Lean axioms. -/
theorem modLambdaPTripleLift_isLambdaDiffAlgHom {lam : R} {BA : A →ₗ[R] A →ₗ[R] A}
    {dA : A →ₗ[R] A} (hdA : IsModLambdaDiffOp lam dA) (hBA : IsModLambdaDiffBracket lam BA dA)
    {dC : C →ₗ[R] C} {f : A →ₐ[R] C} {g : A →ₗ[R] C}
    (hP : IsModLambdaPTriple lam BA dA dC f g) :
    IsLambdaDiffAlgHom (envelopingModLambdaDiff lam BA dA hdA hBA) dC
      (modLambdaPTripleLift hP) := by
  obtain ⟨hdC, hf, hg, _⟩ := (isModLambdaPTriple_iff lam BA dA dC f g).mp hP
  exact isModLambdaDiffAlgHom_of_enveloping
    (envelopingModLambdaDiff_isModLambdaDiffOp lam BA dA hdA hBA) hdC
    (fun a ↦ by simp [(isLambdaDiffAlgHom_iff dA dC f).mp hf a])
    (fun a ↦ by simp [hg a])

/-- Universal property of `BA.PoissonEnveloping` for modified `λ`-differential `P`-triples: for
every modified `P`-triple `(C, dC, f, g)` of `(A, BA, dA)`, there exists a unique modified
`λ`-differential algebra homomorphism `φ : BA.PoissonEnveloping →ₐ[R] C` such that `φ ∘ M = f` and
`φ ∘ H = g`, proved under standard Lean axioms. -/
theorem existsUnique_modLambdaPTriple_hom {lam : R} {BA : A →ₗ[R] A →ₗ[R] A} {dA : A →ₗ[R] A}
    (hdA : IsModLambdaDiffOp lam dA) (hBA : IsModLambdaDiffBracket lam BA dA)
    {dC : C →ₗ[R] C} {f : A →ₐ[R] C} {g : A →ₗ[R] C}
    (hP : IsModLambdaPTriple lam BA dA dC f g) :
    ∃! φ : BA.PoissonEnveloping →ₐ[R] C,
      IsLambdaDiffAlgHom (envelopingModLambdaDiff lam BA dA hdA hBA) dC φ ∧
        φ.comp BA.poissonEnvelopingM = f ∧
        φ.toLinearMap.comp BA.poissonEnvelopingH = g := by
  refine ⟨modLambdaPTripleLift hP,
    ⟨modLambdaPTripleLift_isLambdaDiffAlgHom hdA hBA hP,
      BA.poissonEnvelopingLift_comp_m f g _,
      BA.poissonEnvelopingLift_comp_h f g _⟩, ?_⟩
  rintro φ ⟨_, hφm, hφh⟩
  exact LinearMap.poissonEnveloping_algHom_ext
    (fun a ↦ by simpa using AlgHom.congr_fun hφm a)
    (fun a ↦ by simpa using LinearMap.congr_fun hφh a)

end UniversalBiCommuting

end Papers.arxiv_2411_03046
