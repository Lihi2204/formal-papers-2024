module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schenzel, "A note on Deligne's
   formula", arXiv:2406.18185, https://arxiv.org/abs/2406.18185, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107754. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Papers.arxiv_2406_18185.Homomorphisms
public import Papers.arxiv_2406_18185.MainTheorem

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The Associated Sheaf and Sections over Open Complements

This module formalizes Section 5 ( and ) of Peter Schenzel,
*A note on Deligne's formula* (`arXiv:2406.18185`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_18185.openComplement`,
  `Papers.arxiv_2406_18185.mem_openComplement_iff`,
  `Papers.arxiv_2406_18185.basicOpen_le_openComplement_iff`,
  `Papers.arxiv_2406_18185.openComplement_span_range_eq_iSup`,
  `Papers.arxiv_2406_18185.basicOpen_le_iff_mem_radical`,
  `Papers.arxiv_2406_18185.locEquivOfRadicalEq`,
  `Papers.arxiv_2406_18185.locEquivQuotPowerTorsion`: the Zariski open complement
  `U = Spec R \ V(J)`, its cover by principal open sets `D(x_i)`, and canonical equivalences of
  localizations under equal radicals and modulo `J`-power torsion.
* `Papers.arxiv_2406_18185.app1_basis_locality`,
  `Papers.arxiv_2406_18185.app1_basis_gluing`: the repaired basis sheaf axioms (locality and
  unique gluing) for the presheaf `D(y) ↦ M_y` on any finite principal open cover
  `D(y) = ⋃_{i : Fin m} D(y_i)`.
* `Papers.arxiv_2406_18185.app1_literal_condition1_counterexample`,
  `Papers.arxiv_2406_18185.app1_literal_condition2_counterexample`: explicit counterexamples in
  `MvPolynomial (Fin 2) ℚ` showing that the literal conditions `(1)` and `(2)` stated in
   fail for the non-principal open complement `Spec ℚ[X, Y] \ {(X, Y)}`.
* `Papers.arxiv_2406_18185.tildeBasicOpenEquivLocalized`,
  `Papers.arxiv_2406_18185.tildeBasicOpenEquivLocalized_locInvTransition`,
  `Papers.arxiv_2406_18185.globalCechZeroEquivTilde`,
  `Papers.arxiv_2406_18185.globalCechZeroEquivTilde_toGlobalCechZero`,
  `Papers.arxiv_2406_18185.globalCechZeroEquivTilde_natural`,
  `Papers.arxiv_2406_18185.locInvLimEquivTilde`: canonical `R`-linear isomorphisms
  `\check{D}^0_x(M) ≃ₗ[R] \tilde{M}(U)` and `\varprojlim_{y ∈ J} M_y ≃ₗ[R] \tilde{M}(U)` on
  Mathlib's canonical associated sheaf `AlgebraicGeometry.tilde`.

## Source correspondence

In `arx-del.tex` (`arXiv:2406.18185`), Section 5 (lines 546–607):
* Open complement `U = Spec R \ V(J)` and basic open cover `{D(x_i)}`: `openComplement`,
  `mem_openComplement_iff`, `basicOpen_le_openComplement_iff`,
  `openComplement_span_range_eq_iSup`, `basicOpen_le_iff_mem_radical`.
* Definition/Observation  (lines 555–588): `locEquivOfRadicalEq`,
  `locEquivQuotPowerTorsion`, repaired basis sheaf axioms `app1_basis_locality` and
  `app1_basis_gluing`, and verified counterexamples to the literal conditions `(1)` and `(2)` in
  `app1_literal_condition1_counterexample` and `app1_literal_condition2_counterexample`.
* Corollary  (lines 595–606): `tildeBasicOpenEquivLocalized`,
  `globalCechZeroEquivTilde`, `globalCechZeroEquivTilde_toGlobalCechZero`,
  `globalCechZeroEquivTilde_natural`, `locInvLimEquivTilde`.

## Formalization Notes

In `arXiv:2406.18185`, Section 5, Definition/Observation  (lines 571–587):
* Literal condition `(1)` assumes an arbitrary `x ∈ J` maps to every `M_{x_i}` (also mistyped
  `R_{x_i}`) and concludes `m = 0` in `M`; however, `D(x_i) ⊆ D(x)` can fail for `x ∈ J`, and
  `m = 0` fails before passing to `M ⧸ J.powerTorsion M` (`app1_literal_condition1_counterexample`).
* Literal condition `(2)` claims compatible sections `(m_i / x_i^n)` glue to a single `m / y ∈ M_y`
  with `y ∈ J` mapping to all `M_{x_i}`, which fails whenever `U = Spec R \ V(J)` is not a
  principal open set (`app1_literal_condition2_counterexample`).
* Both conditions hold on principal open covers `D(y) = ⋃_{i : Fin m} D(y_i)` (repaired in
  `app1_basis_locality` and `app1_basis_gluing`), and Corollary  holds verbatim
  (`globalCechZeroEquivTilde`).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_18185

open CategoryTheory Opposite TopologicalSpace

universe u v w

/-! ### Private Helpers -/

section PrivateHelpers

variable {R : Type u} [CommRing R]

private theorem exists_pow_eq_mul_of_mem_rad {x y : R}
    (h : x ∈ (Ideal.span ({y} : Set R)).radical) : ∃ (d : ℕ) (r : R), x ^ d = y * r := by
  rcases h with ⟨d, hd⟩
  rcases Ideal.mem_span_singleton.mp hd with ⟨r, hr⟩
  exact ⟨d, r, hr⟩

private theorem smul_pow_mk_pow (a : R) (M : Type v) [AddCommGroup M] [Module R M]
    (m : M) (n : ℕ) :
    a ^ n • LocalizedModule.mk m (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) =
      LocalizedModule.mk m 1 := by
  rw [LocalizedModule.smul'_mk]
  exact LocalizedModule.mk_cancel (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) m

private theorem isUnit_algebraMap_of_mem_rad {x y : R}
    (h : x ∈ (Ideal.span ({y} : Set R)).radical) (M : Type v) [AddCommGroup M] [Module R M]
    (s : Submonoid.powers y) :
    IsUnit (algebraMap R (Module.End R (LocalizedModule (.powers x) M)) s.1) := by
  rcases s with ⟨_, n, rfl⟩
  obtain ⟨d, r, hdr⟩ := exists_pow_eq_mul_of_mem_rad h
  have hunit : IsUnit (algebraMap R (Module.End R (LocalizedModule (.powers x) M))
      (x ^ (d * n))) :=
    (localizedModuleIsLocalizedModule (.powers x) (M := M)).map_units
      (⟨x ^ (d * n), d * n, rfl⟩ : Submonoid.powers x)
  rw [show x ^ (d * n) = y ^ n * r ^ n by rw [pow_mul, hdr, mul_pow], map_mul] at hunit
  have hcomm : Commute (algebraMap R (Module.End R (LocalizedModule (.powers x) M)) (y ^ n))
      (algebraMap R (Module.End R (LocalizedModule (.powers x) M)) (r ^ n)) := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm (y ^ n)]
  exact (hcomm.isUnit_mul_iff.mp hunit).1

private theorem locMulLeft_eq_locInvTrans (a b : R) (M : Type v) [AddCommGroup M] [Module R M]
    (h : a * b ∈ (Ideal.span ({a} : Set R)).radical) :
    locMulLeft a b M = locInvTransition h M := by
  ext z
  induction z using LocalizedModule.induction_on with
  | h m s =>
    rcases s with ⟨_, n, rfl⟩
    rw [locMulLeft_mk_pow, locInvTransition_mk_pow (pow_one (a * b)) h M m n]; simp only [one_mul]

private theorem locMulRight_eq_locInvTrans (a b : R) (M : Type v) [AddCommGroup M] [Module R M]
    (h : a * b ∈ (Ideal.span ({b} : Set R)).radical) :
    locMulRight a b M = locInvTransition h M := by
  ext z
  induction z using LocalizedModule.induction_on with
  | h m s =>
    rcases s with ⟨_, n, rfl⟩
    rw [locMulRight_mk_pow, locInvTransition_mk_pow (by rw [pow_one, mul_comm]) h M m n]
    simp only [one_mul]

private theorem mem_radical_of_basicOpen_eq_iSup {m : ℕ} {y : R} {y_ : Fin m → R}
    (hcov : PrimeSpectrum.basicOpen y = ⨆ i : Fin m, PrimeSpectrum.basicOpen (y_ i)) (i : Fin m) :
    y_ i ∈ (Ideal.span ({y} : Set R)).radical :=
  (PrimeSpectrum.basicOpen_le_basicOpen_iff (y_ i) y).mp
    (le_of_le_of_eq (le_iSup (fun j : Fin m ↦ PrimeSpectrum.basicOpen (y_ j)) i) hcov.symm)

private theorem mem_radical_span_range_of_basicOpen_eq_iSup {m : ℕ} {y : R} {y_ : Fin m → R}
    (hcov : PrimeSpectrum.basicOpen y = ⨆ i : Fin m, PrimeSpectrum.basicOpen (y_ i)) :
    y ∈ (Ideal.span (Set.range y_)).radical := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨hJP, hP⟩
  by_contra hyP
  have hmem : (⟨P, hP⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.basicOpen y := hyP
  rw [hcov] at hmem
  rcases Opens.mem_iSup.mp hmem with ⟨i, hi⟩
  exact hi (hJP (Ideal.subset_span (Set.mem_range_self i)))

end PrivateHelpers

/-! ### Open Complement `U = Spec R \ V(J)`, Basic Open Covers, and Localizations -/

section OpenComplement

variable {R : Type u} [CommRing R]

/-- The Zariski open complement `U = Spec R \ V(J)` of the closed locus `V(J)`. -/
def openComplement (J : Ideal R) : Opens (PrimeSpectrum R) :=
  ⟨(PrimeSpectrum.zeroLocus (J : Set R))ᶜ, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

/-- Definitional expansion of `openComplement`. -/
theorem openComplement_def (J : Ideal R) :
    openComplement J =
      ⟨(PrimeSpectrum.zeroLocus (J : Set R))ᶜ, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩ :=
  by rfl

/-- A prime ideal lies in `Spec R \ V(J)` if and only if it does not contain `J`. -/
@[simp]
theorem mem_openComplement_iff (J : Ideal R) (p : PrimeSpectrum R) :
    p ∈ openComplement J ↔ ¬ (J ≤ p.asIdeal) := by
  change p ∈ (PrimeSpectrum.zeroLocus (J : Set R))ᶜ ↔ ¬ (J ≤ p.asIdeal)
  simp only [Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus]; rfl

/-- A principal open set `D(x)` is contained in `Spec R \ V(J)` if and only if `x ∈ Rad(J)`. -/
theorem basicOpen_le_openComplement_iff (J : Ideal R) (x : R) :
    PrimeSpectrum.basicOpen x ≤ openComplement J ↔ x ∈ J.radical := by
  constructor
  · intro h
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hJP, hP⟩
    by_contra hxP
    exact (mem_openComplement_iff J ⟨P, hP⟩).mp (h hxP) hJP
  · intro hx p hp
    rw [mem_openComplement_iff]
    intro hJp
    rcases hx with ⟨n, hxn⟩
    exact hp (p.isPrime.mem_of_pow_mem n (hJp hxn))

/-- Every generator `x ∈ J` has its principal open set `D(x)` contained in `Spec R \ V(J)`. -/
theorem basicOpen_le_openComplement_of_mem {J : Ideal R} {x : R} (hx : x ∈ J) :
    PrimeSpectrum.basicOpen x ≤ openComplement J :=
  (basicOpen_le_openComplement_iff J x).mpr (Ideal.le_radical hx)

/-- The open complement of `V(x_1, ..., x_k)` is the union of the principal open sets `D(x_i)`. -/
theorem openComplement_span_range_eq_iSup {k : ℕ} (x : Fin k → R) :
    openComplement (Ideal.span (Set.range x)) = ⨆ i : Fin k, PrimeSpectrum.basicOpen (x i) := by
  ext p
  simp only [mem_openComplement_iff, Opens.mem_iSup, PrimeSpectrum.mem_basicOpen,
    Ideal.span_le, Set.range_subset_iff, SetLike.mem_coe, not_forall]

/-- Containment of principal open sets `D(x) ≤ D(y)` is equivalent to `x ∈ Rad(yR)`. -/
theorem basicOpen_le_iff_mem_radical (x y : R) :
    PrimeSpectrum.basicOpen x ≤ PrimeSpectrum.basicOpen y ↔
      x ∈ (Ideal.span ({y} : Set R)).radical :=
  PrimeSpectrum.basicOpen_le_basicOpen_iff x y

/-- Equality of principal open sets `D(x) = D(y)` is equivalent to `Rad(xR) = Rad(yR)`. -/
theorem basicOpen_eq_iff_radical_eq (x y : R) :
    PrimeSpectrum.basicOpen x = PrimeSpectrum.basicOpen y ↔
      (Ideal.span ({x} : Set R)).radical = (Ideal.span ({y} : Set R)).radical := by
  rw [le_antisymm_iff, basicOpen_le_iff_mem_radical, basicOpen_le_iff_mem_radical,
    le_antisymm_iff, Ideal.radical_le_radical_iff, Ideal.radical_le_radical_iff,
    Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]

/-- Canonical `R`-linear isomorphism `M_x ≃ₗ[R] M_y` whenever `Rad(xR) = Rad(yR)`. -/
def locEquivOfRadicalEq {x y : R}
    (h : (Ideal.span ({x} : Set R)).radical = (Ideal.span ({y} : Set R)).radical)
    (M : Type v) [AddCommGroup M] [Module R M] :
    LocalizedModule (.powers x) M ≃ₗ[R] LocalizedModule (.powers y) M :=
  have hxy : x ∈ (Ideal.span ({y} : Set R)).radical :=
    h ▸ Ideal.le_radical (Ideal.mem_span_singleton_self x)
  have hyx : y ∈ (Ideal.span ({x} : Set R)).radical :=
    h.symm ▸ Ideal.le_radical (Ideal.mem_span_singleton_self y)
  LinearEquiv.ofLinearMap (locInvTransition hyx M) (locInvTransition hxy M)
    (by rw [locInvTransition_comp, locInvTransition_refl])
    (by rw [locInvTransition_comp, locInvTransition_refl])

/-- Evaluation of `locEquivOfRadicalEq` equals `locInvTransition`. -/
@[simp]
theorem locEquivOfRadicalEq_apply {x y : R}
    (h : (Ideal.span ({x} : Set R)).radical = (Ideal.span ({y} : Set R)).radical)
    (M : Type v) [AddCommGroup M] [Module R M] (z : LocalizedModule (.powers x) M) :
    locEquivOfRadicalEq h M z =
      locInvTransition (h.symm ▸ Ideal.le_radical (Ideal.mem_span_singleton_self y)) M z := by
  rfl

/-- Evaluation of the inverse of `locEquivOfRadicalEq` equals `locInvTransition`. -/
@[simp]
theorem locEquivOfRadicalEq_symm_apply {x y : R}
    (h : (Ideal.span ({x} : Set R)).radical = (Ideal.span ({y} : Set R)).radical)
    (M : Type v) [AddCommGroup M] [Module R M] (z : LocalizedModule (.powers y) M) :
    (locEquivOfRadicalEq h M).symm z =
      locInvTransition (h ▸ Ideal.le_radical (Ideal.mem_span_singleton_self x)) M z := by
  rfl

/-- For `x ∈ J`, localization at `x` is unaffected by passing from `M` to `M ⧸ J.powerTorsion M`. -/
def locEquivQuotPowerTorsion {J : Ideal R} {x : R} (hx : x ∈ J)
    (M : Type v) [AddCommGroup M] [Module R M] :
    LocalizedModule (.powers x) M ≃ₗ[R]
      LocalizedModule (.powers x) (M ⧸ J.powerTorsion M) :=
  LinearEquiv.ofBijective
    ((LocalizedModule.map (.powers x) (J.powerTorsion M).mkQ).restrictScalars R)
    ⟨by
        rw [injective_iff_map_eq_zero]
        intro z hz
        induction z using LocalizedModule.induction_on with
        | h m s =>
          simp only [LinearMap.coe_restrictScalars, LocalizedModule.map_mk] at hz
          rw [← LocalizedModule.zero_mk (1 : Submonoid.powers x), LocalizedModule.mk_eq] at hz
          rcases hz with ⟨u, hu⟩
          simp only [Submonoid.smul_def, one_smul, smul_zero, Submodule.mkQ_apply] at hu
          have hmem : u.1 • m ∈ J.powerTorsion M := by
            rw [← Submodule.Quotient.mk_eq_zero]; simpa [Submodule.Quotient.mk_smul] using hu
          rcases (Ideal.mem_powerTorsion_iff).mp hmem with ⟨n, hn⟩
          rw [← LocalizedModule.zero_mk (1 : Submonoid.powers x), LocalizedModule.mk_eq]
          refine ⟨⟨x ^ n, n, rfl⟩ * u, ?_⟩
          simpa only [Submonoid.smul_def, one_smul, smul_zero, mul_smul] using
            hn (x ^ n) (Ideal.pow_mem_pow hx n),
      by
        intro z
        induction z using LocalizedModule.induction_on with
        | h q s =>
          obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          exact ⟨LocalizedModule.mk m s, by simp [LocalizedModule.map_mk]⟩⟩

/-- Evaluation of `locEquivQuotPowerTorsion` on fractions `m / s`. -/
@[simp]
theorem locEquivQuotPowerTorsion_apply_mk {J : Ideal R} {x : R} (hx : x ∈ J)
    (M : Type v) [AddCommGroup M] [Module R M] (m : M) (s : Submonoid.powers x) :
    locEquivQuotPowerTorsion hx M (LocalizedModule.mk m s) =
      LocalizedModule.mk (Submodule.Quotient.mk m) s := by
  change (LocalizedModule.map (.powers x) (J.powerTorsion M).mkQ) (LocalizedModule.mk m s) = _
  rw [LocalizedModule.map_mk, Submodule.mkQ_apply]

/-- Evaluation of the inverse of `locEquivQuotPowerTorsion` on fractions `[m] / s`. -/
@[simp]
theorem locEquivQuotPowerTorsion_symm_apply_mk {J : Ideal R} {x : R} (hx : x ∈ J)
    (M : Type v) [AddCommGroup M] [Module R M] (m : M) (s : Submonoid.powers x) :
    (locEquivQuotPowerTorsion hx M).symm (LocalizedModule.mk (Submodule.Quotient.mk m) s) =
      LocalizedModule.mk m s := by
  apply (locEquivQuotPowerTorsion hx M).injective; simp

end OpenComplement

/-! ### Repaired Basis Sheaf Axioms for  -/

section RepairedBasisSheaf

variable {R : Type u} [CommRing R]

private theorem mem_radical_span_pow_of_basicOpen_eq_iSup {m : ℕ} {y : R} {y_ : Fin m → R}
    (hcov : PrimeSpectrum.basicOpen y = ⨆ i : Fin m, PrimeSpectrum.basicOpen (y_ i)) (N : ℕ) :
    y ∈ (Ideal.span (Set.range (fun i : Fin m ↦ y_ i ^ N))).radical := by
  have hsub : Ideal.span (Set.range y_) ≤
      (Ideal.span (Set.range (fun i : Fin m ↦ y_ i ^ N))).radical := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨N, Ideal.subset_span ⟨i, rfl⟩⟩
  exact Ideal.radical_le_radical_iff.mpr hsub (mem_radical_span_range_of_basicOpen_eq_iSup hcov)

/-- Basis locality axiom: on any finite principal open cover `D(y) = ⋃_{i : Fin m} D(y_i)`, a
section in `M_y` restricting to `0` in every `M_{y_i}` is itself `0`. -/
theorem app1_basis_locality {m : ℕ} {y : R} {y_ : Fin m → R}
    (hcov : PrimeSpectrum.basicOpen y = ⨆ i : Fin m, PrimeSpectrum.basicOpen (y_ i))
    (M : Type v) [AddCommGroup M] [Module R M] (s : LocalizedModule (.powers y) M)
    (hs : ∀ i : Fin m,
      locInvTransition ((basicOpen_le_iff_mem_radical (y_ i) y).mp
        (le_of_le_of_eq (le_iSup (fun j : Fin m ↦ PrimeSpectrum.basicOpen (y_ j)) i) hcov.symm))
        M s = 0) :
    s = 0 := by
  induction s using LocalizedModule.induction_on with
  | h a t =>
    rcases t with ⟨_, n, rfl⟩
    have hkill : ∀ i : Fin m, ∃ c : ℕ, y_ i ^ c • a = 0 := by
      intro i
      have hi := mem_radical_of_basicOpen_eq_iSup hcov i
      have hzero : LocalizedModule.mk a (1 : Submonoid.powers (y_ i)) = 0 := by
        rw [← locInvTransition_mk_one hi M a, ← smul_pow_mk_pow y M a n, map_smul, hs i, smul_zero]
      rw [← LocalizedModule.zero_mk (1 : Submonoid.powers (y_ i)), LocalizedModule.mk_eq] at hzero
      rcases hzero with ⟨⟨_, c, rfl⟩, hc⟩
      exact ⟨c, by simpa only [Submonoid.smul_def, one_smul, smul_zero] using hc⟩
    choose ci hci using hkill
    let c : ℕ := Finset.univ.sup ci
    have hc : ∀ i : Fin m, y_ i ^ c • a = 0 := fun i ↦ by
      have hle : ci i ≤ c := Finset.le_sup (Finset.mem_univ i)
      rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hci i, smul_zero]
    rcases mem_radical_span_pow_of_basicOpen_eq_iSup hcov c with ⟨d, hd⟩
    obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp hd
    have hya : y ^ d • a = 0 := by
      rw [← hr, Finset.sum_smul]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [mul_smul, hc i, smul_zero]
    rw [← LocalizedModule.zero_mk (1 : Submonoid.powers y), LocalizedModule.mk_eq]
    exact ⟨⟨y ^ d, d, rfl⟩, by simpa only [Submonoid.smul_def, one_smul, smul_zero] using hya⟩

/-- Basis gluing axiom: on any finite principal open cover `D(y) = ⋃_{i : Fin m} D(y_i)`,
overlap-compatible sections in `M_{y_i}` glue to a unique section in `M_y`. -/
theorem app1_basis_gluing {m : ℕ} {y : R} {y_ : Fin m → R}
    (hcov : PrimeSpectrum.basicOpen y = ⨆ i : Fin m, PrimeSpectrum.basicOpen (y_ i))
    (M : Type v) [AddCommGroup M] [Module R M]
    (s : ∀ i : Fin m, LocalizedModule (.powers (y_ i)) M)
    (hcompat : ∀ i j : Fin m,
      locMulLeft (y_ i) (y_ j) M (s i) = locMulRight (y_ i) (y_ j) M (s j)) :
    ∃! t : LocalizedModule (.powers y) M, ∀ i : Fin m,
      locInvTransition ((basicOpen_le_iff_mem_radical (y_ i) y).mp
        (le_of_le_of_eq (le_iSup (fun j : Fin m ↦ PrimeSpectrum.basicOpen (y_ j)) i) hcov.symm))
        M t = s i := by
  have hrep : ∀ i : Fin m, ∃ (a : M) (n : ℕ),
      s i = LocalizedModule.mk a (⟨y_ i ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (y_ i)) := fun i ↦ by
    induction s i using LocalizedModule.induction_on with
    | h a t => rcases t with ⟨_, n, rfl⟩; exact ⟨a, n, rfl⟩
  choose a₀ n₀ ha₀ using hrep
  let n : ℕ := Finset.univ.sup n₀
  let a₁ : Fin m → M := fun i ↦ y_ i ^ (n - n₀ i) • a₀ i
  have ha₁ : ∀ i : Fin m,
      s i = LocalizedModule.mk (a₁ i) (⟨y_ i ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (y_ i)) := by
    intro i
    rw [ha₀ i, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, a₁, ← mul_smul]
    congr 1
    rw [← pow_add, add_comm, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i))]
  have hcompat_ij : ∀ p : Fin m × Fin m, ∃ c : ℕ,
      (y_ p.1 * y_ p.2) ^ c • (y_ p.2 ^ n • a₁ p.1) =
        (y_ p.1 * y_ p.2) ^ c • (y_ p.1 ^ n • a₁ p.2) := by
    rintro ⟨i, j⟩
    have hc := hcompat i j
    rw [ha₁ i, ha₁ j, locMulLeft_mk_pow, locMulRight_mk_pow, LocalizedModule.mk_eq] at hc
    rcases hc with ⟨⟨_, d, rfl⟩, hd⟩
    exact ⟨d + n, by simpa only [Submonoid.smul_def, pow_add, mul_smul] using hd⟩
  choose cij hcij using hcompat_ij
  let c : ℕ := Finset.univ.sup cij
  let N : ℕ := c + n
  let a : Fin m → M := fun i ↦ y_ i ^ c • a₁ i
  have ha : ∀ i : Fin m,
      s i = LocalizedModule.mk (a i) (⟨y_ i ^ N, ⟨N, rfl⟩⟩ : Submonoid.powers (y_ i)) := by
    intro i
    rw [ha₁ i, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, a, N, pow_add, ← mul_smul]; congr 1; ring
  have hcross : ∀ i j : Fin m, y_ j ^ N • a i = y_ i ^ N • a j := by
    intro i j
    have hstep :
        (y_ i * y_ j) ^ c • (y_ j ^ n • a₁ i) = (y_ i * y_ j) ^ c • (y_ i ^ n • a₁ j) := by
      have hle : cij (i, j) ≤ c := Finset.le_sup (Finset.mem_univ (i, j))
      rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, mul_smul, hcij (i, j)]
    have hlhs : y_ j ^ N • a i = (y_ i * y_ j) ^ c • (y_ j ^ n • a₁ i) := by
      simp only [N, a, ← mul_smul]; congr 1; rw [pow_add, mul_pow]; ring
    have hrhs : y_ i ^ N • a j = (y_ i * y_ j) ^ c • (y_ i ^ n • a₁ j) := by
      simp only [N, a, ← mul_smul]; congr 1; rw [pow_add, mul_pow]; ring
    rw [hlhs, hrhs, hstep]
  rcases mem_radical_span_pow_of_basicOpen_eq_iSup hcov N with ⟨d, hd⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp hd
  let b : M := ∑ j : Fin m, r j • a j
  have hb : ∀ i : Fin m, y_ i ^ N • b = y ^ d • a i := by
    intro i
    simp only [b, Finset.smul_sum]
    calc
      ∑ j : Fin m, y_ i ^ N • (r j • a j) = ∑ j : Fin m, r j • (y_ i ^ N • a j) :=
        Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
      _ = ∑ j : Fin m, r j • (y_ j ^ N • a i) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hcross j i]
      _ = (∑ j : Fin m, r j * y_ j ^ N) • a i := by
        rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ ↦ (mul_smul _ _ _).symm
      _ = y ^ d • a i := by rw [hr]
  let t : LocalizedModule (.powers y) M := LocalizedModule.mk b ⟨y ^ d, ⟨d, rfl⟩⟩
  have hts : ∀ i : Fin m,
      locInvTransition (mem_radical_of_basicOpen_eq_iSup hcov i) M t = s i := by
    intro i
    have hi := mem_radical_of_basicOpen_eq_iSup hcov i
    obtain ⟨e, w, hew⟩ := exists_pow_eq_mul_of_mem_rad hi
    rw [ha i, locInvTransition_mk_pow hew hi M b d, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def]
    calc
      y_ i ^ N • (w ^ d • b) = w ^ d • (y_ i ^ N • b) := smul_comm _ _ _
      _ = w ^ d • (y ^ d • a i) := by rw [hb i]
      _ = (y * w) ^ d • a i := by rw [← mul_smul, mul_pow, mul_comm (w ^ d)]
      _ = y_ i ^ (e * d) • a i := by rw [← hew, ← pow_mul]
  refine ⟨t, hts, fun t' ht' ↦ ?_⟩
  rw [← sub_eq_zero]
  exact app1_basis_locality hcov M (t' - t) fun i ↦ by rw [map_sub, ht' i, hts i, sub_self]

end RepairedBasisSheaf

/-! ### Explicit Counterexamples to Literal Conditions `(1)` and `(2)` in  -/

section AppOneCounterexamples

private abbrev QXY : Type := MvPolynomial (Fin 2) ℚ
private abbrev polyX : QXY := MvPolynomial.X 0
private abbrev polyY : QXY := MvPolynomial.X 1
private abbrev idealXY : Ideal QXY := Ideal.span ({polyX, polyY} : Set QXY)

private theorem eval_zero_of_mem_idealXY {p : QXY} (hp : p ∈ idealXY) :
    MvPolynomial.eval ![0, 0] p = 0 := by
  have hle : idealXY ≤ RingHom.ker (MvPolynomial.eval ![0, 0]) := by
    rw [Ideal.span_le]
    rintro f (rfl | rfl) <;> simp
  exact hle hp

private theorem polyY_not_mem_radical_polyX :
    polyY ∉ (Ideal.span ({polyX} : Set QXY)).radical := by
  rintro ⟨n, hn⟩
  rcases Ideal.mem_span_singleton.mp hn with ⟨q, hq⟩
  have hev := congrArg (MvPolynomial.eval ![0, 1]) hq
  simp at hev

private theorem poly_eq_C_of_degreeOf_zero {p : QXY}
    (h0 : MvPolynomial.degreeOf 0 p = 0) (h1 : MvPolynomial.degreeOf 1 p = 0) :
    p = MvPolynomial.C (p.coeff 0) := by
  ext d
  by_cases hd : d = 0
  · subst hd; simp
  · rw [MvPolynomial.coeff_C_of_ne_zero hd]
    by_contra hne
    have hsupp : d ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
    have hd0 : d 0 = 0 :=
      Nat.eq_zero_of_le_zero (h0 ▸ MvPolynomial.le_degreeOf_of_mem_support 0 hsupp)
    have hd1 : d 1 = 0 :=
      Nat.eq_zero_of_le_zero (h1 ▸ MvPolynomial.le_degreeOf_of_mem_support 1 hsupp)
    apply hd
    ext i
    fin_cases i
    · exact hd0
    · exact hd1

/-- Counterexample to literal condition `(1)` of the basis-sheaf argument: in `R = ℚ[X, Y]` with
`J = (X, Y)`, (a) `X ∈ J` does not satisfy `D(Y) ≤ D(X)` (so no transition map `M_X → M_Y` exists),
and (b) the quotient module `M = R ⧸ J` has a nonzero element `m₀` whose image in both `M_X` and
`M_Y` vanishes. -/
theorem app1_literal_condition1_counterexample :
    let R := MvPolynomial (Fin 2) ℚ
    let X : R := MvPolynomial.X 0
    let Y : R := MvPolynomial.X 1
    let J : Ideal R := Ideal.span ({X, Y} : Set R)
    (X ∈ J ∧ ¬ (PrimeSpectrum.basicOpen Y ≤ PrimeSpectrum.basicOpen X)) ∧
    ∃ m₀ : R ⧸ J, m₀ ≠ 0 ∧
      LocalizedModule.mk m₀ (1 : Submonoid.powers X) = 0 ∧
      LocalizedModule.mk m₀ (1 : Submonoid.powers Y) = 0 := by
  dsimp only
  have hXmem : polyX ∈ idealXY := Ideal.subset_span (Set.mem_insert polyX {polyY})
  have hYmem : polyY ∈ idealXY :=
    Ideal.subset_span (Set.mem_insert_of_mem polyX (Set.mem_singleton polyY))
  refine ⟨⟨hXmem, ?_⟩, Ideal.Quotient.mk idealXY (1 : QXY), ?_, ?_, ?_⟩
  · rw [basicOpen_le_iff_mem_radical]; exact polyY_not_mem_radical_polyX
  · intro h0
    have hev := eval_zero_of_mem_idealXY (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    simp at hev
  · rw [← LocalizedModule.zero_mk (1 : Submonoid.powers polyX), LocalizedModule.mk_eq]
    refine ⟨⟨polyX, 1, pow_one polyX⟩, ?_⟩
    simp only [Submonoid.smul_def, one_smul, smul_zero]
    change polyX • Submodule.Quotient.mk (1 : QXY) = (0 : QXY ⧸ idealXY)
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    exact (Submodule.Quotient.mk_eq_zero idealXY).mpr hXmem
  · rw [← LocalizedModule.zero_mk (1 : Submonoid.powers polyY), LocalizedModule.mk_eq]
    refine ⟨⟨polyY, 1, pow_one polyY⟩, ?_⟩
    simp only [Submonoid.smul_def, one_smul, smul_zero]
    change polyY • Submodule.Quotient.mk (1 : QXY) = (0 : QXY ⧸ idealXY)
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    exact (Submodule.Quotient.mk_eq_zero idealXY).mpr hYmem

/-- Counterexample to literal condition `(2)` of the basis-sheaf argument: in `R = ℚ[X, Y]` with
`J = (X, Y)`, no single element `y ∈ J` satisfies `D(X) ≤ D(y)` and `D(Y) ≤ D(y)` (equivalently
`X ∈ Rad(yR)` and `Y ∈ Rad(yR)`), because `Spec ℚ[X, Y] \ {(X, Y)}` is not a principal open set. -/
theorem app1_literal_condition2_counterexample :
    let R := MvPolynomial (Fin 2) ℚ
    let X : R := MvPolynomial.X 0
    let Y : R := MvPolynomial.X 1
    let J : Ideal R := Ideal.span ({X, Y} : Set R)
    ¬ ∃ y ∈ J,
      PrimeSpectrum.basicOpen X ≤ PrimeSpectrum.basicOpen y ∧
      PrimeSpectrum.basicOpen Y ≤ PrimeSpectrum.basicOpen y := by
  dsimp only
  rintro ⟨y, hyJ, hXle, hYle⟩
  rw [basicOpen_le_iff_mem_radical] at hXle hYle
  rcases hXle with ⟨a, ha⟩
  rcases hYle with ⟨b, hb⟩
  rcases Ideal.mem_span_singleton.mp ha with ⟨u, hu⟩
  rcases Ideal.mem_span_singleton.mp hb with ⟨v, hv⟩
  have hXa_ne : polyX ^ a ≠ 0 := fun h0 ↦ by simpa using congrArg (MvPolynomial.eval ![1, 0]) h0
  have hYb_ne : polyY ^ b ≠ 0 := fun h0 ↦ by simpa using congrArg (MvPolynomial.eval ![0, 1]) h0
  have hy_ne : y ≠ 0 := fun h0 ↦ hXa_ne (by rw [hu, h0, zero_mul])
  have hu_ne : u ≠ 0 := fun h0 ↦ hXa_ne (by rw [hu, h0, mul_zero])
  have hv_ne : v ≠ 0 := fun h0 ↦ hYb_ne (by rw [hv, h0, mul_zero])
  have hdeg1_y : MvPolynomial.degreeOf 1 y = 0 := by
    have h := congrArg (MvPolynomial.degreeOf 1) hu
    rw [MvPolynomial.degreeOf_X_pow_of_ne a (by decide), MvPolynomial.degreeOf_mul_eq hy_ne hu_ne]
      at h
    exact Nat.eq_zero_of_add_eq_zero_right h.symm
  have hdeg0_y : MvPolynomial.degreeOf 0 y = 0 := by
    have h := congrArg (MvPolynomial.degreeOf 0) hv
    rw [MvPolynomial.degreeOf_X_pow_of_ne b (by decide), MvPolynomial.degreeOf_mul_eq hy_ne hv_ne]
      at h
    exact Nat.eq_zero_of_add_eq_zero_right h.symm
  have hyC : y = MvPolynomial.C (y.coeff 0) := poly_eq_C_of_degreeOf_zero hdeg0_y hdeg1_y
  have hev0 : MvPolynomial.eval ![0, 0] y = 0 := eval_zero_of_mem_idealXY hyJ
  rw [hyC, MvPolynomial.eval_C] at hev0
  rw [hev0, map_zero] at hyC
  exact hy_ne hyC

end AppOneCounterexamples

/-! ### Corollary : `\check{D}^0_x(M) ≃ₗ[R] \tilde{M}(U)` -/

section CorollaryOne

open AlgebraicGeometry

variable {R : Type u} [CommRing R]

/-- View an open subset of `PrimeSpectrum R` as an open subset of the affine scheme
`AlgebraicGeometry.Spec (CommRingCat.of R)`. -/
def toSpecOpen (U : Opens (PrimeSpectrum R)) : (Spec (CommRingCat.of R)).Opens := U

/-- Containment of open sets is preserved and reflected by `toSpecOpen`. -/
@[simp]
theorem toSpecOpen_le_iff (U V : Opens (PrimeSpectrum R)) :
    toSpecOpen U ≤ toSpecOpen V ↔ U ≤ V :=
  Iff.rfl

/-- `toSpecOpen` preserves binary intersections. -/
@[simp]
theorem toSpecOpen_inf (U V : Opens (PrimeSpectrum R)) :
    toSpecOpen (U ⊓ V) = toSpecOpen U ⊓ toSpecOpen V := by
  rfl

/-- `toSpecOpen` preserves indexed suprema. -/
@[simp]
theorem toSpecOpen_iSup {ι : Type*} (U : ι → Opens (PrimeSpectrum R)) :
    toSpecOpen (⨆ i, U i) = ⨆ i, toSpecOpen (U i) := by
  rfl

private abbrev tildeSheaf (M : Type u) [AddCommGroup M] [Module R M] :
    TopCat.Sheaf (ModuleCat.{u} (CommRingCat.of R)) (Spec (CommRingCat.of R)) :=
  (modulesSpecToSheaf (R := CommRingCat.of R)).obj (tilde (ModuleCat.of R M))

private theorem isLocalizedModule_tilde_toOpen_aux {S : CommRingCat.{u}} (N : ModuleCat.{u} S)
    (f : S) :
    IsLocalizedModule.Away f (tilde.toOpen N (PrimeSpectrum.basicOpen f)).hom :=
  inferInstance

private theorem isLocalizedModule_tilde_toOpen (f : R) (M : Type u) [AddCommGroup M] [Module R M] :
    IsLocalizedModule (.powers f)
      (tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of R M)
        (toSpecOpen (PrimeSpectrum.basicOpen f))).hom :=
  isLocalizedModule_tilde_toOpen_aux (S := CommRingCat.of R) (ModuleCat.of R M) f

private def tildeRes (M : Type u) [AddCommGroup M] [Module R M]
    {U V : Opens (PrimeSpectrum R)} (h : V ≤ U) :
    (tildeSheaf M).presheaf.obj (.op (toSpecOpen U)) →ₗ[R]
      (tildeSheaf M).presheaf.obj (.op (toSpecOpen V)) :=
  ((tildeSheaf M).presheaf.map (homOfLE ((toSpecOpen_le_iff V U).mpr h)).op).hom

private theorem tildeRes_comp (M : Type u) [AddCommGroup M] [Module R M]
    {U V W : Opens (PrimeSpectrum R)} (hVU : V ≤ U) (hWV : W ≤ V)
    (s : (tildeSheaf M).presheaf.obj (.op (toSpecOpen U))) :
    tildeRes M hWV (tildeRes M hVU s) = tildeRes M (hWV.trans hVU) s := by
  change ((tildeSheaf M).presheaf.map (homOfLE ((toSpecOpen_le_iff W V).mpr hWV)).op)
      (((tildeSheaf M).presheaf.map (homOfLE ((toSpecOpen_le_iff V U).mpr hVU)).op) s) = _
  rw [← ConcreteCategory.comp_apply, ← (tildeSheaf M).presheaf.map_comp]
  rfl

private theorem tildeRes_toOpen_aux {S : CommRingCat.{u}} (N : ModuleCat.{u} S)
    {U V : (Spec S).Opens} (h : V ≤ U) (m : N) :
    ((modulesSpecToSheaf.obj (tilde N)).presheaf.map (homOfLE h).op) (tilde.toOpen N U m) =
      tilde.toOpen N V m :=
  congrArg (fun φ ↦ φ m) (tilde.toOpen_res N U V (homOfLE h))

private theorem tildeRes_toOpen (M : Type u) [AddCommGroup M] [Module R M]
    {U V : Opens (PrimeSpectrum R)} (h : V ≤ U) (m : M) :
    tildeRes M h
        ((tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of R M) (toSpecOpen U)) m) =
      (tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of R M) (toSpecOpen V)) m :=
  tildeRes_toOpen_aux (S := CommRingCat.of R) (ModuleCat.of R M) ((toSpecOpen_le_iff V U).mpr h) m

/-- Canonical `R`-linear equivalence `M_f ≃ₗ[R] \tilde{M}(D(f))` identifying the localization of
`M` at `f` with the sections of Mathlib's associated sheaf `AlgebraicGeometry.tilde` over the
principal open set `D(f)`. -/
def tildeBasicOpenEquivLocalized (f : R) (M : Type u) [AddCommGroup M] [Module R M] :
    LocalizedModule (.powers f) M ≃ₗ[R]
      ((modulesSpecToSheaf (R := CommRingCat.of R)).obj
        (tilde (ModuleCat.of R M))).presheaf.obj
        (.op (toSpecOpen (PrimeSpectrum.basicOpen f))) :=
  @IsLocalizedModule.iso R _ (.powers f) M _ _ _ _ _
    (tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of R M)
      (toSpecOpen (PrimeSpectrum.basicOpen f))).hom
    (isLocalizedModule_tilde_toOpen f M)

/-- Evaluation of `tildeBasicOpenEquivLocalized` on `m / 1`. -/
@[simp]
theorem tildeBasicOpenEquivLocalized_mk_one (f : R) (M : Type u) [AddCommGroup M] [Module R M]
    (m : M) :
    tildeBasicOpenEquivLocalized f M (LocalizedModule.mk m 1) =
      (tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of R M)
        (toSpecOpen (PrimeSpectrum.basicOpen f))) m := by
  have := isLocalizedModule_tilde_toOpen f M
  exact IsLocalizedModule.iso_mk_one (.powers f)
    (tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of R M)
      (toSpecOpen (PrimeSpectrum.basicOpen f))).hom m

/-- Evaluation of the inverse of `tildeBasicOpenEquivLocalized` on `tilde.toOpen`. -/
@[simp]
theorem tildeBasicOpenEquivLocalized_symm_toOpen (f : R) (M : Type u) [AddCommGroup M] [Module R M]
    (m : M) :
    (tildeBasicOpenEquivLocalized f M).symm
        ((tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of R M)
          (toSpecOpen (PrimeSpectrum.basicOpen f))) m) =
      LocalizedModule.mk m 1 := by
  have := isLocalizedModule_tilde_toOpen f M
  exact IsLocalizedModule.iso_symm_apply (.powers f)
    (tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of R M)
      (toSpecOpen (PrimeSpectrum.basicOpen f))).hom m

private theorem tildeRes_tildeBasicOpenEquivLocalized {x y : R}
    (h : x ∈ (Ideal.span ({y} : Set R)).radical) (M : Type u) [AddCommGroup M] [Module R M]
    (z : LocalizedModule (.powers y) M) :
    tildeRes M ((basicOpen_le_iff_mem_radical x y).mpr h) (tildeBasicOpenEquivLocalized y M z) =
      tildeBasicOpenEquivLocalized x M (locInvTransition h M z) := by
  apply (tildeBasicOpenEquivLocalized x M).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  let Φ : LocalizedModule (.powers y) M →ₗ[R] LocalizedModule (.powers x) M :=
    (tildeBasicOpenEquivLocalized x M).symm.toLinearMap ∘ₗ
      (tildeRes M ((basicOpen_le_iff_mem_radical x y).mpr h) ∘ₗ
        (tildeBasicOpenEquivLocalized y M).toLinearMap)
  have hΦ : Φ = locInvTransition h M := by
    apply IsLocalizedModule.ext (.powers y) (LocalizedModule.mkLinearMap (.powers y) M)
    · exact isUnit_algebraMap_of_mem_rad h M
    · rw [locInvTransition_comp_mkLinearMap]
      ext m
      simp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LocalizedModule.mkLinearMap_apply, tildeBasicOpenEquivLocalized_mk_one]
      rw [tildeRes_toOpen, tildeBasicOpenEquivLocalized_symm_toOpen]
  exact LinearMap.congr_fun hΦ z

/-- Compatibility of `tildeBasicOpenEquivLocalized` with `locInvTransition` and sheaf restriction
on `D(x) ≤ D(y)`. -/
theorem tildeBasicOpenEquivLocalized_locInvTransition {x y : R}
    (h : x ∈ (Ideal.span ({y} : Set R)).radical) (M : Type u) [AddCommGroup M] [Module R M]
    (z : LocalizedModule (.powers y) M) :
    ((modulesSpecToSheaf (R := CommRingCat.of R)).obj (tilde (ModuleCat.of R M))).presheaf.map
        (homOfLE ((toSpecOpen_le_iff _ _).mpr ((basicOpen_le_iff_mem_radical x y).mpr h))).op
        (tildeBasicOpenEquivLocalized y M z) =
      tildeBasicOpenEquivLocalized x M (locInvTransition h M z) :=
  tildeRes_tildeBasicOpenEquivLocalized h M z

private theorem basicOpen_le_openComplement_range {k : ℕ} (x : Fin k → R) (i : Fin k) :
    PrimeSpectrum.basicOpen (x i) ≤ openComplement (Ideal.span (Set.range x)) :=
  basicOpen_le_openComplement_of_mem (Ideal.subset_span (Set.mem_range_self i))

private theorem tildeRes_locMulLeft (a b : R) (M : Type u)
    [AddCommGroup M] [Module R M] (z : LocalizedModule (.powers a) M) :
    tildeRes M (PrimeSpectrum.basicOpen_mul_le_left a b) (tildeBasicOpenEquivLocalized a M z) =
      tildeBasicOpenEquivLocalized (a * b) M (locMulLeft a b M z) := by
  have h : a * b ∈ (Ideal.span ({a} : Set R)).radical :=
    Ideal.le_radical (Ideal.mem_span_singleton.mpr (dvd_mul_right a b))
  rw [locMulLeft_eq_locInvTrans a b M h]
  exact tildeRes_tildeBasicOpenEquivLocalized h M z

private theorem tildeRes_locMulRight (a b : R) (M : Type u)
    [AddCommGroup M] [Module R M] (z : LocalizedModule (.powers b) M) :
    tildeRes M (PrimeSpectrum.basicOpen_mul_le_right a b) (tildeBasicOpenEquivLocalized b M z) =
      tildeBasicOpenEquivLocalized (a * b) M (locMulRight a b M z) := by
  have h : a * b ∈ (Ideal.span ({b} : Set R)).radical :=
    Ideal.le_radical (Ideal.mem_span_singleton.mpr (dvd_mul_left b a))
  rw [locMulRight_eq_locInvTrans a b M h]
  exact tildeRes_tildeBasicOpenEquivLocalized h M z

/-- Canonical `R`-linear restriction map `\tilde{M}(U) →ₗ[R] \check{D}^0_x(M)` sending a section
over `U = Spec R \ V(x_1, ..., x_k)` to its restrictions on the principal open cover `{D(x_i)}`. -/
def tildeToGlobalCechZero {k : ℕ} (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M] :
    ((modulesSpecToSheaf (R := CommRingCat.of R)).obj (tilde (ModuleCat.of R M))).presheaf.obj
      (.op (toSpecOpen (openComplement (Ideal.span (Set.range x))))) →ₗ[R] globalCechZero x M where
  toFun s :=
    globalCechZeroMk x M
      (fun i ↦ (tildeBasicOpenEquivLocalized (x i) M).symm
        (tildeRes M (basicOpen_le_openComplement_range x i) s))
      fun i j ↦ by
        apply (tildeBasicOpenEquivLocalized (x i * x j) M).injective
        rw [← tildeRes_locMulLeft, ← tildeRes_locMulRight,
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
          tildeRes_comp, tildeRes_comp]
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

/-- Coordinate formula for `tildeToGlobalCechZero`. -/
@[simp]
theorem globalCechZeroCoord_tildeToGlobalCechZero {k : ℕ} (x : Fin k → R) (M : Type u)
    [AddCommGroup M] [Module R M] (i : Fin k)
    (s : ((modulesSpecToSheaf (R := CommRingCat.of R)).obj (tilde (ModuleCat.of R M))).presheaf.obj
      (.op (toSpecOpen (openComplement (Ideal.span (Set.range x)))))) :
    globalCechZeroCoord x M i (tildeToGlobalCechZero x M s) =
      (tildeBasicOpenEquivLocalized (x i) M).symm
        ((((modulesSpecToSheaf (R := CommRingCat.of R)).obj (tilde (ModuleCat.of R M))).presheaf.map
          (homOfLE ((toSpecOpen_le_iff _ _).mpr (basicOpen_le_openComplement_of_mem
            (Ideal.subset_span (Set.mem_range_self i))))).op) s) := by
  simp [tildeToGlobalCechZero, tildeRes]

/-- Injectivity of `tildeToGlobalCechZero x M`, deduced from sheaf locality on the cover
`U = ⋃_i D(x_i)`. -/
theorem injective_tildeToGlobalCechZero {k : ℕ} (x : Fin k → R) (M : Type u)
    [AddCommGroup M] [Module R M] :
    Function.Injective (tildeToGlobalCechZero x M) := by
  intro s t hst
  have hcover : toSpecOpen (openComplement (Ideal.span (Set.range x))) ≤
      ⨆ i : Fin k, toSpecOpen (PrimeSpectrum.basicOpen (x i)) := by
    rw [← toSpecOpen_iSup, toSpecOpen_le_iff]
    exact le_of_eq (openComplement_span_range_eq_iSup x)
  refine TopCat.Sheaf.eq_of_locally_eq' (tildeSheaf M)
    (fun i : Fin k ↦ toSpecOpen (PrimeSpectrum.basicOpen (x i)))
    (toSpecOpen (openComplement (Ideal.span (Set.range x))))
    (fun i ↦ homOfLE ((toSpecOpen_le_iff _ _).mpr (basicOpen_le_openComplement_range x i)))
    hcover s t fun i ↦ ?_
  have hi := congrArg (globalCechZeroCoord x M i) hst
  rw [globalCechZeroCoord_tildeToGlobalCechZero, globalCechZeroCoord_tildeToGlobalCechZero] at hi
  exact (tildeBasicOpenEquivLocalized (x i) M).symm.injective hi

/-- Surjectivity of `tildeToGlobalCechZero x M`, deduced from sheaf gluing on the cover
`U = ⋃_i D(x_i)`. -/
theorem surjective_tildeToGlobalCechZero {k : ℕ} (x : Fin k → R) (M : Type u)
    [AddCommGroup M] [Module R M] :
    Function.Surjective (tildeToGlobalCechZero x M) := by
  intro a
  let U : Fin k → Opens (Spec (CommRingCat.of R)) :=
    fun i ↦ toSpecOpen (PrimeSpectrum.basicOpen (x i))
  let sf : ∀ i : Fin k, (tildeSheaf M).presheaf.obj (.op (U i)) :=
    fun i ↦ tildeBasicOpenEquivLocalized (x i) M (globalCechZeroCoord x M i a)
  have hcompat : TopCat.Presheaf.IsCompatible (tildeSheaf M).presheaf U sf := by
    intro i j
    have heq : toSpecOpen (PrimeSpectrum.basicOpen (x i * x j)) = U i ⊓ U j := by
      rw [← toSpecOpen_inf, PrimeSpectrum.basicOpen_mul]
    let e : (tildeSheaf M).presheaf.obj (.op (U i ⊓ U j)) ≅
        (tildeSheaf M).presheaf.obj (.op (toSpecOpen (PrimeSpectrum.basicOpen (x i * x j)))) :=
      (tildeSheaf M).presheaf.mapIso (eqToIso heq).op
    apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    change ((tildeSheaf M).presheaf.map (eqToHom heq).op)
        (((tildeSheaf M).presheaf.map (Opens.infLELeft (U i) (U j)).op) (sf i)) =
      ((tildeSheaf M).presheaf.map (eqToHom heq).op)
        (((tildeSheaf M).presheaf.map (Opens.infLERight (U i) (U j)).op) (sf j))
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← (tildeSheaf M).presheaf.map_comp, ← (tildeSheaf M).presheaf.map_comp]
    have hL : (Opens.infLELeft (U i) (U j)).op ≫ (eqToHom heq).op =
        (homOfLE ((toSpecOpen_le_iff _ _).mpr
          (PrimeSpectrum.basicOpen_mul_le_left (x i) (x j)))).op := rfl
    have hR : (Opens.infLERight (U i) (U j)).op ≫ (eqToHom heq).op =
        (homOfLE ((toSpecOpen_le_iff _ _).mpr
          (PrimeSpectrum.basicOpen_mul_le_right (x i) (x j)))).op := rfl
    rw [hL, hR]
    change tildeRes M (PrimeSpectrum.basicOpen_mul_le_left (x i) (x j)) (sf i) =
      tildeRes M (PrimeSpectrum.basicOpen_mul_le_right (x i) (x j)) (sf j)
    rw [tildeRes_locMulLeft, tildeRes_locMulRight, globalCechZeroCoord_compat]
  have hcover : toSpecOpen (openComplement (Ideal.span (Set.range x))) ≤ ⨆ i : Fin k, U i := by
    rw [← toSpecOpen_iSup, toSpecOpen_le_iff]
    exact le_of_eq (openComplement_span_range_eq_iSup x)
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' (tildeSheaf M) U
    (toSpecOpen (openComplement (Ideal.span (Set.range x))))
    (fun i ↦ homOfLE ((toSpecOpen_le_iff _ _).mpr (basicOpen_le_openComplement_range x i)))
    hcover sf hcompat
  refine ⟨s, ?_⟩
  ext i
  rw [globalCechZeroCoord_tildeToGlobalCechZero, hs i]
  exact LinearEquiv.symm_apply_apply _ _

/-- Bijectivity of `tildeToGlobalCechZero x M`. -/
theorem bijective_tildeToGlobalCechZero {k : ℕ} (x : Fin k → R) (M : Type u)
    [AddCommGroup M] [Module R M] :
    Function.Bijective (tildeToGlobalCechZero x M) :=
  ⟨injective_tildeToGlobalCechZero x M, surjective_tildeToGlobalCechZero x M⟩

/-- Canonical `R`-linear isomorphism `\check{D}^0_x(M) ≃ₗ[R] \tilde{M}(U)` for `U = Spec R \ V(J)`
and `J = (x_1, ..., x_k)`. -/
def globalCechZeroEquivTilde {k : ℕ} (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M] :
    globalCechZero x M ≃ₗ[R]
      ((modulesSpecToSheaf (R := CommRingCat.of R)).obj (tilde (ModuleCat.of R M))).presheaf.obj
        (.op (toSpecOpen (openComplement (Ideal.span (Set.range x))))) :=
  (LinearEquiv.ofBijective (tildeToGlobalCechZero x M) (bijective_tildeToGlobalCechZero x M)).symm

/-- The inverse of `globalCechZeroEquivTilde` equals `tildeToGlobalCechZero`. -/
@[simp]
theorem globalCechZeroEquivTilde_symm_apply {k : ℕ} (x : Fin k → R) (M : Type u)
    [AddCommGroup M] [Module R M]
    (s : ((modulesSpecToSheaf (R := CommRingCat.of R)).obj (tilde (ModuleCat.of R M))).presheaf.obj
      (.op (toSpecOpen (openComplement (Ideal.span (Set.range x)))))) :
    (globalCechZeroEquivTilde x M).symm s = tildeToGlobalCechZero x M s := by
  rfl

/-- Restricting `globalCechZeroEquivTilde x M a` to `D(x_i)` recovers the `i`-th coordinate of `a`
via `tildeBasicOpenEquivLocalized`. -/
theorem map_globalCechZeroEquivTilde {k : ℕ} (x : Fin k → R) (M : Type u)
    [AddCommGroup M] [Module R M] (i : Fin k) (a : globalCechZero x M) :
    (((modulesSpecToSheaf (R := CommRingCat.of R)).obj (tilde (ModuleCat.of R M))).presheaf.map
        (homOfLE ((toSpecOpen_le_iff _ _).mpr (basicOpen_le_openComplement_of_mem
          (Ideal.subset_span (Set.mem_range_self i))))).op)
        (globalCechZeroEquivTilde x M a) =
      tildeBasicOpenEquivLocalized (x i) M (globalCechZeroCoord x M i a) := by
  have h := congrArg (globalCechZeroCoord x M i) ((globalCechZeroEquivTilde x M).symm_apply_apply a)
  rw [globalCechZeroEquivTilde_symm_apply, globalCechZeroCoord_tildeToGlobalCechZero] at h
  exact (tildeBasicOpenEquivLocalized (x i) M).symm.injective
    (h.trans (LinearEquiv.symm_apply_apply _ _).symm)

/-- Compatibility of `globalCechZeroEquivTilde` with the canonical maps from `M` to
`\check{D}^0_x(M)` and `\tilde{M}(U)`. -/
@[simp]
theorem globalCechZeroEquivTilde_toGlobalCechZero {k : ℕ} (x : Fin k → R) (M : Type u)
    [AddCommGroup M] [Module R M] (m : M) :
    globalCechZeroEquivTilde x M (toGlobalCechZero x M m) =
      (tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of R M)
        (toSpecOpen (openComplement (Ideal.span (Set.range x))))) m := by
  apply (globalCechZeroEquivTilde x M).symm.injective
  rw [LinearEquiv.symm_apply_apply, globalCechZeroEquivTilde_symm_apply]
  ext i
  rw [globalCechZeroCoord_toGlobalCechZero, globalCechZeroCoord_tildeToGlobalCechZero]
  change LocalizedModule.mk m 1 =
    (tildeBasicOpenEquivLocalized (x i) M).symm
      (tildeRes M (basicOpen_le_openComplement_range x i)
        ((tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of R M)
          (toSpecOpen (openComplement (Ideal.span (Set.range x))))) m))
  rw [tildeRes_toOpen, tildeBasicOpenEquivLocalized_symm_toOpen]

private def tildeMapApp (U : Opens (PrimeSpectrum R)) {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) :
    (tildeSheaf M).presheaf.obj (.op (toSpecOpen U)) →ₗ[R]
      (tildeSheaf N).presheaf.obj (.op (toSpecOpen U)) :=
  (((modulesSpecToSheaf (R := CommRingCat.of R)).map
    (tilde.map (R := CommRingCat.of R) (ModuleCat.ofHom (R := CommRingCat.of R) φ))).hom.app
      (.op (toSpecOpen U))).hom

private theorem tildeMapApp_toOpen (U : Opens (PrimeSpectrum R)) {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) (m : M) :
    tildeMapApp U φ ((tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of R M) (toSpecOpen U)) m) =
      (tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of R N) (toSpecOpen U)) (φ m) :=
  congrArg (fun ψ ↦ ψ m) (tilde.toOpen_map_app (R := CommRingCat.of R)
    (ModuleCat.ofHom (R := CommRingCat.of R) φ) U)

private theorem tildeRes_tildeMapApp {U V : Opens (PrimeSpectrum R)} (h : V ≤ U) {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N)
    (s : (tildeSheaf M).presheaf.obj (.op (toSpecOpen U))) :
    tildeRes N h (tildeMapApp U φ s) = tildeMapApp V φ (tildeRes M h s) :=
  (congrArg (fun ψ ↦ ψ s) (((modulesSpecToSheaf (R := CommRingCat.of R)).map
    (tilde.map (R := CommRingCat.of R) (ModuleCat.ofHom (R := CommRingCat.of R) φ))).hom.naturality
    (homOfLE ((toSpecOpen_le_iff V U).mpr h)).op)).symm

/-- Naturality of `tildeBasicOpenEquivLocalized` in the `R`-module `M`. -/
theorem tildeBasicOpenEquivLocalized_natural (f : R) {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N)
    (z : LocalizedModule (.powers f) M) :
    ((modulesSpecToSheaf (R := CommRingCat.of R)).map
        (tilde.map (R := CommRingCat.of R) (ModuleCat.ofHom (R := CommRingCat.of R) φ))).hom.app
        (.op (toSpecOpen (PrimeSpectrum.basicOpen f))) (tildeBasicOpenEquivLocalized f M z) =
      tildeBasicOpenEquivLocalized f N (LocalizedModule.map (.powers f) φ z) := by
  apply (tildeBasicOpenEquivLocalized f N).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  let Ψ : LocalizedModule (.powers f) M →ₗ[R] LocalizedModule (.powers f) N :=
    (tildeBasicOpenEquivLocalized f N).symm.toLinearMap ∘ₗ
      (tildeMapApp (PrimeSpectrum.basicOpen f) φ ∘ₗ (tildeBasicOpenEquivLocalized f M).toLinearMap)
  have hΨ : Ψ = (LocalizedModule.map (.powers f) φ).restrictScalars R := by
    apply IsLocalizedModule.ext (.powers f) (LocalizedModule.mkLinearMap (.powers f) M)
    · exact fun s ↦ (localizedModuleIsLocalizedModule (.powers f) (M := N)).map_units s
    · ext m
      simp only [Ψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LocalizedModule.mkLinearMap_apply, LinearMap.coe_restrictScalars,
        LocalizedModule.map_mk, tildeBasicOpenEquivLocalized_mk_one]
      rw [tildeMapApp_toOpen, tildeBasicOpenEquivLocalized_symm_toOpen]
  exact LinearMap.congr_fun hΨ z

/-- Naturality of `globalCechZeroEquivTilde` in the `R`-module `M`. -/
theorem globalCechZeroEquivTilde_natural {k : ℕ} (x : Fin k → R) {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N)
    (a : globalCechZero x M) :
    ((modulesSpecToSheaf (R := CommRingCat.of R)).map
        (tilde.map (R := CommRingCat.of R) (ModuleCat.ofHom (R := CommRingCat.of R) φ))).hom.app
        (.op (toSpecOpen (openComplement (Ideal.span (Set.range x)))))
        (globalCechZeroEquivTilde x M a) =
      globalCechZeroEquivTilde x N (globalCechZeroMap x φ a) := by
  apply (globalCechZeroEquivTilde x N).symm.injective
  rw [LinearEquiv.symm_apply_apply, globalCechZeroEquivTilde_symm_apply]
  ext i
  rw [globalCechZeroCoord_tildeToGlobalCechZero, globalCechZeroCoord_map]
  apply (tildeBasicOpenEquivLocalized (x i) N).injective
  change (tildeBasicOpenEquivLocalized (x i) N)
      ((tildeBasicOpenEquivLocalized (x i) N).symm
        (tildeRes N (basicOpen_le_openComplement_range x i)
          (tildeMapApp (openComplement (Ideal.span (Set.range x))) φ
            (globalCechZeroEquivTilde x M a)))) =
    tildeBasicOpenEquivLocalized (x i) N (LocalizedModule.map (.powers (x i)) φ
      (globalCechZeroCoord x M i a))
  rw [LinearEquiv.apply_symm_apply, tildeRes_tildeMapApp]
  have hcoord : tildeRes M (basicOpen_le_openComplement_range x i)
      (globalCechZeroEquivTilde x M a) =
      tildeBasicOpenEquivLocalized (x i) M (globalCechZeroCoord x M i a) :=
    map_globalCechZeroEquivTilde x M i a
  rw [hcoord]
  exact tildeBasicOpenEquivLocalized_natural (x i) φ (globalCechZeroCoord x M i a)

/-- Canonical `R`-linear isomorphism `\varprojlim_{y ∈ J} M_y ≃ₗ[R] \tilde{M}(U)` obtained by
composing `\sigma_M` with `globalCechZeroEquivTilde`. -/
def locInvLimEquivTilde {k : ℕ} (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M] :
    locInvLim (Ideal.span (Set.range x)) M ≃ₗ[R]
      ((modulesSpecToSheaf (R := CommRingCat.of R)).obj (tilde (ModuleCat.of R M))).presheaf.obj
        (.op (toSpecOpen (openComplement (Ideal.span (Set.range x))))) :=
  (invLimSigmaEquiv x M).trans (globalCechZeroEquivTilde x M)

/-- Definitional expansion of `locInvLimEquivTilde`. -/
theorem locInvLimEquivTilde_def {k : ℕ} (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] :
    locInvLimEquivTilde x M = (invLimSigmaEquiv x M).trans (globalCechZeroEquivTilde x M) := by
  rfl

/-- Evaluation of `locInvLimEquivTilde` factors through `globalCechZeroEquivTilde` and
`invLimSigma`. -/
@[simp]
theorem locInvLimEquivTilde_apply {k : ℕ} (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] (f : locInvLim (Ideal.span (Set.range x)) M) :
    locInvLimEquivTilde x M f = globalCechZeroEquivTilde x M (invLimSigma x M f) := by
  simp [locInvLimEquivTilde]

/-- Restricting `locInvLimEquivTilde x M f` to `D(x_i)` recovers the projection of `f` at `x_i`. -/
theorem map_locInvLimEquivTilde {k : ℕ} (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M]
    (i : Fin k) (f : locInvLim (Ideal.span (Set.range x)) M) :
    (((modulesSpecToSheaf (R := CommRingCat.of R)).obj (tilde (ModuleCat.of R M))).presheaf.map
        (homOfLE ((toSpecOpen_le_iff _ _).mpr (basicOpen_le_openComplement_of_mem
          (Ideal.subset_span (Set.mem_range_self i))))).op)
        (locInvLimEquivTilde x M f) =
      tildeBasicOpenEquivLocalized (x i) M
        (locInvLimProj (Ideal.span (Set.range x)) M
          ⟨x i, Ideal.subset_span (Set.mem_range_self i)⟩ f) := by
  rw [locInvLimEquivTilde_apply, map_globalCechZeroEquivTilde, globalCechZeroCoord_invLimSigma]

end CorollaryOne

/-! ### Deligne's Formula: Ideal Transform and Associated Sheaf Sections -/

section DeligneFormula

open AlgebraicGeometry

variable {R : Type u} [CommRing R]

/-- Canonical `R`-linear comparison map
`D_J(M) →ₗ[R] \tilde{M}(U)` (`U = Spec R \ V(J)`) obtained by composing `\rho_M` with the
isomorphism `\check{D}^0_x(M) ≃ₗ[R] \tilde{M}(U)` of Corollary . -/
def deligneComparisonMap {k : ℕ} (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M] :
    (Ideal.span (Set.range x)).idealTransform M →ₗ[R]
      ((modulesSpecToSheaf (R := CommRingCat.of R)).obj (tilde (ModuleCat.of R M))).presheaf.obj
        (.op (toSpecOpen (openComplement (Ideal.span (Set.range x))))) :=
  (globalCechZeroEquivTilde x M).toLinearMap.comp (cechRho x M)

/-- Definitional expansion of `deligneComparisonMap`. -/
theorem deligneComparisonMap_def {k : ℕ} (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] :
    deligneComparisonMap x M = (globalCechZeroEquivTilde x M).toLinearMap.comp (cechRho x M) := by
  rfl

/-- Evaluation of `deligneComparisonMap`. -/
@[simp]
theorem deligneComparisonMap_apply {k : ℕ} (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] (z : (Ideal.span (Set.range x)).idealTransform M) :
    deligneComparisonMap x M z = globalCechZeroEquivTilde x M (cechRho x M z) := by
  rfl

/-- `deligneComparisonMap` is injective for every finite sequence `x` and `R`-module `M`. -/
theorem injective_deligneComparisonMap {k : ℕ} (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] :
    Function.Injective (deligneComparisonMap x M) :=
  (globalCechZeroEquivTilde x M).injective.comp (injective_cechRho x M)

/-- `deligneComparisonMap x M` is bijective iff `\check{H}^1_x(D_J(M)) = 0`. -/
theorem bijective_deligneComparisonMap_iff {k : ℕ} (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] :
    Function.Bijective (deligneComparisonMap x M) ↔
      Subsingleton (cechCohomology x ((Ideal.span (Set.range x)).idealTransform M) 1) := by
  rw [← prop4_bijective_cechRho_iff x M]
  exact ⟨fun h ↦ by
    have h1 := ((globalCechZeroEquivTilde x M).symm.bijective).comp h
    convert h1 using 1
    ext z; simp [deligneComparisonMap],
    fun h ↦ (globalCechZeroEquivTilde x M).bijective.comp h⟩

/-- **Deligne's formula for weakly secant sequences** (Introduction, Theorem ,
and Corollary ): whenever `x : Fin k → R` is weakly secant, there is a canonical
`R`-linear isomorphism `D_J(M) ≃ₗ[R] \tilde{M}(U)`. -/
def deligneFormulaEquiv {k : ℕ} {x : Fin k → R} (hx : IsWeaklySecant x) (M : Type u)
    [AddCommGroup M] [Module R M] :
    (Ideal.span (Set.range x)).idealTransform M ≃ₗ[R]
      ((modulesSpecToSheaf (R := CommRingCat.of R)).obj (tilde (ModuleCat.of R M))).presheaf.obj
        (.op (toSpecOpen (openComplement (Ideal.span (Set.range x))))) :=
  (idealTransformEquivGlobalCechZeroOfIsWeaklySecant hx M).trans (globalCechZeroEquivTilde x M)

/-- Evaluation of `deligneFormulaEquiv`. -/
@[simp]
theorem deligneFormulaEquiv_apply {k : ℕ} {x : Fin k → R} (hx : IsWeaklySecant x) (M : Type u)
    [AddCommGroup M] [Module R M] (z : (Ideal.span (Set.range x)).idealTransform M) :
    deligneFormulaEquiv hx M z = deligneComparisonMap x M z := by
  simp [deligneFormulaEquiv, deligneComparisonMap]

/-- **Classical Noetherian Deligne formula**: over any Noetherian commutative ring `R`, for any
finite generating sequence `x : Fin k → R` of `J = (x_1, …, x_k)R` and any `R`-module `M`,
`D_J(M) ≃ₗ[R] \tilde{M}(Spec R \ V(J))`. -/
def deligneFormulaEquivOfIsNoetherianRing [IsNoetherianRing R] {k : ℕ} (x : Fin k → R)
    (M : Type u) [AddCommGroup M] [Module R M] :
    (Ideal.span (Set.range x)).idealTransform M ≃ₗ[R]
      ((modulesSpecToSheaf (R := CommRingCat.of R)).obj (tilde (ModuleCat.of R M))).presheaf.obj
        (.op (toSpecOpen (openComplement (Ideal.span (Set.range x))))) :=
  deligneFormulaEquiv (isWeaklySecant_of_isNoetherianRing x) M

/-- Evaluation of `deligneFormulaEquivOfIsNoetherianRing`. -/
@[simp]
theorem deligneFormulaEquivOfIsNoetherianRing_apply [IsNoetherianRing R] {k : ℕ} (x : Fin k → R)
    (M : Type u) [AddCommGroup M] [Module R M]
    (z : (Ideal.span (Set.range x)).idealTransform M) :
    deligneFormulaEquivOfIsNoetherianRing x M z = deligneComparisonMap x M z := by
  simp [deligneFormulaEquivOfIsNoetherianRing]

end DeligneFormula

end Papers.arxiv_2406_18185

