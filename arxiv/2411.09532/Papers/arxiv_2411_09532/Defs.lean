module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basdouri Imed, Jean Lerbet, Bouzid Mosbahi,
   "Quasi-Centroids and Quasi-Derivations of low-dimensional Zinbiel algebras",
   arXiv:2411.09532, https://arxiv.org/abs/2411.09532. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Biderivation.Commuting
public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssociative.DeltaDerivation.Basic
public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import PaperLib.RingTheory.RotaBaxter.Tridendriform
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Foundations for Quasi-Centroids and Quasi-Derivations of Zinbiel Algebras

Canonical definitions for Sections 2 and 3 of Basdouri, Lerbet, and Mosbahi
(`arXiv:2411.09532`), built on `ZinbielAlgebra`, `ZinbielHom`, `LinearMap.BilinAlg`,
`TauCeti.derivationLieAlgebra`, `NonAssocRing.centroidSubmodule`,
`NonAssocRing.quasiCentroidSubmodule`, and `NonAssocAlgebra`.

## Main declarations

- `algRing`, `symmetrizedAlgebra`: canonical `NonUnitalNonAssocRing` and commutative associative
  symmetrized ring associated to a `ZinbielAlgebra`.
- `zinbielPower`, `IsZinbielNilpotent`: descending Zinbiel power series `Z^t` and nilpotency.
- `leftMul`, `rightMul`, `zinbielDer`: left/right multiplication operators and the derivation Lie
  algebra (`TauCeti.derivationLieAlgebra`).
- `zinbielCentroid`, `zinbielCentralizer`, `zinbielCenter`, `zinbielQuasiCentroid`,
  `zinbielCentralDeriv`, `zinbielQuasiDer`: centroid, centralizer, annihilator, quasi-centroid,
  central derivations, and quasi-derivations.
- `IsZinbielCharNilpotent`, `IsIndecomposable`, `IsSmallQuasiCentroidIndec`,
  `IsSmallQuasiCentroid`: characteristic nilpotency (of `QDer`), indecomposability, and small
  quasi-centroids.
- `structBil`, `structZinbiel`, `structBasis`, `endMatrixEquiv`, `standing_hypotheses_nonempty`:
  coordinate structure-constant constructors, matrix-representation equivalence, and
  standing-hypothesis non-vacuity witness.

## Source correspondence

- `main.tex` (`arXiv:2411.09532`):
  - Section 2 Definitions (L145–194): algebra, Zinbiel algebra, homomorphism, endomorphism,
    derivation, descending power series `Z^t`.
  - Section 3 Definitions (L342–387, L466–471): centroid, centralizer, quasi-centroid, central
    derivation, quasi-derivation, nilpotency, characteristic nilpotency, indecomposability, and
    small quasi-centroid.

## Formalization notes

None in definitions; see `Papers/arxiv_2411_09532/README.md` (`## Formalization Notes` and
`## Refuted Key Results`) for theorem repairs and standard-axiom refutations.
-/

public section

namespace Papers.arxiv_2411_09532

attribute [local instance 100] LieRing.ofAssociativeRing

section Carrier

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

/-- Canonical `NonUnitalNonAssocRing` wrapper on a `ZinbielAlgebra R A`. -/
abbrev algRing (Z : ZinbielAlgebra R A) : Type _ :=
  LinearMap.BilinAlg Z.prec

/-- Canonical `NonUnitalCommRing` wrapper on the symmetrized product `x ≺ y + y ≺ x` of `Z`. -/
abbrev symmetrizedAlgebra (Z : ZinbielAlgebra R A) : Type _ :=
  LinearMap.BilinAlg Z.totalMul

instance instMulCommSymmetrizedAlgebra (Z : ZinbielAlgebra R A) :
    NonUnitalCommRing (symmetrizedAlgebra Z) where
  mul_assoc x y z := by
    ext
    exact Z.totalMul_assoc x.val y.val z.val
  mul_comm x y := by
    ext
    exact Z.totalMul_comm x.val y.val

/-- The Zinbiel identity on `algRing Z`: `(p * q) * r = p * (q * r + r * q)`. -/
theorem zinbiel_mul_assoc_symm (Z : ZinbielAlgebra R A) (p q r : algRing Z) :
    (p * q) * r = p * (q * r + r * q) := by
  ext
  exact Z.prec_prec p.val q.val r.val

/-- Bundled Zinbiel isomorphism between `Z₁` and `Z₂`. -/
abbrev ZinbielEquiv (Z₁ : ZinbielAlgebra R A) (Z₂ : ZinbielAlgebra R B) : Type _ :=
  algRing Z₁ ≃ₙₐ[R] algRing Z₂

/-- Converts a `ZinbielHom Z₁ Z₂` to a non-unital `R`-algebra homomorphism `algRing Z₁ →ₙₐ[R]
algRing Z₂`. -/
def zinbielHomToAlgHom {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (f : ZinbielHom Z₁ Z₂) : algRing Z₁ →ₙₐ[R] algRing Z₂ where
  toFun x := LinearMap.toBilinAlg Z₂.prec (f x.val)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp

@[simp]
theorem zinbielHomToAlgHom_apply {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (f : ZinbielHom Z₁ Z₂) (x : algRing Z₁) :
    (zinbielHomToAlgHom f x).val = f x.val := (rfl)

end Carrier

section DescentAndOps

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Descending Zinbiel power series `Z^1 = Z`, `Z^{t+1} = Z · Z^t` for `t ≥ 1`. -/
def zinbielPower (Z : ZinbielAlgebra R A) : ℕ → Submodule R (algRing Z)
  | 0 => ⊤
  | 1 => ⊤
  | t + 2 => NonAssocAlgebra.mulSubmodule R (⊤ : Submodule R (algRing Z))
      (zinbielPower Z (t + 1))

@[simp]
theorem zinbielPower_zero (Z : ZinbielAlgebra R A) : zinbielPower Z 0 = ⊤ := (rfl)

@[simp]
theorem zinbielPower_one (Z : ZinbielAlgebra R A) : zinbielPower Z 1 = ⊤ := (rfl)

theorem zinbielPower_succ_of_pos (Z : ZinbielAlgebra R A) {t : ℕ} (ht : 1 ≤ t) :
    zinbielPower Z (t + 1) =
      NonAssocAlgebra.mulSubmodule R (⊤ : Submodule R (algRing Z)) (zinbielPower Z t) := by
  cases t with
  | zero => exact (Nat.not_succ_le_zero 0 ht).elim
  | succ m => rfl

/-- Left multiplication operator `L_p(q) = p * q` on `algRing Z`. -/
def leftMul (Z : ZinbielAlgebra R A) (p : algRing Z) : Module.End R (algRing Z) :=
  LinearMap.mulLeft R p

theorem leftMul_def (Z : ZinbielAlgebra R A) (p : algRing Z) :
    leftMul Z p = LinearMap.mulLeft R p := (rfl)

@[simp]
theorem leftMul_apply (Z : ZinbielAlgebra R A) (p q : algRing Z) :
    leftMul Z p q = p * q := (rfl)

/-- Right multiplication operator `R_p(q) = q * p` on `algRing Z`. -/
def rightMul (Z : ZinbielAlgebra R A) (p : algRing Z) : Module.End R (algRing Z) :=
  LinearMap.mulRight R p

theorem rightMul_def (Z : ZinbielAlgebra R A) (p : algRing Z) :
    rightMul Z p = LinearMap.mulRight R p := (rfl)

@[simp]
theorem rightMul_apply (Z : ZinbielAlgebra R A) (p q : algRing Z) :
    rightMul Z p q = q * p := (rfl)

/-- The Lie algebra of derivations `Der(Z)` of a Zinbiel algebra `Z`. -/
abbrev zinbielDer (Z : ZinbielAlgebra R A) : LieSubalgebra R (Module.End R (algRing Z)) :=
  TauCeti.derivationLieAlgebra R (algRing Z)

theorem mem_zinbielDer_iff (Z : ZinbielAlgebra R A) {d : Module.End R (algRing Z)} :
    d ∈ zinbielDer Z ↔ ∀ p q : algRing Z, d (p * q) = d p * q + p * d q :=
  TauCeti.mem_derivationLieAlgebra

end DescentAndOps

section SecThreeDefs

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The centroid `Γ(Z)` of a Zinbiel algebra `Z`. -/
abbrev zinbielCentroid (Z : ZinbielAlgebra R A) : Submodule R (Module.End R (algRing Z)) :=
  NonAssocRing.centroidSubmodule R (algRing Z)

/-- The centralizer `C_Z(W) = {p ∈ Z | ∀ w ∈ W, p * w = 0 ∧ w * p = 0}` of a subset `W`. -/
def zinbielCentralizer (Z : ZinbielAlgebra R A) (W : Set (algRing Z)) :
    Submodule R (algRing Z) where
  carrier := {p | ∀ w ∈ W, p * w = 0 ∧ w * p = 0}
  zero_mem' w _ := by simp
  add_mem' {a b} ha hb w hw := by
    obtain ⟨ha1, ha2⟩ := ha w hw
    obtain ⟨hb1, hb2⟩ := hb w hw
    simp [add_mul, mul_add, ha1, ha2, hb1, hb2]
  smul_mem' r a ha w hw := by
    obtain ⟨ha1, ha2⟩ := ha w hw
    simp [smul_mul_assoc, mul_smul_comm, ha1, ha2]

theorem zinbielCentralizer_def (Z : ZinbielAlgebra R A) (W : Set (algRing Z)) :
    (zinbielCentralizer Z W : Set (algRing Z)) = {p | ∀ w ∈ W, p * w = 0 ∧ w * p = 0} := (rfl)

@[simp]
theorem mem_zinbielCentralizer_iff (Z : ZinbielAlgebra R A) (W : Set (algRing Z))
    {p : algRing Z} :
    p ∈ zinbielCentralizer Z W ↔ ∀ w ∈ W, p * w = 0 ∧ w * p = 0 := (Iff.rfl)

/-- The annihilator (center) `C(Z) = C_Z(Z)` of a Zinbiel algebra `Z`. -/
abbrev zinbielCenter (Z : ZinbielAlgebra R A) : Submodule R (algRing Z) :=
  NonAssocAlgebra.annihilator R (algRing Z)

theorem zinbielCentralizer_univ (Z : ZinbielAlgebra R A) :
    zinbielCentralizer Z Set.univ = zinbielCenter Z := by
  ext p
  simp [NonAssocAlgebra.mem_annihilator_iff]

/-- The quasi-centroid `QΓ(Z)` of a Zinbiel algebra `Z`. -/
abbrev zinbielQuasiCentroid (Z : ZinbielAlgebra R A) :
    Submodule R (Module.End R (algRing Z)) :=
  PaperLib.NonAssocRing.quasiCentroidSubmodule R (algRing Z)

/-- Predicate asserting `φ` is a central derivation of `Z`: `φ p * q = 0` and `p * φ q = 0`. -/
def IsCentralDeriv (Z : ZinbielAlgebra R A) (φ : Module.End R (algRing Z)) : Prop :=
  ∀ p q : algRing Z, φ p * q = 0 ∧ p * φ q = 0

theorem isCentralDeriv_def (Z : ZinbielAlgebra R A) (φ : Module.End R (algRing Z)) :
    IsCentralDeriv Z φ = ∀ p q : algRing Z, φ p * q = 0 ∧ p * φ q = 0 := (rfl)

@[simp]
theorem isCentralDeriv_iff (Z : ZinbielAlgebra R A) {φ : Module.End R (algRing Z)} :
    IsCentralDeriv Z φ ↔ ∀ p q : algRing Z, φ p * q = 0 ∧ p * φ q = 0 := (Iff.rfl)

/-- The submodule `C_d(Z)` of central derivations of a Zinbiel algebra `Z`. -/
def zinbielCentralDeriv (Z : ZinbielAlgebra R A) :
    Submodule R (Module.End R (algRing Z)) where
  carrier := {φ | IsCentralDeriv Z φ}
  zero_mem' _ _ := by simp
  add_mem' {φ ψ} hφ hψ p q := by
    obtain ⟨hφ1, hφ2⟩ := hφ p q
    obtain ⟨hψ1, hψ2⟩ := hψ p q
    simp [add_mul, mul_add, hφ1, hφ2, hψ1, hψ2]
  smul_mem' r φ hφ p q := by
    obtain ⟨h1, h2⟩ := hφ p q
    simp [smul_mul_assoc, mul_smul_comm, h1, h2]

theorem zinbielCentralDeriv_def (Z : ZinbielAlgebra R A) :
    (zinbielCentralDeriv Z : Set (Module.End R (algRing Z))) = {φ | IsCentralDeriv Z φ} := (rfl)

@[simp]
theorem mem_zinbielCentralDeriv_iff (Z : ZinbielAlgebra R A) {φ : Module.End R (algRing Z)} :
    φ ∈ zinbielCentralDeriv Z ↔ IsCentralDeriv Z φ := (Iff.rfl)

theorem mem_zinbielCentralDeriv_iff_mem_center (Z : ZinbielAlgebra R A)
    {φ : Module.End R (algRing Z)} :
    φ ∈ zinbielCentralDeriv Z ↔ ∀ p : algRing Z, φ p ∈ zinbielCenter Z := by
  simp only [mem_zinbielCentralDeriv_iff, isCentralDeriv_iff, NonAssocAlgebra.mem_annihilator_iff]
  exact ⟨fun h p q ↦ ⟨(h p q).1, (h q p).2⟩, fun h p q ↦ ⟨(h p q).1, (h q p).2⟩⟩

/-- Predicate asserting `d` is a quasi-derivation of `Z`: there exists `d'` with
`d p * q + p * d q = d' (p * q)` for all `p, q`. -/
def IsQuasiDeriv (Z : ZinbielAlgebra R A) (d : Module.End R (algRing Z)) : Prop :=
  ∃ d' : Module.End R (algRing Z), ∀ p q : algRing Z, d p * q + p * d q = d' (p * q)

theorem isQuasiDeriv_def (Z : ZinbielAlgebra R A) (d : Module.End R (algRing Z)) :
    IsQuasiDeriv Z d = ∃ d' : Module.End R (algRing Z),
      ∀ p q : algRing Z, d p * q + p * d q = d' (p * q) := (rfl)

@[simp]
theorem isQuasiDeriv_iff (Z : ZinbielAlgebra R A) {d : Module.End R (algRing Z)} :
    IsQuasiDeriv Z d ↔ ∃ d' : Module.End R (algRing Z),
      ∀ p q : algRing Z, d p * q + p * d q = d' (p * q) := (Iff.rfl)

private theorem isQuasiDeriv_lie_aux (Z : ZinbielAlgebra R A)
    {d₁ d₂ : Module.End R (algRing Z)} (h₁ : IsQuasiDeriv Z d₁) (h₂ : IsQuasiDeriv Z d₂) :
    IsQuasiDeriv Z ⁅d₁, d₂⁆ := by
  rcases h₁ with ⟨d₁', h₁⟩
  rcases h₂ with ⟨d₂', h₂⟩
  refine ⟨⁅d₁', d₂'⁆, fun p q ↦ ?_⟩
  have c₁ := h₁ (d₂ p) q
  have c₂ := h₁ p (d₂ q)
  have c₃ := h₂ (d₁ p) q
  have c₄ := h₂ p (d₁ q)
  have h12 : d₁' (d₂' (p * q)) = d₁' (d₂ p * q + p * d₂ q) := by rw [h₂ p q]
  have h21 : d₂' (d₁' (p * q)) = d₂' (d₁ p * q + p * d₁ q) := by rw [h₁ p q]
  simp only [Ring.lie_def, _root_.mul_apply_eq_comp, LinearMap.sub_apply]
  rw [h12, h21, map_add, map_add, ← c₁, ← c₂, ← c₃, ← c₄]
  simp only [sub_mul, mul_sub]
  abel

/-- The Lie subalgebra `QDer(Z)` of quasi-derivations of a Zinbiel algebra `Z`. -/
def zinbielQuasiDer (Z : ZinbielAlgebra R A) :
    LieSubalgebra R (Module.End R (algRing Z)) where
  carrier := {d | IsQuasiDeriv Z d}
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  add_mem' {d₁ d₂} h₁ h₂ := by
    rcases h₁ with ⟨d₁', h₁⟩
    rcases h₂ with ⟨d₂', h₂⟩
    refine ⟨d₁' + d₂', fun p q ↦ ?_⟩
    simp only [LinearMap.add_apply, add_mul, mul_add]
    rw [← h₁ p q, ← h₂ p q]
    abel
  smul_mem' r d hd := by
    rcases hd with ⟨d', hd⟩
    refine ⟨r • d', fun p q ↦ ?_⟩
    simp only [LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, ← smul_add, hd p q]
  lie_mem' h₁ h₂ := isQuasiDeriv_lie_aux Z h₁ h₂

theorem zinbielQuasiDer_def (Z : ZinbielAlgebra R A) :
    (zinbielQuasiDer Z : Set (Module.End R (algRing Z))) = {d | IsQuasiDeriv Z d} := (rfl)

@[simp]
theorem mem_zinbielQuasiDer_iff (Z : ZinbielAlgebra R A) {d : Module.End R (algRing Z)} :
    d ∈ zinbielQuasiDer Z ↔ IsQuasiDeriv Z d := (Iff.rfl)

/-- Every derivation is a quasi-derivation (taking `d' = d`). -/
theorem zinbielDer_le_zinbielQuasiDer (Z : ZinbielAlgebra R A) :
    (zinbielDer Z).toSubmodule ≤ (zinbielQuasiDer Z).toSubmodule := by
  intro d hd
  refine ⟨d, fun p q ↦ ?_⟩
  exact ((mem_zinbielDer_iff Z).mp hd p q).symm

/-- The identity map is always a quasi-derivation (taking `d' = 2 • id`). -/
theorem id_mem_zinbielQuasiDer (Z : ZinbielAlgebra R A) :
    (LinearMap.id : Module.End R (algRing Z)) ∈ zinbielQuasiDer Z :=
  ⟨(2 : R) • (LinearMap.id : Module.End R (algRing Z)), fun p q ↦ by
    simp only [LinearMap.id_apply, LinearMap.add_apply, two_smul]⟩

/-- Nilpotency of a Zinbiel algebra `Z`: `∃ s ≥ 1, Z^s = ⊥`. -/
def IsZinbielNilpotent (Z : ZinbielAlgebra R A) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ zinbielPower Z s = ⊥

theorem isZinbielNilpotent_def (Z : ZinbielAlgebra R A) :
    IsZinbielNilpotent Z = ∃ s : ℕ, 1 ≤ s ∧ zinbielPower Z s = ⊥ := (rfl)

@[simp]
theorem isZinbielNilpotent_iff (Z : ZinbielAlgebra R A) :
    IsZinbielNilpotent Z ↔ ∃ s : ℕ, 1 ≤ s ∧ zinbielPower Z s = ⊥ := (Iff.rfl)

private theorem mulSubmodule_lowerPower_le_zinbielPower (Z : ZinbielAlgebra R A) :
    ∀ k : ℕ, 1 ≤ k →
      ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j = k + 1 →
        NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.lowerPower R (algRing Z) i)
          (NonAssocAlgebra.lowerPower R (algRing Z) j) ≤ zinbielPower Z (k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih_k =>
    intro hk i
    have hle_self : ∀ m : ℕ, 1 ≤ m → m ≤ k →
        NonAssocAlgebra.lowerPower R (algRing Z) m ≤ zinbielPower Z m := by
      intro m hm1 hmk
      rcases eq_or_lt_of_le hm1 with hm_eq | hm2
      · rw [← hm_eq, NonAssocAlgebra.lowerPower_one, zinbielPower_one]
      · have hm_sub : m - 1 + 1 = m := by omega
        rw [NonAssocAlgebra.lowerPower_eq_iSup R (algRing Z) hm2]
        refine iSup₂_le fun a ha ↦ ?_
        rw [Finset.mem_Ico] at ha
        simpa only [hm_sub] using
          ih_k (m - 1) (by omega) (by omega) a (m - a) ha.1 (by omega) (by omega)
    induction i using Nat.strong_induction_on with
    | ind i ih_i =>
      intro j hi hj hij
      rcases eq_or_lt_of_le hi with hi1 | hi2
      · rw [← hi1]
        have hjk : j = k := by omega
        rw [hjk, NonAssocAlgebra.lowerPower_one, zinbielPower_succ_of_pos Z hk]
        exact NonAssocAlgebra.mulSubmodule_mono le_rfl (hle_self k hk le_rfl)
      · rw [NonAssocAlgebra.mulSubmodule_le_iff]
        intro u hu v hv
        rw [NonAssocAlgebra.lowerPower_eq_iSup R (algRing Z) hi2, iSup_subtype'] at hu
        induction hu using Submodule.iSup_induction' with
        | mem a w hw =>
          have ha := Finset.mem_Ico.mp a.2
          refine Submodule.span_induction (p := fun w _ ↦ w * v ∈ zinbielPower Z (k + 1))
            ?_ (by simp)
            (fun w₁ w₂ _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
            (fun r w _ h ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h) hw
          rintro _ ⟨x, hx, y, hy, rfl⟩
          rw [zinbiel_mul_assoc_symm Z x y v]
          have h_yz : y * v ∈ NonAssocAlgebra.lowerPower R (algRing Z) (i - a.1 + j) :=
            NonAssocAlgebra.mul_mem_lowerPower (by omega) hj hy hv
          have h_zy : v * y ∈ NonAssocAlgebra.lowerPower R (algRing Z) (j + (i - a.1)) :=
            NonAssocAlgebra.mul_mem_lowerPower hj (by omega) hv hy
          have h_eq : j + (i - a.1) = i - a.1 + j := by omega
          rw [h_eq] at h_zy
          have h_sub := ih_i a.1 ha.2 (i - a.1 + j) ha.1 (by omega) (by omega)
          exact h_sub (NonAssocAlgebra.mul_mem_mulSubmodule hx (Submodule.add_mem _ h_yz h_zy))
        | zero => simp
        | add w₁ w₂ _ _ h₁ h₂ =>
          rw [add_mul]
          exact Submodule.add_mem _ h₁ h₂

/-- For every `k ≥ 1`, `zinbielPower Z k` coincides with `NonAssocAlgebra.lowerPower`. -/
theorem zinbielPower_eq_lowerPower (Z : ZinbielAlgebra R A) {k : ℕ} (hk : 1 ≤ k) :
    zinbielPower Z k = NonAssocAlgebra.lowerPower R (algRing Z) k := by
  induction k with
  | zero => exact (Nat.not_succ_le_zero 0 hk).elim
  | succ m ih =>
    cases m with
    | zero => rw [zinbielPower_one, NonAssocAlgebra.lowerPower_one]
    | succ n =>
      have hm : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      refine le_antisymm ?_ ?_
      · rw [zinbielPower_succ_of_pos Z hm, ih hm]
        rw [NonAssocAlgebra.lowerPower_eq_iSup R (algRing Z) (k := n + 2) (by omega)]
        refine le_iSup_of_le (1 : ℕ)
          (le_iSup_of_le (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) ?_)
        rw [NonAssocAlgebra.lowerPower_one, show n + 2 - 1 = n + 1 by omega]
      · rw [NonAssocAlgebra.lowerPower_eq_iSup R (algRing Z) (k := n + 2) (by omega)]
        refine iSup₂_le fun i hi ↦ ?_
        rw [Finset.mem_Ico] at hi
        exact mulSubmodule_lowerPower_le_zinbielPower Z (n + 1) hm i (n + 2 - i)
          hi.1 (by omega) (by omega)

/-- `IsZinbielNilpotent Z` coincides with `NonAssocAlgebra.IsNilpotent R (algRing Z)`. -/
theorem isZinbielNilpotent_iff_nonAssoc (Z : ZinbielAlgebra R A) :
    IsZinbielNilpotent Z ↔ NonAssocAlgebra.IsNilpotent R (algRing Z) := by
  rw [isZinbielNilpotent_iff, NonAssocAlgebra.isNilpotent_iff]
  constructor
  · rintro ⟨s, hs, h0⟩
    exact ⟨s, hs, by rw [← zinbielPower_eq_lowerPower Z hs, h0]⟩
  · rintro ⟨s, hs, h0⟩
    exact ⟨s, hs, by rw [zinbielPower_eq_lowerPower Z hs, h0]⟩

/-- Characteristic nilpotency of `Z` in the sense of Definition 3.7: `QDer(Z)` is a nilpotent Lie
algebra. -/
def IsZinbielCharNilpotent (Z : ZinbielAlgebra R A) : Prop :=
  LieRing.IsNilpotent (zinbielQuasiDer Z)

theorem isZinbielCharNilpotent_def (Z : ZinbielAlgebra R A) :
    IsZinbielCharNilpotent Z = LieRing.IsNilpotent (zinbielQuasiDer Z) := (rfl)

@[simp]
theorem isZinbielCharNilpotent_iff (Z : ZinbielAlgebra R A) :
    IsZinbielCharNilpotent Z ↔ LieRing.IsNilpotent (zinbielQuasiDer Z) := (Iff.rfl)

/-- Two-sided ideal predicate for a `ZinbielAlgebra` `Z`. -/
abbrev IsZinbielIdeal (Z : ZinbielAlgebra R A) (I : Submodule R (algRing Z)) : Prop :=
  NonAssocAlgebra.IsTwoSidedIdealSubmodule R I

/-- Restriction of `Z` to a two-sided ideal `I`. -/
def idealZinbiel (Z : ZinbielAlgebra R A) {I : Submodule R (algRing Z)}
    (hI : IsZinbielIdeal Z I) : ZinbielAlgebra R I where
  prec :=
    { toFun x :=
        { toFun y := ⟨x.1 * y.1, hI.1 x.1 y.1 y.2⟩
          map_add' y₁ y₂ := by ext; simp [mul_add]
          map_smul' r y := by ext; simp [mul_smul_comm] }
      map_add' x₁ x₂ := by ext y; simp [add_mul]
      map_smul' r x := by ext y; simp [smul_mul_assoc] }
  prec_prec' x y z := Subtype.ext (zinbiel_mul_assoc_symm Z x.1 y.1 z.1)

@[simp]
theorem idealZinbiel_prec_apply (Z : ZinbielAlgebra R A) {I : Submodule R (algRing Z)}
    (hI : IsZinbielIdeal Z I) (x y : I) :
    ((idealZinbiel Z hI).prec x y : algRing Z) = x.1 * y.1 := (rfl)

theorem idealZinbiel_mul_val (Z : ZinbielAlgebra R A) {I : Submodule R (algRing Z)}
    (hI : IsZinbielIdeal Z I) (x y : algRing (idealZinbiel Z hI)) :
    (x * y).val.1 = x.val.1 * y.val.1 := (rfl)

/-- Indecomposability of a Zinbiel algebra `Z`: no decomposition into two nontrivial ideals. -/
def IsIndecomposable (Z : ZinbielAlgebra R A) : Prop :=
  ¬ ∃ U V : Submodule R (algRing Z),
    IsZinbielIdeal Z U ∧ IsZinbielIdeal Z V ∧ U ≠ ⊥ ∧ V ≠ ⊥ ∧ IsCompl U V

theorem isIndecomposable_def (Z : ZinbielAlgebra R A) :
    IsIndecomposable Z = ¬ ∃ U V : Submodule R (algRing Z),
      IsZinbielIdeal Z U ∧ IsZinbielIdeal Z V ∧ U ≠ ⊥ ∧ V ≠ ⊥ ∧ IsCompl U V := (rfl)

@[simp]
theorem isIndecomposable_iff (Z : ZinbielAlgebra R A) :
    IsIndecomposable Z ↔ ¬ ∃ U V : Submodule R (algRing Z),
      IsZinbielIdeal Z U ∧ IsZinbielIdeal Z V ∧ U ≠ ⊥ ∧ V ≠ ⊥ ∧ IsCompl U V := (Iff.rfl)

/-- Small quasi-centroid condition for an indecomposable Zinbiel algebra: `QΓ(Z)` is generated by
central derivations `C_d(Z)` and scalar multiples of the identity. -/
def IsSmallQuasiCentroidIndec (Z : ZinbielAlgebra R A) : Prop :=
  zinbielQuasiCentroid Z ≤ zinbielCentralDeriv Z ⊔ Submodule.span R {LinearMap.id}

theorem isSmallQuasiCentroidIndec_def (Z : ZinbielAlgebra R A) :
    IsSmallQuasiCentroidIndec Z =
      (zinbielQuasiCentroid Z ≤ zinbielCentralDeriv Z ⊔ Submodule.span R {LinearMap.id}) := (rfl)

@[simp]
theorem isSmallQuasiCentroidIndec_iff (Z : ZinbielAlgebra R A) :
    IsSmallQuasiCentroidIndec Z ↔
      zinbielQuasiCentroid Z ≤ zinbielCentralDeriv Z ⊔ Submodule.span R {LinearMap.id} :=
  (Iff.rfl)

/-- General small quasi-centroid condition (Definition 3.15): for every internal direct-sum
decomposition `Z = ⨁ i, U_i` into nonzero indecomposable ideals, each factor has small `QΓ`. -/
def IsSmallQuasiCentroid (Z : ZinbielAlgebra R A) : Prop :=
  ∀ (m : ℕ) (U : Fin m → Submodule R (algRing Z)) (hI : ∀ i, IsZinbielIdeal Z (U i)),
    (∀ i, U i ≠ ⊥) → (∀ i, IsIndecomposable (idealZinbiel Z (hI i))) →
      iSupIndep U → ⨆ i, U i = ⊤ →
        ∀ i, IsSmallQuasiCentroidIndec (idealZinbiel Z (hI i))

theorem isSmallQuasiCentroid_def (Z : ZinbielAlgebra R A) :
    IsSmallQuasiCentroid Z =
      (∀ (m : ℕ) (U : Fin m → Submodule R (algRing Z)) (hI : ∀ i, IsZinbielIdeal Z (U i)),
        (∀ i, U i ≠ ⊥) → (∀ i, IsIndecomposable (idealZinbiel Z (hI i))) →
          iSupIndep U → ⨆ i, U i = ⊤ →
            ∀ i, IsSmallQuasiCentroidIndec (idealZinbiel Z (hI i))) := (rfl)

@[simp]
theorem isSmallQuasiCentroid_iff (Z : ZinbielAlgebra R A) :
    IsSmallQuasiCentroid Z ↔
      ∀ (m : ℕ) (U : Fin m → Submodule R (algRing Z)) (hI : ∀ i, IsZinbielIdeal Z (U i)),
        (∀ i, U i ≠ ⊥) → (∀ i, IsIndecomposable (idealZinbiel Z (hI i))) →
          iSupIndep U → ⨆ i, U i = ⊤ →
            ∀ i, IsSmallQuasiCentroidIndec (idealZinbiel Z (hI i)) := (Iff.rfl)

private def topIdealLinearEquiv (Z : ZinbielAlgebra R A) :
    algRing (idealZinbiel Z (NonAssocAlgebra.isTwoSidedIdealSubmodule_top R)) ≃ₗ[R] algRing Z where
  toFun x := x.1.1
  invFun x := ⟨⟨x, Submodule.mem_top⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem topIdealLinearEquiv_apply (Z : ZinbielAlgebra R A)
    (x : algRing (idealZinbiel Z (NonAssocAlgebra.isTwoSidedIdealSubmodule_top R))) :
    topIdealLinearEquiv Z x = x.1.1 := (rfl)

private theorem topIdealLinearEquiv_symm_apply (Z : ZinbielAlgebra R A) (x : algRing Z) :
    (topIdealLinearEquiv Z).symm x = ⟨⟨x, Submodule.mem_top⟩⟩ := (rfl)

private theorem idealZinbiel_top_iso_small (Z : ZinbielAlgebra R A)
    (h : IsSmallQuasiCentroidIndec (idealZinbiel Z
      (NonAssocAlgebra.isTwoSidedIdealSubmodule_top R))) :
    IsSmallQuasiCentroidIndec Z := by
  intro φ hφ
  let e := topIdealLinearEquiv Z
  let φ' : Module.End R
      (algRing (idealZinbiel Z (NonAssocAlgebra.isTwoSidedIdealSubmodule_top R))) :=
    e.symm.conj φ
  have hφ' : φ' ∈ zinbielQuasiCentroid
      (idealZinbiel Z (NonAssocAlgebra.isTwoSidedIdealSubmodule_top R)) := by
    rw [PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff,
      PaperLib.NonAssocRing.isQuasiCentroidMap_iff]
    intro x y
    refine LinearMap.BilinAlg.ext (Subtype.ext ?_)
    exact (PaperLib.NonAssocRing.isQuasiCentroidMap_iff.mp
      (PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff.mp hφ)) x.1.1 y.1.1
  rcases Submodule.mem_sup.mp (h hφ') with ⟨ψ, hψ, θ, hθ, hsum⟩
  rw [Submodule.mem_span_singleton] at hθ
  rcases hθ with ⟨c, rfl⟩
  refine Submodule.mem_sup.mpr ⟨e.conj ψ, ?_, c • LinearMap.id,
    Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _)), ?_⟩
  · rw [mem_zinbielCentralDeriv_iff, isCentralDeriv_iff]
    intro p q
    have h1 := ((mem_zinbielCentralDeriv_iff _).mp hψ) (e.symm p) (e.symm q)
    exact ⟨congrArg (fun z ↦ z.1.1) h1.1, congrArg (fun z ↦ z.1.1) h1.2⟩
  · refine LinearMap.ext fun p ↦ ?_
    have hp := LinearMap.congr_fun hsum (e.symm p)
    have hp' := congrArg (fun z ↦ z.1.1) hp
    simpa [φ', e, topIdealLinearEquiv_apply, topIdealLinearEquiv_symm_apply,
      LinearEquiv.conj_apply_apply] using hp'

private theorem isSmallQuasiCentroidIndec_to_top (Z : ZinbielAlgebra R A)
    (h : IsSmallQuasiCentroidIndec Z) :
    IsSmallQuasiCentroidIndec (idealZinbiel Z
      (NonAssocAlgebra.isTwoSidedIdealSubmodule_top R)) := by
  intro φ hφ
  let e := topIdealLinearEquiv Z
  let φ0 : Module.End R (algRing Z) := e.conj φ
  have hφ0 : φ0 ∈ zinbielQuasiCentroid Z := by
    rw [PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff,
      PaperLib.NonAssocRing.isQuasiCentroidMap_iff]
    intro x y
    have h1 := (PaperLib.NonAssocRing.isQuasiCentroidMap_iff.mp
      (PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff.mp hφ)) (e.symm x) (e.symm y)
    exact congrArg (fun z ↦ z.1.1) h1
  rcases Submodule.mem_sup.mp (h hφ0) with ⟨ψ, hψ, θ, hθ, hsum⟩
  rw [Submodule.mem_span_singleton] at hθ
  rcases hθ with ⟨c, rfl⟩
  refine Submodule.mem_sup.mpr ⟨e.symm.conj ψ, ?_, c • LinearMap.id,
    Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _)), ?_⟩
  · rw [mem_zinbielCentralDeriv_iff, isCentralDeriv_iff]
    intro p q
    have h1 := ((mem_zinbielCentralDeriv_iff _).mp hψ) p.1.1 q.1.1
    exact ⟨LinearMap.BilinAlg.ext (Subtype.ext h1.1),
      LinearMap.BilinAlg.ext (Subtype.ext h1.2)⟩
  · refine LinearMap.ext fun p ↦ ?_
    have hp := LinearMap.congr_fun hsum p.1.1
    refine LinearMap.BilinAlg.ext (Subtype.ext ?_)
    simpa [φ0, e, topIdealLinearEquiv_apply, topIdealLinearEquiv_symm_apply,
      LinearEquiv.conj_apply_apply] using hp

/-- For a nonzero indecomposable Zinbiel algebra `Z`, `IsSmallQuasiCentroid Z` is equivalent to
`IsSmallQuasiCentroidIndec Z`. -/
theorem isSmallQuasiCentroid_iff_of_isIndecomposable (Z : ZinbielAlgebra R A)
    [Nontrivial A] (hindec : IsIndecomposable Z) :
    IsSmallQuasiCentroid Z ↔ IsSmallQuasiCentroidIndec Z := by
  have : Nontrivial R := Module.nontrivial R A
  have : Nontrivial (algRing Z) := (LinearMap.toBilinAlg Z.prec).symm.toEquiv.nontrivial
  constructor
  · intro h
    let U : Fin 1 → Submodule R (algRing Z) := fun _ ↦ ⊤
    have hI : ∀ i, IsZinbielIdeal Z (U i) := fun _ ↦ NonAssocAlgebra.isTwoSidedIdealSubmodule_top R
    have hne : ∀ i, U i ≠ ⊥ := fun _ ↦ top_ne_bot
    have hind : ∀ i, IsIndecomposable (idealZinbiel Z (hI i)) := by
      intro _ ⟨U₁, V₁, hU₁, hV₁, hU₁ne, hV₁ne, hcomp⟩
      apply hindec
      let f := topIdealLinearEquiv Z
      refine ⟨U₁.map f.toLinearMap, V₁.map f.toLinearMap, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
        · rcases Submodule.mem_map.mp hx with ⟨x', hx', rfl⟩
          exact Submodule.mem_map.mpr ⟨f.symm a * x', hU₁.1 (f.symm a) x' hx', rfl⟩
        · rcases Submodule.mem_map.mp hx with ⟨x', hx', rfl⟩
          exact Submodule.mem_map.mpr ⟨x' * f.symm a, hU₁.2 x' hx' (f.symm a), rfl⟩
      · refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
        · rcases Submodule.mem_map.mp hx with ⟨x', hx', rfl⟩
          exact Submodule.mem_map.mpr ⟨f.symm a * x', hV₁.1 (f.symm a) x' hx', rfl⟩
        · rcases Submodule.mem_map.mp hx with ⟨x', hx', rfl⟩
          exact Submodule.mem_map.mpr ⟨x' * f.symm a, hV₁.2 x' hx' (f.symm a), rfl⟩
      · simpa using hU₁ne
      · simpa using hV₁ne
      · exact hcomp.map (Submodule.orderIsoMapComap f)
    have hsup : iSupIndep U := fun i ↦ by
      have : (⨆ j ≠ i, U j) = ⊥ := by
        simp only [iSup_eq_bot]
        intro j hji
        exact (hji (Subsingleton.elim j i)).elim
      rw [this]
      exact disjoint_bot_right
    have htop : ⨆ i, U i = ⊤ := ciSup_const
    exact idealZinbiel_top_iso_small Z (h 1 U hI hne hind hsup htop 0)
  · intro h m U hI hne _ hsup htop i
    have h_eq : U i = ⊤ := by
      by_contra hUi_ne
      have hV_ne : (⨆ j ≠ i, U j) ≠ ⊥ := by
        intro hbot
        have htop' : U i = ⊤ := by
          rw [← htop, iSup_split_single U i, hbot, sup_bot_eq]
        exact hUi_ne htop'
      have hVi : IsZinbielIdeal Z (⨆ j ≠ i, U j) := by
        rw [iSup_subtype']
        refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
        · induction hx using Submodule.iSup_induction' with
          | mem j y hy => exact Submodule.mem_iSup_of_mem j ((hI j.1).1 a y hy)
          | zero => simp
          | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
        · induction hx using Submodule.iSup_induction' with
          | mem j y hy => exact Submodule.mem_iSup_of_mem j ((hI j.1).2 y hy a)
          | zero => simp
          | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
      have hcomp : IsCompl (U i) (⨆ j ≠ i, U j) := by
        rw [isCompl_iff]
        refine ⟨hsup i, codisjoint_iff.mpr ?_⟩
        rw [← iSup_split_single U i, htop]
      exact hindec ⟨U i, ⨆ j ≠ i, U j, hI i, hVi, hne i, hV_ne, hcomp⟩
    intro φ hφ
    have htop_small := isSmallQuasiCentroidIndec_to_top Z h
    let e : algRing (idealZinbiel Z (hI i)) ≃ₗ[R]
        algRing (idealZinbiel Z (NonAssocAlgebra.isTwoSidedIdealSubmodule_top R)) :=
      { toFun x := ⟨⟨x.1.1, Submodule.mem_top⟩⟩
        invFun x := ⟨⟨x.1.1, h_eq.symm ▸ Submodule.mem_top⟩⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    let φ' := e.conj φ
    have hφ' : φ' ∈ zinbielQuasiCentroid
        (idealZinbiel Z (NonAssocAlgebra.isTwoSidedIdealSubmodule_top R)) := by
      rw [PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff,
        PaperLib.NonAssocRing.isQuasiCentroidMap_iff]
      intro x y
      refine LinearMap.BilinAlg.ext (Subtype.ext ?_)
      have h1 := (PaperLib.NonAssocRing.isQuasiCentroidMap_iff.mp
        (PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff.mp hφ)) (e.symm x) (e.symm y)
      exact congrArg (fun z ↦ z.1.1) h1
    rcases Submodule.mem_sup.mp (htop_small hφ') with ⟨ψ, hψ, θ, hθ, hsum⟩
    rw [Submodule.mem_span_singleton] at hθ
    rcases hθ with ⟨c, rfl⟩
    refine Submodule.mem_sup.mpr ⟨e.symm.conj ψ, ?_, c • LinearMap.id,
      Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _)), ?_⟩
    · rw [mem_zinbielCentralDeriv_iff, isCentralDeriv_iff]
      intro p q
      have h1 := ((mem_zinbielCentralDeriv_iff _).mp hψ) (e p) (e q)
      exact ⟨LinearMap.BilinAlg.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) h1.1)),
        LinearMap.BilinAlg.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) h1.2))⟩
    · refine LinearMap.ext fun p ↦ ?_
      have hp := LinearMap.congr_fun hsum (e p)
      have hp' := congrArg (fun z ↦ z.1.1) hp
      refine LinearMap.BilinAlg.ext (Subtype.ext ?_)
      simpa [φ', e, LinearEquiv.conj_apply_apply] using hp'

end SecThreeDefs

section MatrixCoords

variable {R : Type*} [CommRing R]

/-- Bilinear multiplication on `Fin n → R` defined by structure constants `γ i j k`
(`(e_i · e_j)_k = γ i j k`). -/
def structBil {n : ℕ} (γ : Fin n → Fin n → Fin n → R) :
    (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) :=
  LinearMap.mk₂ R (fun x y k ↦ ∑ i : Fin n, ∑ j : Fin n, x i * y j * γ i j k)
    (fun x₁ x₂ y ↦ by
      ext k; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun r x y ↦ by
      ext k
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun x y₁ y₂ ↦ by
      ext k
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun r x y ↦ by
      ext k
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_assoc, Finset.mul_sum])

@[simp]
theorem structBil_apply {n : ℕ} (γ : Fin n → Fin n → Fin n → R) (x y : Fin n → R) (k : Fin n) :
    structBil γ x y k = ∑ i : Fin n, ∑ j : Fin n, x i * y j * γ i j k := (rfl)

theorem structBil_basis {n : ℕ} (γ : Fin n → Fin n → Fin n → R) (i j k : Fin n) :
    structBil γ (Pi.single i (1 : R)) (Pi.single j (1 : R)) k = γ i j k := by
  simp only [structBil_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · simp
  · intro a _ hai; simp [hai]
  · simp

private theorem structBil_basis_left {n : ℕ} (γ : Fin n → Fin n → Fin n → R)
    (i : Fin n) (y : Fin n → R) (p : Fin n) :
    structBil γ (Pi.single i (1 : R)) y p = ∑ t : Fin n, y t * γ i t p := by
  simp only [structBil_apply]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun t _ ↦ by simp
  · intro a _ hai; simp [hai]
  · simp

private theorem structBil_basis_right {n : ℕ} (γ : Fin n → Fin n → Fin n → R)
    (x : Fin n → R) (k p : Fin n) :
    structBil γ x (Pi.single k (1 : R)) p = ∑ t : Fin n, x t * γ t k p := by
  simp only [structBil_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hbk; simp [hbk]
  · simp

private theorem structBil_assoc_sum {n : ℕ} (γ : Fin n → Fin n → Fin n → R)
    (x y z : Fin n → R) (p : Fin n) :
    structBil γ (structBil γ x y) z p =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * y j * z k * (∑ t : Fin n, γ i j t * γ t k p) := by
  simp only [structBil_apply]
  have ha : ∀ t k : Fin n,
      (∑ i, ∑ j, x i * y j * γ i j t) * z k * γ t k p =
        ∑ i, ∑ j, x i * y j * z k * (γ i j t * γ t k p) := by
    intro t k
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [ha]
  have hswap1 :
      (∑ t, ∑ k, ∑ i, ∑ j, x i * y j * z k * (γ i j t * γ t k p)) =
        ∑ t, ∑ i, ∑ j, ∑ k, x i * y j * z k * (γ i j t * γ t k p) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [hswap1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm

private theorem structBil_right_term_sum {n : ℕ} (γ : Fin n → Fin n → Fin n → R)
    (x u v : Fin n → R) (p : Fin n) :
    structBil γ x (structBil γ u v) p =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * u j * v k * (∑ t : Fin n, γ i t p * γ j k t) := by
  simp only [structBil_apply]
  have ha : ∀ i t : Fin n,
      x i * (∑ j, ∑ k, u j * v k * γ j k t) * γ i t p =
        ∑ j, ∑ k, x i * u j * v k * (γ i t p * γ j k t) := by
    intro i t
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [ha]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm

private theorem structBil_right_term_swap_sum {n : ℕ} (γ : Fin n → Fin n → Fin n → R)
    (x u v : Fin n → R) (p : Fin n) :
    structBil γ x (structBil γ v u) p =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * u j * v k * (∑ t : Fin n, γ i t p * γ k j t) := by
  rw [structBil_right_term_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : x i * v k * u j = x i * u j * v k := by ring
  rw [h1]

/-- Necessary and sufficient structure-constant condition for `structBil γ` to be a Zinbiel
operation. -/
theorem isZinbielOp_structBil_iff {n : ℕ} (γ : Fin n → Fin n → Fin n → R) :
    IsZinbielOp (structBil γ) ↔
      ∀ i j k p : Fin n,
        ∑ t : Fin n, γ i j t * γ t k p =
          ∑ t : Fin n, γ i t p * (γ j k t + γ k j t) := by
  constructor
  · intro h i j k p
    have hij := congrFun (h (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)) p
    rw [structBil_basis_right] at hij
    simp_rw [structBil_basis] at hij
    rw [structBil_basis_left] at hij
    simp only [Pi.add_apply, structBil_basis] at hij
    refine hij.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
    ring
  · intro h x y z
    ext p
    rw [structBil_assoc_sum, map_add, Pi.add_apply,
      structBil_right_term_sum, structBil_right_term_swap_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine (h i j k p).trans (Finset.sum_congr rfl fun t _ ↦ ?_)
    ring

/-- Constructs a `ZinbielAlgebra R (Fin n → R)` from structure constants `γ` and a proof of
`IsZinbielOp (structBil γ)`. -/
def structZinbiel {n : ℕ} (γ : Fin n → Fin n → Fin n → R) (hγ : IsZinbielOp (structBil γ)) :
    ZinbielAlgebra R (Fin n → R) :=
  ZinbielAlgebra.ofIsZinbielOp (structBil γ) hγ

@[simp]
theorem structZinbiel_prec {n : ℕ} (γ : Fin n → Fin n → Fin n → R)
    (hγ : IsZinbielOp (structBil γ)) :
    (structZinbiel γ hγ).prec = structBil γ := (rfl)

theorem structZinbiel_prec_apply {n : ℕ} (γ : Fin n → Fin n → Fin n → R)
    (hγ : IsZinbielOp (structBil γ)) (x y : Fin n → R) (k : Fin n) :
    (structZinbiel γ hγ).prec x y k = ∑ i : Fin n, ∑ j : Fin n, x i * y j * γ i j k := (rfl)

/-- Standard basis of `algRing Z` for a Zinbiel algebra `Z` on `Fin n → R`. -/
noncomputable def structBasis {n : ℕ} (Z : ZinbielAlgebra R (Fin n → R)) :
    Module.Basis (Fin n) R (algRing Z) :=
  (Pi.basisFun R (Fin n)).map (LinearMap.toBilinAlg Z.prec)

@[simp]
theorem structBasis_val {n : ℕ} (Z : ZinbielAlgebra R (Fin n → R)) (i : Fin n) :
    (structBasis Z i).val = Pi.single i (1 : R) := by
  simp [structBasis, Pi.basisFun_apply]

@[simp]
theorem structBasis_repr {n : ℕ} (Z : ZinbielAlgebra R (Fin n → R))
    (x : algRing Z) (i : Fin n) :
    (structBasis Z).repr x i = x.val i := by
  simp [structBasis]
  rfl

/-- Matrix representation `End_R(Z) ≃ₐ[R] M_n(R)` with respect to `structBasis Z`: entry `(i, j)`
of `endMatrixEquiv Z f` is the `e_i`-coordinate of `f(e_j)`. -/
noncomputable def endMatrixEquiv {n : ℕ} (Z : ZinbielAlgebra R (Fin n → R)) :
    Module.End R (algRing Z) ≃ₐ[R] Matrix (Fin n) (Fin n) R :=
  LinearMap.toMatrixAlgEquiv (structBasis Z)

@[simp]
theorem endMatrixEquiv_apply {n : ℕ} (Z : ZinbielAlgebra R (Fin n → R))
    (f : Module.End R (algRing Z)) (i j : Fin n) :
    endMatrixEquiv Z f i j = (f (structBasis Z j)).val i := by
  simp [endMatrixEquiv, LinearMap.toMatrixAlgEquiv_apply]

@[simp]
theorem endMatrixEquiv_symm_basis {n : ℕ} (Z : ZinbielAlgebra R (Fin n → R))
    (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ((endMatrixEquiv Z).symm M (structBasis Z j)).val i = M i j := by
  rw [← endMatrixEquiv_apply Z ((endMatrixEquiv Z).symm M) i j, AlgEquiv.apply_symm_apply]

theorem endMatrixEquiv_symm_apply {n : ℕ} (Z : ZinbielAlgebra R (Fin n → R))
    (M : Matrix (Fin n) (Fin n) R) (x : algRing Z) (i : Fin n) :
    ((endMatrixEquiv Z).symm M x).val i = ∑ j : Fin n, M i j * x.val j := by
  nth_rw 1 [← (structBasis Z).sum_repr x]
  simp only [map_sum, map_smul, structBasis_repr]
  have hval : ∀ s : Finset (Fin n), ∀ f : Fin n → algRing Z,
      (∑ j ∈ s, f j).val = ∑ j ∈ s, (f j).val := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, LinearMap.BilinAlg.add_val, ih]
  rw [hval, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Pi.smul_apply, smul_eq_mul, mul_comm]

end MatrixCoords

section NonVacuity

/-- Structure constants of the two-dimensional Zinbiel algebra `Z₂¹ : e₁ · e₁ = e₂`. -/
def z2OneStruct (R : Type*) [Zero R] [One R] (i j k : Fin 2) : R :=
  if i = 0 ∧ j = 0 ∧ k = 1 then 1 else 0

@[simp]
theorem z2OneStruct_apply (R : Type*) [Zero R] [One R] (i j k : Fin 2) :
    z2OneStruct R i j k = if i = 0 ∧ j = 0 ∧ k = 1 then 1 else 0 := (rfl)

theorem isZinbielOp_z2OneStruct (R : Type*) [CommRing R] :
    IsZinbielOp (structBil (z2OneStruct R)) := by
  rw [isZinbielOp_structBil_iff]
  intro i j k p
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases p <;> simp

/-- The two-dimensional Zinbiel algebra `Z₂¹` (`e₁ · e₁ = e₂`) over `R`. -/
def z2One (R : Type*) [CommRing R] : ZinbielAlgebra R (Fin 2 → R) :=
  structZinbiel (z2OneStruct R) (isZinbielOp_z2OneStruct R)

@[simp]
theorem z2One_prec_apply (R : Type*) [CommRing R] (x y : Fin 2 → R) :
    (z2One R).prec x y = structBil (z2OneStruct R) x y := (rfl)

theorem z2One_mul_val (R : Type*) [CommRing R] (x y : algRing (z2One R)) :
    (x * y).val = structBil (z2OneStruct R) x.val y.val := (rfl)

theorem zinbielPower_z2One_three (R : Type*) [CommRing R] :
    zinbielPower (z2One R) 3 = ⊥ := by
  rw [zinbielPower_succ_of_pos (z2One R) (by omega : 1 ≤ 2),
    zinbielPower_succ_of_pos (z2One R) (by omega : 1 ≤ 1), zinbielPower_one]
  rw [eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
  intro a _ w hw
  have hw0 : w.val 0 = 0 := by
    refine Submodule.span_induction (p := fun u _ ↦ u.val 0 = 0) ?_ rfl
      (fun u v _ _ hu hv ↦ by simp [hu, hv])
      (fun r u _ hu ↦ by simp [hu]) hw
    rintro _ ⟨x, _, y, _, rfl⟩
    simp
  rw [Submodule.mem_bot]
  ext k
  fin_cases k
  · simp
  · simp [Fin.sum_univ_two, hw0]

/-- Non-vacuity witness for the standing hypotheses: `z2One ℂ` is a nontrivial, non-zero-mul,
nilpotent complex Zinbiel algebra of dimension 2. -/
theorem standing_hypotheses_nonempty :
    ∃ Z : ZinbielAlgebra ℂ (Fin 2 → ℂ),
      Nontrivial (algRing Z) ∧
        NonAssocAlgebra.IsNonZeroMul (algRing Z) ∧
          IsZinbielNilpotent Z := by
  refine ⟨z2One ℂ, (LinearMap.toBilinAlg (z2One ℂ).prec).symm.toEquiv.nontrivial, ?_,
    ⟨3, by omega, zinbielPower_z2One_three ℂ⟩⟩
  refine ⟨structBasis (z2One ℂ) 0, structBasis (z2One ℂ) 0, fun h ↦ ?_⟩
  have h1 : ((structBasis (z2One ℂ) 0 * structBasis (z2One ℂ) 0).val) 1 = (0 : ℂ) := by
    simp [h]
  simp [Fin.sum_univ_two] at h1

end NonVacuity

end Papers.arxiv_2411_09532
