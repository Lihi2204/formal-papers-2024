module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiyuki Abe, "Harada's conjecture II and
   Gramian determinants", arXiv:2408.16242 (v1), https://arxiv.org/abs/2408.16242. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16242.GramianDefs
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent

/-!
# Central Characters, Orbit Stabilizers, and Generalized Harada Invariants

This module sets up the Section 3.1 objects for a finite group $G$, a central subgroup
$Z \le Z(G)$, and an irreducible complex character $\phi \in \mathrm{Irr}(Z)$ (represented
canonically as a multiplicative character $\phi : Z \to^* \mathbb{C}^\times$):

* the central idempotent
  $e_\phi = |Z|^{-1} \sum_{z \in Z} \overline{\phi(z)} [z] \in Z(\mathbb{C} G)$,
* the $Z$-action $(z, K) \mapsto z K$ on $\mathrm{Conj}(G)$, the stabilizer
  $\mathrm{Ann}_Z(K) = \{z \in Z \mid z K = K\}$, and the orbit-index counts $|I(G : Z)_N|$,
* the family $\mathcal{B}(G)_\phi$, Gramian determinant $\gamma_\phi(G)$ (with Remark 3.3 proving
  independence of the choice of $Z$-orbit representatives), centralizer factor $c_\phi(G)$, ratio
  $\mu_\phi(G) = \gamma_\phi(G) / c_\phi(G)$, scaling integer
  $\kappa_N(G) = \prod_{X \le N} |X|^{|I(G:Z)_X|}$, and the induced faithful character
  $\overline{\phi}$ of $Z / \ker\phi \le Z(G / \ker\phi)$.

## Main declarations

* `Papers.«arxiv-2408.16242».centralIdempotent`: the central idempotent $e_\phi \in Z(\mathbb{C} G)$
  with orthogonality, completeness, and self-adjointness lemmas.
* `Papers.«arxiv-2408.16242».centralKer`: $\ker\phi$ as a normal central subgroup of $G$.
* `Papers.«arxiv-2408.16242».zMulClass`, `annZ`, `orbitAnnZ`, `orbitIndexCard`,
  `orbitCentralizerCard`: the $Z$-action on conjugacy classes, stabilizer subgroup, orbit-index
  counts $|I(G:Z)_N|$, and orbit centralizer order.
* `Papers.«arxiv-2408.16242».gammaPhi`, `gammaPhi_eq_gramDet_of_reps`: $\gamma_\phi(G)$ and
  independence from orbit representatives (Remark 3.3).
* `Papers.«arxiv-2408.16242».cPhi`, `muPhi`, `kappa`: $c_\phi(G)$, $\mu_\phi(G)$, and $\kappa_N(G)$.
* `Papers.«arxiv-2408.16242».quotCentralSubgroup`, `inducedChar`: the central subgroup
  $Z / \ker\phi \le Z(G / \ker\phi)$ and the induced faithful character $\overline{\phi}$.

## Source correspondence

* `main.tex` (`arXiv:2408.16242v1`):
  * Section 3.1 (lines 599–798), including Remark 3.3 (`gammaPhi_eq_gramDet_of_reps`).
  * Section 3.3 (lines 866–876): `kappa`, `quotCentralSubgroup`, `inducedChar`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_16242

open scoped BigOperators

universe u v

section CentralCharacters

variable {G : Type u} [Group G]

/-- Every value of a multiplicative character of a finite group in `ℂˣ` has unit norm. -/
theorem norm_char_eq_one {A : Type*} [Group A] [Finite A] (φ : A →* ℂˣ) (a : A) :
    ‖(φ a : ℂ)‖ = 1 := by
  have hpow : (φ a : ℂ) ^ Nat.card A = 1 := by
    have h1 : φ (a ^ Nat.card A) = 1 := by rw [pow_card_eq_one', map_one]
    have h2 : ((φ a ^ Nat.card A : ℂˣ) : ℂ) = 1 := by
      rw [← map_pow, h1, Units.val_one]
    simpa [Units.val_pow_eq_pow_val] using h2
  have hnorm_pow : ‖(φ a : ℂ)‖ ^ Nat.card A = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.card_pos (α := A)).ne' |>.mp hnorm_pow

/-- On a finite group, complex conjugation of a multiplicative character equals inversion:
`star (φ a : ℂ) = ((φ a)⁻¹ : ℂˣ)`. -/
theorem star_char_eq_inv {A : Type*} [Group A] [Finite A] (φ : A →* ℂˣ) (a : A) :
    star (φ a : ℂ) = (((φ a)⁻¹ : ℂˣ) : ℂ) := by
  have h1 : star (φ a : ℂ) * (φ a : ℂ) = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_char_eq_one φ a, one_pow, Complex.ofReal_one]
  have h2 : (((φ a)⁻¹ : ℂˣ) : ℂ) * (φ a : ℂ) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  exact mul_right_cancel₀ (φ a).ne_zero (h1.trans h2.symm)

variable {Z : Subgroup G}

/-- The kernel of `φ : Z →* ℂˣ` viewed as a subgroup of `G`. -/
def centralKer (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) : Subgroup G :=
  let _ := hZ
  φ.ker.map Z.subtype

theorem centralKer_def (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    centralKer hZ φ = φ.ker.map Z.subtype :=
  (rfl)

theorem mem_centralKer_iff (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) {g : G} :
    g ∈ centralKer hZ φ ↔ ∃ hz : g ∈ Z, φ ⟨g, hz⟩ = 1 := by
  simp only [centralKer, Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype]
  constructor
  · rintro ⟨⟨x, hx⟩, hφ, rfl⟩
    exact ⟨hx, hφ⟩
  · rintro ⟨hz, hφ⟩
    exact ⟨⟨g, hz⟩, hφ, rfl⟩

theorem centralKer_le (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    centralKer hZ φ ≤ Z := by
  intro g hg
  exact (mem_centralKer_iff hZ φ).mp hg |>.1

theorem centralKer_le_center (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    centralKer hZ φ ≤ Subgroup.center G :=
  (centralKer_le hZ φ).trans hZ

scoped instance centralKer_normal (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    (centralKer hZ φ).Normal :=
  Subgroup.normal_of_le_center (centralKer_le_center hZ φ)

@[simp]
theorem centralKer_one (hZ : Z ≤ Subgroup.center G) :
    centralKer hZ (1 : Z →* ℂˣ) = Z := by
  ext g
  simp [mem_centralKer_iff]

@[simp]
theorem centralKer_inv (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    centralKer hZ φ⁻¹ = centralKer hZ φ := by
  ext g
  simp [mem_centralKer_iff]

/-- The central idempotent `e_φ := |Z|⁻¹ ∑_{z ∈ Z} conj (φ z) [z] ∈ Z(ℂ[G])` attached to a
character `φ : Z →* ℂˣ` of a finite central subgroup `Z ≤ Z(G)`. -/
noncomputable def centralIdempotent [Finite Z] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    Subalgebra.center ℂ (MonoidAlgebra ℂ G) :=
  let _ : Fintype Z := Fintype.ofFinite Z
  ⟨MonoidAlgebra.mapDomain Z.subtype (TauCeti.charIdempotent φ), by
    rw [Subalgebra.mem_center_iff]
    intro a
    rw [TauCeti.charIdempotent_eq_sum]
    have hZ_comm : ∀ z : Z,
        a * MonoidAlgebra.of ℂ G (z : G) = MonoidAlgebra.of ℂ G (z : G) * a := by
      intro z
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [add_mul, mul_add, hx, hy]
      | single g c =>
        simp only [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul, mul_one]
        congr 1
        exact Subgroup.mem_center_iff.mp (hZ z.2) g
    change a * MonoidAlgebra.mapDomainAlgHom ℂ ℂ Z.subtype _ =
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ Z.subtype _ * a
    simp only [map_smul, map_sum, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of_apply,
      MonoidAlgebra.mapDomain_single, Subgroup.coe_subtype, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [← MonoidAlgebra.of_apply, hZ_comm z]⟩

private theorem centralIdempotent_coe_eq_mapDomainAlgHom [fZ : Fintype Z]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    (centralIdempotent hZ φ : MonoidAlgebra ℂ G) =
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ Z.subtype (TauCeti.charIdempotent φ) := by
  unfold centralIdempotent
  dsimp only
  have hsub : Fintype.ofFinite Z = fZ := Subsingleton.elim _ _
  rw [hsub, MonoidAlgebra.mapDomainAlgHom_apply]

/-- Expansion of `centralIdempotent hZ φ` as a sum over `Z` in `ℂ[G]`. -/
theorem centralIdempotent_coe_eq_sum [Fintype Z]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    (centralIdempotent hZ φ : MonoidAlgebra ℂ G) =
      (Nat.card Z : ℂ)⁻¹ • ∑ z : Z, star (φ z : ℂ) • MonoidAlgebra.of ℂ G (z : G) := by
  rw [centralIdempotent_coe_eq_mapDomainAlgHom, TauCeti.charIdempotent_eq_sum,
    Ring.inverse_eq_inv', map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [map_smul, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.mapDomain_single, Subgroup.coe_subtype, MonoidAlgebra.of_apply, star_char_eq_inv]

/-- Coefficient formula for `centralIdempotent hZ φ` at `g : G`. -/
theorem centralIdempotent_coeff [Finite Z] [DecidablePred (· ∈ Z)]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) (g : G) :
    (centralIdempotent hZ φ : MonoidAlgebra ℂ G).coeff g =
      if hg : g ∈ Z then (Nat.card Z : ℂ)⁻¹ * star (φ ⟨g, hg⟩ : ℂ) else 0 := by
  classical
  let _ : Fintype Z := Fintype.ofFinite Z
  rw [centralIdempotent_coe_eq_sum, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    MonoidAlgebra.coeff_sum, Finset.sum_apply', smul_eq_mul]
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hg
  · rw [Finset.sum_eq_single (⟨g, hg⟩ : Z)]
    · simp
    · intro b _ hb
      have hne : (b : G) ≠ g := fun h ↦ hb (Subtype.ext h)
      simp [hne]
    · simp
  · rw [Finset.sum_eq_zero, mul_zero]
    intro b _
    have hne : (b : G) ≠ g := fun h ↦ hg (h ▸ b.2)
    simp [hne]

/-- Multiplying `e_φ` by `[z]` (`z ∈ Z`) scales `e_φ` by `φ(z)`. -/
theorem centralIdempotent_mul_of_mem [Finite Z] (hZ : Z ≤ Subgroup.center G)
    (φ : Z →* ℂˣ) (z : Z) :
    (centralIdempotent hZ φ : MonoidAlgebra ℂ G) * MonoidAlgebra.of ℂ G (z : G) =
      (φ z : ℂ) • (centralIdempotent hZ φ : MonoidAlgebra ℂ G) := by
  let _ : Fintype Z := Fintype.ofFinite Z
  have h2 :
      MonoidAlgebra.of ℂ G (z : G) =
        MonoidAlgebra.mapDomainAlgHom ℂ ℂ Z.subtype (MonoidAlgebra.single z (1 : ℂ)) := by
    simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of_apply]
  rw [centralIdempotent_coe_eq_mapDomainAlgHom, h2, ← map_mul,
    TauCeti.charIdempotent_mul_single, map_smul]

/-- `centralIdempotent hZ φ` is idempotent. -/
@[simp]
theorem centralIdempotent_mul_self [Finite Z] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    centralIdempotent hZ φ * centralIdempotent hZ φ = centralIdempotent hZ φ := by
  let _ : Fintype Z := Fintype.ofFinite Z
  apply Subtype.ext
  rw [MulMemClass.coe_mul, centralIdempotent_coe_eq_mapDomainAlgHom, ← map_mul,
    (TauCeti.isIdempotentElem_charIdempotent φ).eq]

/-- Distinct central characters give orthogonal central idempotents. -/
theorem centralIdempotent_mul_of_ne [Finite Z] (hZ : Z ≤ Subgroup.center G)
    {φ ψ : Z →* ℂˣ} (h : φ ≠ ψ) :
    centralIdempotent hZ φ * centralIdempotent hZ ψ = 0 := by
  let _ : Fintype Z := Fintype.ofFinite Z
  apply Subtype.ext
  rw [MulMemClass.coe_mul, ZeroMemClass.coe_zero, centralIdempotent_coe_eq_mapDomainAlgHom,
    centralIdempotent_coe_eq_mapDomainAlgHom, ← map_mul,
    TauCeti.charIdempotent_mul_charIdempotent_of_ne h, map_zero]

/-- The central idempotents of a finite central subgroup sum to `1`. -/
theorem sum_centralIdempotent [Finite Z] [Fintype (Z →* ℂˣ)] (hZ : Z ≤ Subgroup.center G) :
    ∑ φ : Z →* ℂˣ, centralIdempotent hZ φ = 1 := by
  let _ : Fintype Z := Fintype.ofFinite Z
  let _ : CommGroup Z :=
    { (inferInstance : Group Z) with
      mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hZ b.2) a.1) }
  have hunit : IsUnit (Nat.card Z : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.card_pos (α := Z)).ne')
  have hexp : NeZero (Monoid.exponent Z) :=
    ⟨Monoid.exponent_ne_zero.mpr ⟨Nat.card Z, Nat.card_pos, fun g ↦ pow_card_eq_one'⟩⟩
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum, OneMemClass.coe_one]
  simp_rw [centralIdempotent_coe_eq_mapDomainAlgHom]
  rw [← map_sum]
  have hsum : ∑ φ : Z →* ℂˣ, TauCeti.charIdempotent φ = 1 := by
    convert TauCeti.sum_charIdempotent (H := Z) (O := ℂ) hunit
  rw [hsum, map_one]

/-- Every central idempotent `e_φ` is self-adjoint under `centerConj`. -/
@[simp]
theorem centerConj_centralIdempotent [Finite Z] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    centerConj G (centralIdempotent hZ φ) = centralIdempotent hZ φ := by
  classical
  apply Subtype.ext
  ext g
  rw [centerConj_coe, groupAlgConj_coeff, centralIdempotent_coeff, centralIdempotent_coeff]
  by_cases hg : g ∈ Z
  · have hgi : g⁻¹ ∈ Z := Z.inv_mem hg
    simp only [hg, hgi, ↓reduceDIte, star_mul', star_inv₀, star_natCast, star_star]
    congr 1
    have hinv : (⟨g⁻¹, hgi⟩ : Z) = (⟨g, hg⟩ : Z)⁻¹ := rfl
    rw [hinv, map_inv, ← star_char_eq_inv]
  · have hgi : g⁻¹ ∉ Z := fun h ↦ hg (by simpa using Z.inv_mem h)
    simp [hg, hgi]

/-! ### The `Z`-action on `ConjClasses G`, stabilizer `Ann_Z`, and orbit index sets -/

/-- The action `(z, K) ↦ z K` of a central subgroup `Z ≤ Z(G)` on conjugacy classes of `G`. -/
def zMulClass (hZ : Z ≤ Subgroup.center G) (z : Z) (C : ConjClasses G) : ConjClasses G :=
  Quotient.liftOn C (fun g ↦ ConjClasses.mk ((z : G) * g)) fun g₁ g₂ h ↦ by
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    obtain ⟨u, hu⟩ := isConj_iff.mp h
    refine isConj_iff.mpr ⟨u, ?_⟩
    have hzu : u * (z : G) = (z : G) * u := Subgroup.mem_center_iff.mp (hZ z.2) u
    calc
      u * ((z : G) * g₁) * u⁻¹ = (u * (z : G)) * g₁ * u⁻¹ := by rw [← mul_assoc]
      _ = (z : G) * (u * g₁ * u⁻¹) := by rw [hzu]; group
      _ = (z : G) * g₂ := by rw [hu]

@[simp]
theorem zMulClass_mk (hZ : Z ≤ Subgroup.center G) (z : Z) (g : G) :
    zMulClass hZ z (ConjClasses.mk g) = ConjClasses.mk ((z : G) * g) := by
  simp only [zMulClass, ConjClasses.mk]
  rfl

@[simp]
theorem zMulClass_one (hZ : Z ≤ Subgroup.center G) (C : ConjClasses G) :
    zMulClass hZ 1 C = C := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  simp

theorem zMulClass_mul (hZ : Z ≤ Subgroup.center G) (z₁ z₂ : Z) (C : ConjClasses G) :
    zMulClass hZ (z₁ * z₂) C = zMulClass hZ z₁ (zMulClass hZ z₂ C) := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  simp [mul_assoc]

theorem natCard_zMulClass (hZ : Z ≤ Subgroup.center G) (z : Z) (C : ConjClasses G) :
    Nat.card (zMulClass hZ z C).carrier = Nat.card C.carrier := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨(z : G)⁻¹ * x.1, by
        have hx : ConjClasses.mk x.1 = ConjClasses.mk ((z : G) * g) :=
          (ConjClasses.mem_carrier_iff_mk_eq.mp x.2).trans (zMulClass_mk hZ z g)
        obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hx)
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
        refine isConj_iff.mpr ⟨u, ?_⟩
        have hzu : u * (z : G)⁻¹ = (z : G)⁻¹ * u :=
          Subgroup.mem_center_iff.mp (hZ (Z.inv_mem z.2)) u
        calc
          u * ((z : G)⁻¹ * x.1) * u⁻¹ = (z : G)⁻¹ * (u * x.1 * u⁻¹) := by
            rw [← mul_assoc, ← mul_assoc, hzu]; group
          _ = (z : G)⁻¹ * ((z : G) * g) := by rw [hu]
          _ = g := by group⟩
      invFun := fun y ↦ ⟨(z : G) * y.1, by
        have hy := ConjClasses.mem_carrier_iff_mk_eq.mp y.2
        rw [ConjClasses.mk_eq_mk_iff_isConj] at hy
        obtain ⟨u, hu⟩ := isConj_iff.mp hy
        rw [ConjClasses.mem_carrier_iff_mk_eq, zMulClass_mk, ConjClasses.mk_eq_mk_iff_isConj]
        refine isConj_iff.mpr ⟨u, ?_⟩
        have hzu : u * (z : G) = (z : G) * u := Subgroup.mem_center_iff.mp (hZ z.2) u
        calc
          u * ((z : G) * y.1) * u⁻¹ = (z : G) * (u * y.1 * u⁻¹) := by
            rw [← mul_assoc, ← mul_assoc, hzu]; group
          _ = (z : G) * g := by rw [hu]⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simp) }

theorem map_mk_zMulClass [Z.Normal] (hZ : Z ≤ Subgroup.center G) (z : Z) (C : ConjClasses G) :
    ConjClasses.map (QuotientGroup.mk' Z) (zMulClass hZ z C) =
      ConjClasses.map (QuotientGroup.mk' Z) C := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [zMulClass_mk, ConjClasses.map_mk, ConjClasses.map_mk, map_mul, QuotientGroup.mk'_apply,
    (QuotientGroup.eq_one_iff (z : G)).mpr z.2, one_mul]

/-- Two conjugacy classes of `G` project to the same conjugacy class of `G ⧸ Z` iff they lie in the
same `Z`-orbit. -/
theorem map_mk_eq_iff_exists_zMulClass [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (C₁ C₂ : ConjClasses G) :
    ConjClasses.map (QuotientGroup.mk' Z) C₁ = ConjClasses.map (QuotientGroup.mk' Z) C₂ ↔
      ∃ z : Z, zMulClass hZ z C₁ = C₂ := by
  constructor
  · obtain ⟨g₁, rfl⟩ := ConjClasses.exists_rep C₁
    obtain ⟨g₂, rfl⟩ := ConjClasses.exists_rep C₂
    rw [ConjClasses.map_mk, ConjClasses.map_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    rintro ⟨u, hu⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z u
    have hq : QuotientGroup.mk' Z (x * g₁ * x⁻¹) = QuotientGroup.mk' Z g₂ := by
      simpa [map_mul, map_inv] using hu
    have hmem : g₂ * (x * g₁ * x⁻¹)⁻¹ ∈ Z := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' Z (g₂ * (x * g₁ * x⁻¹)⁻¹) = 1
      rw [map_mul, map_inv, hq, mul_inv_cancel]
    refine ⟨⟨g₂ * (x * g₁ * x⁻¹)⁻¹, hmem⟩, ?_⟩
    rw [zMulClass_mk, ConjClasses.mk_eq_mk_iff_isConj]
    refine isConj_iff.mpr ⟨x, ?_⟩
    have hcomm : x * (g₂ * (x * g₁ * x⁻¹)⁻¹) = (g₂ * (x * g₁ * x⁻¹)⁻¹) * x :=
      Subgroup.mem_center_iff.mp (hZ hmem) x
    calc
      x * (g₂ * (x * g₁ * x⁻¹)⁻¹ * g₁) * x⁻¹
          = (x * (g₂ * (x * g₁ * x⁻¹)⁻¹)) * g₁ * x⁻¹ := by rw [← mul_assoc]
      _ = (g₂ * (x * g₁ * x⁻¹)⁻¹) * (x * g₁ * x⁻¹) := by rw [hcomm]; group
      _ = g₂ := by group
  · rintro ⟨z, rfl⟩
    exact (map_mk_zMulClass hZ z C₁).symm

/-- Multiplying a class sum `[K]` by `[z]` (`z ∈ Z`) produces the shifted class sum `[zK]`. -/
theorem of_mem_mul_classSum [Fintype G] [DecidableEq G] (hZ : Z ≤ Subgroup.center G)
    (z : Z) (C : ConjClasses G) :
    MonoidAlgebra.of ℂ G (z : G) * TauCeti.classSum ℂ C =
      TauCeti.classSum ℂ (zMulClass hZ z C) := by
  have hsingle : ∀ (a : MonoidAlgebra ℂ G) (g : G),
      (MonoidAlgebra.of ℂ G (z : G) * a).coeff g = a.coeff ((z : G)⁻¹ * g) := fun a g ↦ by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a₁ a₂ ha₁ ha₂ =>
      rw [mul_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
        Finsupp.add_apply, ha₁, ha₂]
    | single x c =>
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul,
        MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
        Finsupp.single_apply]
      have hiff : (z : G) * x = g ↔ x = (z : G)⁻¹ * g := by
        constructor
        · intro h; rw [← h, inv_mul_cancel_left]
        · intro h; rw [h, mul_inv_cancel_left]
      simp only [hiff]
  ext g
  rw [hsingle, TauCeti.classSum_coeff, TauCeti.classSum_coeff]
  have hiff : ConjClasses.mk ((z : G)⁻¹ * g) = C ↔ ConjClasses.mk g = zMulClass hZ z C := by
    constructor
    · intro h
      rw [← h, zMulClass_mk, mul_inv_cancel_left]
    · intro h
      have := congrArg (zMulClass hZ z⁻¹) h
      simpa [← zMulClass_mul] using this
  simp only [hiff]

/-- Multiplying `e_φ [z K]` simplifies to `φ(z) • (e_φ [K])`. -/
theorem centralIdempotent_mul_classSumCenter_zMulClass [Fintype G] [DecidableEq G]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) (z : Z) (C : ConjClasses G) :
    centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ) (zMulClass hZ z C) =
      (φ z : ℂ) • (centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ) C) := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, SetLike.val_smul, MulMemClass.coe_mul, TauCeti.classSumCenter_coe,
    TauCeti.classSumCenter_coe, ← of_mem_mul_classSum hZ z C, ← mul_assoc,
    centralIdempotent_mul_of_mem hZ φ z, Algebra.smul_mul_assoc]

/-- The stabilizer subgroup `Ann_Z(K) := {z ∈ Z | z K = K}` viewed as a subgroup of `G`. -/
def annZ (hZ : Z ≤ Subgroup.center G) (C : ConjClasses G) : Subgroup G where
  carrier := {g : G | ∃ hz : g ∈ Z, zMulClass hZ ⟨g, hz⟩ C = C}
  one_mem' := ⟨Z.one_mem, zMulClass_one hZ C⟩
  mul_mem' := by
    rintro a b ⟨ha, haC⟩ ⟨hb, hbC⟩
    refine ⟨Z.mul_mem ha hb, ?_⟩
    have hmul : (⟨a * b, Z.mul_mem ha hb⟩ : Z) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [hmul, zMulClass_mul, hbC, haC]
  inv_mem' := by
    rintro a ⟨ha, haC⟩
    refine ⟨Z.inv_mem ha, ?_⟩
    have hinv : (⟨a⁻¹, Z.inv_mem ha⟩ : Z) = (⟨a, ha⟩ : Z)⁻¹ := rfl
    rw [hinv]
    calc
      zMulClass hZ (⟨a, ha⟩ : Z)⁻¹ C = zMulClass hZ (⟨a, ha⟩ : Z)⁻¹ (zMulClass hZ ⟨a, ha⟩ C) := by
        rw [haC]
      _ = C := by rw [← zMulClass_mul, inv_mul_cancel, zMulClass_one]

theorem mem_annZ_iff (hZ : Z ≤ Subgroup.center G) (C : ConjClasses G) {g : G} :
    g ∈ annZ hZ C ↔ ∃ hz : g ∈ Z, zMulClass hZ ⟨g, hz⟩ C = C :=
  Iff.rfl

theorem annZ_le (hZ : Z ≤ Subgroup.center G) (C : ConjClasses G) : annZ hZ C ≤ Z :=
  fun _ hg ↦ hg.1

theorem annZ_le_center (hZ : Z ≤ Subgroup.center G) (C : ConjClasses G) :
    annZ hZ C ≤ Subgroup.center G :=
  (annZ_le hZ C).trans hZ

scoped instance annZ_normal (hZ : Z ≤ Subgroup.center G) (C : ConjClasses G) :
    (annZ hZ C).Normal :=
  Subgroup.normal_of_le_center (annZ_le_center hZ C)

/-- `Ann_Z(z K) = Ann_Z(K)` is invariant along `Z`-orbits. -/
@[simp]
theorem annZ_zMulClass (hZ : Z ≤ Subgroup.center G) (z : Z) (C : ConjClasses G) :
    annZ hZ (zMulClass hZ z C) = annZ hZ C := by
  ext g
  simp only [mem_annZ_iff]
  refine exists_congr fun hg ↦ ?_
  have hcomm : (⟨g, hg⟩ : Z) * z = z * ⟨g, hg⟩ :=
    Subtype.ext (Subgroup.mem_center_iff.mp (hZ z.2) g)
  constructor
  · intro h
    have h' := congrArg (zMulClass hZ z⁻¹) h
    rw [← zMulClass_mul, ← zMulClass_mul, ← zMulClass_mul, inv_mul_cancel, zMulClass_one,
      mul_assoc, hcomm, ← mul_assoc, inv_mul_cancel, one_mul] at h'
    exact h'
  · intro h
    rw [← zMulClass_mul, hcomm, zMulClass_mul, h]

/-- The stabilizer of the identity class `{1}` is trivial. -/
@[simp]
theorem annZ_mk_one (hZ : Z ≤ Subgroup.center G) :
    annZ hZ (ConjClasses.mk (1 : G)) = ⊥ := by
  ext g
  simp only [mem_annZ_iff, zMulClass_mk, mul_one, ConjClasses.mk_eq_mk_iff_isConj,
    Subgroup.mem_bot]
  have h1 : IsConj g (1 : G) ↔ g = 1 := by
    rw [isConj_iff]
    constructor
    · rintro ⟨u, hu⟩
      have := congrArg (fun x ↦ u⁻¹ * x * u) hu
      simpa [mul_assoc] using this
    · rintro rfl
      exact ⟨1, by simp⟩
  rw [h1]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ Z.one_mem, h⟩⟩

/-- Canonical choice of a `Z`-orbit representative class `K_q ∈ Conj(G)` lifting `q ∈ Conj(G/Z)`. -/
noncomputable def orbitRep [Z.Normal] (hZ : Z ≤ Subgroup.center G) (q : ConjClasses (G ⧸ Z)) :
    ConjClasses G :=
  let _ := hZ
  (show ∃ C : ConjClasses G, ConjClasses.map (QuotientGroup.mk' Z) C = q by
    obtain ⟨u, rfl⟩ := ConjClasses.exists_rep q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z u
    exact ⟨ConjClasses.mk g, ConjClasses.map_mk _ g⟩).choose

@[simp]
theorem map_mk_orbitRep [Z.Normal] (hZ : Z ≤ Subgroup.center G) (q : ConjClasses (G ⧸ Z)) :
    ConjClasses.map (QuotientGroup.mk' Z) (orbitRep hZ q) = q :=
  (show ∃ C : ConjClasses G, ConjClasses.map (QuotientGroup.mk' Z) C = q by
    obtain ⟨u, rfl⟩ := ConjClasses.exists_rep q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z u
    exact ⟨ConjClasses.mk g, ConjClasses.map_mk _ g⟩).choose_spec

/-- The stabilizer `Ann_Z(K)` viewed canonically as a function of the `Z`-orbit `q ∈ Conj(G/Z)`. -/
noncomputable def orbitAnnZ [Z.Normal] (hZ : Z ≤ Subgroup.center G) (q : ConjClasses (G ⧸ Z)) :
    Subgroup G :=
  annZ hZ (orbitRep hZ q)

theorem orbitAnnZ_def [Z.Normal] (hZ : Z ≤ Subgroup.center G) (q : ConjClasses (G ⧸ Z)) :
    orbitAnnZ hZ q = annZ hZ (orbitRep hZ q) :=
  (rfl)

@[simp]
theorem orbitAnnZ_map_mk [Z.Normal] (hZ : Z ≤ Subgroup.center G) (C : ConjClasses G) :
    orbitAnnZ hZ (ConjClasses.map (QuotientGroup.mk' Z) C) = annZ hZ C := by
  have h : ConjClasses.map (QuotientGroup.mk' Z) (orbitRep hZ
      (ConjClasses.map (QuotientGroup.mk' Z) C)) = ConjClasses.map (QuotientGroup.mk' Z) C :=
    map_mk_orbitRep hZ _
  obtain ⟨z, hz⟩ := (map_mk_eq_iff_exists_zMulClass hZ _ C).mp h
  rw [orbitAnnZ]
  conv_rhs => rw [← hz]
  rw [annZ_zMulClass]

theorem orbitAnnZ_le [Z.Normal] (hZ : Z ≤ Subgroup.center G) (q : ConjClasses (G ⧸ Z)) :
    orbitAnnZ hZ q ≤ Z :=
  annZ_le hZ _

@[simp]
theorem orbitAnnZ_mk_one [Z.Normal] (hZ : Z ≤ Subgroup.center G) :
    orbitAnnZ hZ (ConjClasses.mk (1 : G ⧸ Z)) = ⊥ := by
  have h1 : ConjClasses.mk (1 : G ⧸ Z) =
      ConjClasses.map (QuotientGroup.mk' Z) (ConjClasses.mk (1 : G)) := by
    rw [ConjClasses.map_mk, map_one]
  rw [h1, orbitAnnZ_map_mk, annZ_mk_one]

/-- The cardinality `|I(G : Z)_N|` of the set of `Z`-orbits in `Conj(G)` with stabilizer `N`. -/
noncomputable def orbitIndexCard [Z.Normal] (hZ : Z ≤ Subgroup.center G) (N : Subgroup G) : ℕ :=
  Nat.card {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q = N}

theorem orbitIndexCard_def [Z.Normal] (hZ : Z ≤ Subgroup.center G) (N : Subgroup G) :
    orbitIndexCard hZ N = Nat.card {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q = N} :=
  (rfl)

theorem orbitIndexCard_bot_pos [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) :
    0 < orbitIndexCard hZ ⊥ := by
  rw [orbitIndexCard_def]
  have : Nonempty {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q = ⊥} :=
    ⟨⟨ConjClasses.mk (1 : G ⧸ Z), orbitAnnZ_mk_one hZ⟩⟩
  exact Nat.card_pos

/-- The common centralizer order `|C_G(g_q)|` for representatives of the `Z`-orbit
`q ∈ Conj(G/Z)`. -/
noncomputable def orbitCentralizerCard [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (q : ConjClasses (G ⧸ Z)) : ℕ :=
  Nat.card G / Nat.card (orbitRep hZ q).carrier

theorem orbitCentralizerCard_def [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (q : ConjClasses (G ⧸ Z)) :
    orbitCentralizerCard hZ q = Nat.card G / Nat.card (orbitRep hZ q).carrier :=
  (rfl)

theorem orbitCentralizerCard_map_mk [Z.Normal] (hZ : Z ≤ Subgroup.center G) (C : ConjClasses G) :
    orbitCentralizerCard hZ (ConjClasses.map (QuotientGroup.mk' Z) C) =
      Nat.card G / Nat.card C.carrier := by
  have h := map_mk_orbitRep hZ (ConjClasses.map (QuotientGroup.mk' Z) C)
  obtain ⟨z, hz⟩ := (map_mk_eq_iff_exists_zMulClass hZ _ C).mp h
  rw [orbitCentralizerCard]
  conv_rhs => rw [← hz]
  rw [natCard_zMulClass]

theorem orbitCentralizerCard_mk [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) (g : G) :
    orbitCentralizerCard hZ (ConjClasses.mk (QuotientGroup.mk' Z g)) =
      Nat.card (Subgroup.centralizer ({g} : Set G)) := by
  rw [← ConjClasses.map_mk, orbitCentralizerCard_map_mk, natCard_div_conjClass_eq_centralizer]

theorem orbitCentralizerCard_pos [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (q : ConjClasses (G ⧸ Z)) : 0 < orbitCentralizerCard hZ q := by
  obtain ⟨u, rfl⟩ := ConjClasses.exists_rep q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z u
  rw [orbitCentralizerCard_mk]
  exact Nat.card_pos

/-- The quotient order `|Z / Ann_Z(q)|` divides `|C_G(g_q)|`, so every factor of `c_φ(G)` is an
exact positive integer. -/
theorem natCard_div_orbitAnnZ_dvd_orbitCentralizerCard [Finite G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (q : ConjClasses (G ⧸ Z)) :
    (Nat.card Z / Nat.card (orbitAnnZ hZ q)) ∣ orbitCentralizerCard hZ q := by
  obtain ⟨u, rfl⟩ := ConjClasses.exists_rep q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z u
  rw [orbitCentralizerCard_mk]
  have hZ_le : Z ≤ Subgroup.centralizer ({g} : Set G) := fun z hz ↦
    Subgroup.mem_centralizer_iff.mpr fun m hm ↦ by
      rw [Set.mem_singleton_iff.mp hm]
      exact Subgroup.mem_center_iff.mp (hZ hz) g
  have hdvd1 : Nat.card Z ∣ Nat.card (Subgroup.centralizer ({g} : Set G)) :=
    Subgroup.card_dvd_of_le hZ_le
  have hdvd2 : (Nat.card Z / Nat.card (orbitAnnZ hZ (ConjClasses.mk (QuotientGroup.mk' Z g)))) ∣
      Nat.card Z :=
    Nat.div_dvd_of_dvd (Subgroup.card_dvd_of_le (orbitAnnZ_le hZ _))
  exact hdvd2.trans hdvd1

/-! ### Generalized Gramian determinant `γ_φ(G)`, `c_φ(G)`, `μ_φ(G)`, and `κ_N(G)` -/

/-- The family `B(G)_φ` indexed by `{q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ}`
for a given choice of orbit representatives `rep`. -/
noncomputable def phiBasisVec [Fintype G] [DecidableEq G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    (rep : ConjClasses (G ⧸ Z) → ConjClasses G)
    (q : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ}) :
    Subalgebra.center ℂ (MonoidAlgebra ℂ G) :=
  centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ) (rep q.1)

@[simp]
theorem phiBasisVec_apply [Fintype G] [DecidableEq G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    (rep : ConjClasses (G ⧸ Z) → ConjClasses G)
    (q : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ}) :
    phiBasisVec hZ φ rep q = centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ) (rep q.1) :=
  (rfl)

theorem phiBasisVec_def [Fintype G] [DecidableEq G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    (rep : ConjClasses (G ⧸ Z) → ConjClasses G) :
    phiBasisVec hZ φ rep =
      fun q ↦ centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ) (rep q.1) :=
  (rfl)

/-- The generalized Gramian determinant `γ_φ(G) := γ(B(G)_φ)`. -/
noncomputable def gammaPhi [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) : ℝ :=
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  let _ : Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    Fintype.ofFinite _
  let _ : DecidableEq {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    Classical.decEq _
  gramDet (centerConj G) (phiBasisVec hZ φ (orbitRep hZ))

/-- **Remark 3.3**: `γ_φ(G)` is independent of the choice of complete set of representatives
`rep` of `Z`-orbits in `Conj(G)`, since changing representatives scales each basis vector by a
unit-modulus value `φ(z)`. -/
theorem gammaPhi_eq_gramDet_of_reps [fG : Fintype G] [dG : DecidableEq G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    [fI : Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ}]
    [dI : DecidableEq {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ}]
    (rep : ConjClasses (G ⧸ Z) → ConjClasses G)
    (hrep : ∀ q, ConjClasses.map (QuotientGroup.mk' Z) (rep q) = q) :
    gammaPhi hZ φ = gramDet (centerConj G) (phiBasisVec hZ φ rep) := by
  have hrep_z : ∀ q : ConjClasses (G ⧸ Z), ∃ z : Z, zMulClass hZ z (orbitRep hZ q) = rep q :=
    fun q ↦ (map_mk_eq_iff_exists_zMulClass hZ (orbitRep hZ q) (rep q)).mp
      ((map_mk_orbitRep hZ q).trans (hrep q).symm)
  choose zf hzf using hrep_z
  have hvec : ∀ q : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ},
      phiBasisVec hZ φ rep q = (φ (zf q.1) : ℂ) • phiBasisVec hZ φ (orbitRep hZ) q := fun q ↦ by
    simp only [phiBasisVec, ← hzf q.1, centralIdempotent_mul_classSumCenter_zMulClass]
  have hbase :
      gammaPhi hZ φ = gramDet (centerConj G) (phiBasisVec hZ φ (orbitRep hZ)) := by
    unfold gammaPhi
    have h1 : Fintype.ofFinite G = fG := Subsingleton.elim _ _
    have h2 : Classical.decEq G = dG := Subsingleton.elim _ _
    have h3 : Fintype.ofFinite {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} =
        fI := Subsingleton.elim _ _
    have h4 : Classical.decEq {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} =
        dI := Subsingleton.elim _ _
    rw [h1, h2, h3, h4]
  rw [hbase, ← gramDet_smul_unit (centerConj G) (phiBasisVec hZ φ (orbitRep hZ))
    (fun q ↦ (φ (zf q.1) : ℂ)) (fun q ↦ norm_char_eq_one φ (zf q.1))]
  congr 1
  funext q
  exact (hvec q).symm

theorem gammaPhi_nonneg [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    0 ≤ gammaPhi hZ φ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    Fintype.ofFinite _
  rw [gammaPhi_eq_gramDet_of_reps hZ φ (orbitRep hZ) (map_mk_orbitRep hZ)]
  exact gramDet_nonneg _ _

/-- The positive integer `c_φ(G) := ∏_{q : Ann_Z(q) ≤ ker φ} |C_G(g_q)| · |Z / Ann_Z(q)|⁻¹`. -/
noncomputable def cPhi [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) : ℕ :=
  ∏ᶠ q : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ},
    orbitCentralizerCard hZ q.1 / (Nat.card Z / Nat.card (orbitAnnZ hZ q.1))

theorem cPhi_def [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    cPhi hZ φ =
      ∏ᶠ q : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ},
        orbitCentralizerCard hZ q.1 / (Nat.card Z / Nat.card (orbitAnnZ hZ q.1)) :=
  (rfl)

theorem cPhi_eq_prod [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    [Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ}] :
    cPhi hZ φ =
      ∏ q : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ},
        orbitCentralizerCard hZ q.1 / (Nat.card Z / Nat.card (orbitAnnZ hZ q.1)) := by
  rw [cPhi, finprod_eq_prod_of_fintype]

theorem cPhi_pos [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    0 < cPhi hZ φ := by
  let _ : Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    Fintype.ofFinite _
  rw [cPhi_eq_prod]
  refine Finset.prod_pos fun q _ ↦ ?_
  have hdvd := natCard_div_orbitAnnZ_dvd_orbitCentralizerCard hZ q.1
  have hpos := orbitCentralizerCard_pos hZ q.1
  have hle : Nat.card Z / Nat.card (orbitAnnZ hZ q.1) ≤ orbitCentralizerCard hZ q.1 :=
    Nat.le_of_dvd hpos hdvd
  have hden_pos : 0 < Nat.card Z / Nat.card (orbitAnnZ hZ q.1) :=
    Nat.div_pos (Subgroup.card_le_of_le (orbitAnnZ_le hZ q.1)) Nat.card_pos
  exact Nat.div_pos hle hden_pos

theorem cPhi_ne_zero [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    cPhi hZ φ ≠ 0 :=
  (cPhi_pos hZ φ).ne'

/-- Cast identity for `cPhi hZ φ` in `ℝ` with exact real division. -/
theorem cPhi_cast_eq_prod [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    [Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ}] :
    (cPhi hZ φ : ℝ) =
      ∏ q : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ},
        (orbitCentralizerCard hZ q.1 : ℝ) /
          ((Nat.card Z / Nat.card (orbitAnnZ hZ q.1) : ℕ) : ℝ) := by
  rw [cPhi_eq_prod, Nat.cast_prod]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.cast_div (natCard_div_orbitAnnZ_dvd_orbitCentralizerCard hZ q.1)]
  exact Nat.cast_ne_zero.mpr
    (Nat.div_pos (Subgroup.card_le_of_le (orbitAnnZ_le hZ q.1)) Nat.card_pos).ne'

/-- The generalized Harada number square `μ_φ(G) := γ_φ(G) / c_φ(G)`. -/
noncomputable def muPhi [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) : ℝ :=
  gammaPhi hZ φ / (cPhi hZ φ : ℝ)

theorem muPhi_def [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    muPhi hZ φ = gammaPhi hZ φ / (cPhi hZ φ : ℝ) :=
  (rfl)

theorem muPhi_nonneg [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    0 ≤ muPhi hZ φ :=
  div_nonneg (gammaPhi_nonneg hZ φ) (Nat.cast_nonneg _)

/-- The scaling integer `κ_N(G) := ∏_{X ≤ N} |X| ^ |I(G : Z)_X|` for `N ≤ Z`. -/
noncomputable def kappa [Z.Normal] (hZ : Z ≤ Subgroup.center G) (N : Subgroup G) : ℕ :=
  ∏ᶠ X : {X : Subgroup G // X ≤ N}, (Nat.card X.1) ^ (orbitIndexCard hZ X.1)

theorem kappa_def [Z.Normal] (hZ : Z ≤ Subgroup.center G) (N : Subgroup G) :
    kappa hZ N = ∏ᶠ X : {X : Subgroup G // X ≤ N}, (Nat.card X.1) ^ (orbitIndexCard hZ X.1) :=
  (rfl)

theorem kappa_eq_prod [Z.Normal] (hZ : Z ≤ Subgroup.center G) (N : Subgroup G)
    [Fintype {X : Subgroup G // X ≤ N}] :
    kappa hZ N = ∏ X : {X : Subgroup G // X ≤ N}, (Nat.card X.1) ^ (orbitIndexCard hZ X.1) := by
  rw [kappa, finprod_eq_prod_of_fintype]

theorem kappa_pos [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) (N : Subgroup G) :
    0 < kappa hZ N := by
  let _ : Fintype {X : Subgroup G // X ≤ N} := Fintype.ofFinite _
  rw [kappa_eq_prod]
  exact Finset.prod_pos fun X _ ↦ pow_pos Nat.card_pos _

theorem kappa_bot [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) :
    kappa hZ ⊥ = 1 := by
  let _ : Fintype {X : Subgroup G // X ≤ (⊥ : Subgroup G)} := Fintype.ofFinite _
  rw [kappa_eq_prod]
  refine Finset.prod_eq_one fun X _ ↦ ?_
  have hX : X.1 = ⊥ := le_bot_iff.mp X.2
  rw [hX, Subgroup.card_bot, one_pow]

/-- When `|Z| = p` is prime, `κ_Z(G) = p ^ |I(G : Z)_Z|`. -/
theorem kappa_of_prime_card [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card Z = p) :
    kappa hZ Z = p ^ (orbitIndexCard hZ Z) := by
  classical
  let _ : Fintype {X : Subgroup G // X ≤ Z} := Fintype.ofFinite _
  rw [kappa_eq_prod]
  have hmem : (⟨Z, le_rfl⟩ : {X : Subgroup G // X ≤ Z}) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ hmem]
  have hrest :
      ∏ X ∈ Finset.univ.erase (⟨Z, le_rfl⟩ : {X : Subgroup G // X ≤ Z}),
        (Nat.card X.1) ^ (orbitIndexCard hZ X.1) = 1 := by
    refine Finset.prod_eq_one fun X hX ↦ ?_
    have hne : X.1 ≠ Z := fun h ↦ (Finset.mem_erase.mp hX).1 (Subtype.ext h)
    have hdvd : Nat.card X.1 ∣ p := hcard ▸ Subgroup.card_dvd_of_le X.2
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · rw [h1, one_pow]
    · exfalso
      apply hne
      exact Subgroup.eq_of_le_of_card_ge X.2 (by rw [hp', hcard])
  rw [hrest, mul_one, hcard]

/-! ### Induced faithful character on `Z / ker φ ≤ Z(G / ker φ)` -/

/-- The central subgroup `Z / ker φ` inside `G / ker φ`. -/
def quotCentralSubgroup (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    Subgroup (G ⧸ centralKer hZ φ) :=
  Z.map (QuotientGroup.mk' (centralKer hZ φ))

theorem quotCentralSubgroup_def (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    quotCentralSubgroup hZ φ = Z.map (QuotientGroup.mk' (centralKer hZ φ)) :=
  (rfl)

theorem mem_quotCentralSubgroup_iff (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    {u : G ⧸ centralKer hZ φ} :
    u ∈ quotCentralSubgroup hZ φ ↔ ∃ z ∈ Z, (z : G ⧸ centralKer hZ φ) = u := by
  simp [quotCentralSubgroup_def]

theorem mem_quotCentralSubgroup_of_mem (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) {g : G}
    (hg : g ∈ Z) : QuotientGroup.mk' (centralKer hZ φ) g ∈ quotCentralSubgroup hZ φ :=
  Subgroup.mem_map_of_mem (QuotientGroup.mk' (centralKer hZ φ)) hg

theorem quotCentralSubgroup_le_center (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    quotCentralSubgroup hZ φ ≤ Subgroup.center (G ⧸ centralKer hZ φ) := by
  rintro u hu
  obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hu
  rw [Subgroup.mem_center_iff]
  intro v
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (centralKer hZ φ) v
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hZ hz) g]

scoped instance quotCentralSubgroup_normal (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    (quotCentralSubgroup hZ φ).Normal :=
  Subgroup.normal_of_le_center (quotCentralSubgroup_le_center hZ φ)

/-- The faithful irreducible character `φ̄ : Z / ker φ →* ℂˣ` induced by `φ : Z →* ℂˣ`. -/
noncomputable def inducedChar (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    quotCentralSubgroup hZ φ →* ℂˣ where
  toFun u :=
    φ ⟨(Subgroup.mem_map.mp u.2).choose, (Subgroup.mem_map.mp u.2).choose_spec.1⟩
  map_one' := by
    have hspec := (Subgroup.mem_map.mp (quotCentralSubgroup hZ φ).one_mem).choose_spec
    have hmem : (Subgroup.mem_map.mp (quotCentralSubgroup hZ φ).one_mem).choose ∈
        centralKer hZ φ :=
      (QuotientGroup.eq_one_iff _).mp hspec.2
    exact ((mem_centralKer_iff hZ φ).mp hmem).2
  map_mul' u v := by
    have hu := (Subgroup.mem_map.mp u.2).choose_spec
    have hv := (Subgroup.mem_map.mp v.2).choose_spec
    have huv := (Subgroup.mem_map.mp (u * v).2).choose_spec
    set a := (Subgroup.mem_map.mp u.2).choose
    set b := (Subgroup.mem_map.mp v.2).choose
    set c := (Subgroup.mem_map.mp (u * v).2).choose
    have hq : QuotientGroup.mk' (centralKer hZ φ) c =
        QuotientGroup.mk' (centralKer hZ φ) (a * b) := by
      rw [huv.2, map_mul, hu.2, hv.2]
      rfl
    have hdiff : c * (a * b)⁻¹ ∈ centralKer hZ φ := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' (centralKer hZ φ) (c * (a * b)⁻¹) = 1
      rw [map_mul, map_inv, hq, mul_inv_cancel]
    have hφ1 := ((mem_centralKer_iff hZ φ).mp hdiff).2
    have hmul :
        φ ⟨c, huv.1⟩ * (φ ⟨a, hu.1⟩ * φ ⟨b, hv.1⟩)⁻¹ = 1 := by
      have : (⟨c * (a * b)⁻¹, Z.mul_mem huv.1 (Z.inv_mem (Z.mul_mem hu.1 hv.1))⟩ : Z) =
          ⟨c, huv.1⟩ * (⟨a, hu.1⟩ * ⟨b, hv.1⟩)⁻¹ := rfl
      rw [← map_mul, ← map_inv, ← map_mul]
      exact hφ1
    exact mul_inv_eq_one.mp hmul

theorem mem_quotCentralSubgroup_of_mem_mk (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) {g : G}
    (hg : g ∈ Z) : (g : G ⧸ centralKer hZ φ) ∈ quotCentralSubgroup hZ φ :=
  mem_quotCentralSubgroup_of_mem hZ φ hg

/-- Evaluation of the induced character `φ̄` on the image of `z ∈ Z`. -/
@[simp]
theorem inducedChar_apply (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) (z : Z)
    (hm : ((z : G) : G ⧸ centralKer hZ φ) ∈ quotCentralSubgroup hZ φ :=
      mem_quotCentralSubgroup_of_mem_mk hZ φ z.2) :
    inducedChar hZ φ ⟨((z : G) : G ⧸ centralKer hZ φ), hm⟩ = φ z := by
  dsimp only [inducedChar, MonoidHom.coe_mk, OneHom.coe_mk]
  set a := (Subgroup.mem_map.mp hm).choose
  have ha := (Subgroup.mem_map.mp hm).choose_spec
  have hdiff : a * z.1⁻¹ ∈ centralKer hZ φ := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' (centralKer hZ φ) (a * z.1⁻¹) = 1
    rw [map_mul, map_inv, ha.2, QuotientGroup.mk'_apply, mul_inv_cancel]
  have hφ1 := ((mem_centralKer_iff hZ φ).mp hdiff).2
  have hmul : φ ⟨a, ha.1⟩ * (φ z)⁻¹ = 1 := by
    rw [← map_inv, ← map_mul]
    exact hφ1
  exact mul_inv_eq_one.mp hmul

/-- The induced character `φ̄` on `Z / ker φ` is faithful (`ker φ̄ = ⊥`). -/
@[simp]
theorem inducedChar_ker_eq_bot (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    (inducedChar hZ φ).ker = ⊥ := by
  ext u
  simp only [MonoidHom.mem_ker, Subgroup.mem_bot]
  obtain ⟨z, hz, huz⟩ := Subgroup.mem_map.mp u.2
  rw [QuotientGroup.mk'_apply] at huz
  have hu : u = ⟨(z : G ⧸ centralKer hZ φ), mem_quotCentralSubgroup_of_mem_mk hZ φ hz⟩ :=
    Subtype.ext huz.symm
  rw [hu, inducedChar_apply hZ φ ⟨z, hz⟩]
  constructor
  · intro hφ
    apply Subtype.ext
    exact (QuotientGroup.eq_one_iff z).mpr ((mem_centralKer_iff hZ φ).mpr ⟨hz, hφ⟩)
  · intro h1
    have hq : (z : G ⧸ centralKer hZ φ) = 1 := congrArg Subtype.val h1
    exact ((mem_centralKer_iff hZ φ).mp ((QuotientGroup.eq_one_iff z).mp hq)).2

end CentralCharacters

end Papers.arxiv_2408_16242
