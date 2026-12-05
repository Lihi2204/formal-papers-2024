module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamín García, Alberto G.
   Raggi-Cárdenas, "On fibered Burnside rings, fiber change maps and cyclic fiber groups",
   arXiv:2406.14513, https://arxiv.org/abs/2406.14513v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.BurnsideRing.Fibered.Defs
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Section 2 (Part 1a): The Ghost Ring $\widetilde{B_R^A}(G)$ and Mark Coordinates

This module formalizes the ghost ring and mark-coordinate machinery from Section 2 of Benjamín
García and Alberto G. Raggi-Cárdenas, *On fibered Burnside rings, fiber change maps and cyclic
fiber groups* (`arXiv:2406.14513`):

1. The **ghost ring** $\widetilde{B_R^A}(G) := \left(\prod_{H \le G} R\,\mathrm{Hom}(H, A)\right)^G$
   (`GhostRing R G A`) as the $G$-invariant $R$-subalgebra of
   $\prod_{H \le G} R\,\mathrm{Hom}(H, A)$ under conjugation, with coefficient extraction
   `ghostCoeff` and $G$-invariance `ghostCoeff_conj`.
2. Mark multiplicities $\gamma^G_{(K, \psi), (H, \varphi)} =
   \#\{gH \in G/H \mid K \le {}^g H,\; \psi = {}^g\varphi|_K\}$ (`markMultiplicity`) and
   coordinate marks `pairMark`, `orbitMark`, and `ghostBasis`.
3. Multiplicativity of `ghostBasis` with respect to double-coset multiplication `basisMul`
   (`ghostBasis_basisMul`) and unitality `ghostBasis_top`.

## Main declarations

- `IsGhostInvariant`, `GhostRing`, `ghostCoeff`, `ghostCoeff_conj`: the ghost ring
  $\widetilde{B_R^A}(G)$ and its $G$-invariant coordinates.
- `cosetMarkTerm`, `markMultiplicity`, `pairMark`, `coeff_pairMark`, `pairMark_conj`,
  `orbitMark`, `isGhostInvariant_orbitMark`, `ghostBasis`: mark multiplicities and ghost basis
  elements $\rho_G([H, \varphi]_G)$.
- `ghostBasis_top`, `ghostBasis_basisMul`: unitality and multiplicativity of $\rho_G$ on the
  standard basis of $B_R^A(G)$.

## Source correspondence

- `main.tex` (`\S 2`, lines 180–194):
  - `GhostRing`: $\widetilde{B_R^A}(G) = \left(\prod_{H \le G} R\,\mathrm{Hom}(H, A)\right)^G$.
  - `markMultiplicity`, `orbitMark`, `ghostBasis`: $\gamma^G_{(K,\psi),(H,\varphi)}$ and the
    $K$-th coordinate of $\rho_G([H, \varphi]_G)$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise BigOperators

universe u v

namespace Papers.arxiv_2406_14513

open RepresentationTheory

/-! ### 1. The Ghost Ring $\widetilde{B_R^A}(G)$ -/

section GhostRingDef

private def conjHomMonoidHom {G : Type*} {A : Type*} [Group G] [CommGroup A]
    (g : G) (H : Subgroup G) : (H →* A) →* ((MulAut.conj g • H : Subgroup G) →* A) where
  toFun := Subcharacter.conjHom g
  map_one' := by ext; rfl
  map_mul' := Subcharacter.conjHom_mul_hom g

variable (R : Type*) (G : Type u) (A : Type v) [CommRing R] [Group G] [CommGroup A]

/-- A tuple $f \in \prod_{H \le G} R\,\mathrm{Hom}(H, A)$ is $G$-invariant when
$f(g H g^{-1}) = {}^g f(H)$ for all $g \in G$ and $H \le G$. -/
def IsGhostInvariant (f : ∀ H : Subgroup G, MonoidAlgebra R (H →* A)) : Prop :=
  ∀ (g : G) (H : Subgroup G),
    f (MulAut.conj g • H) = MonoidAlgebra.mapDomain (Subcharacter.conjHom g) (f H)

/-- Unfolding lemma for `IsGhostInvariant`. -/
lemma isGhostInvariant_def (f : ∀ H : Subgroup G, MonoidAlgebra R (H →* A)) :
    IsGhostInvariant R G A f =
      ∀ (g : G) (H : Subgroup G),
        f (MulAut.conj g • H) = MonoidAlgebra.mapDomain (Subcharacter.conjHom g) (f H) := rfl

/-- The **ghost ring** $\widetilde{B_R^A}(G) :=
\left(\prod_{H \le G} R\,\mathrm{Hom}(H, A)\right)^G$
as an $R$-subalgebra of $\prod_{H \le G} R\,\mathrm{Hom}(H, A)$. -/
def GhostRing :
    Subalgebra R (∀ H : Subgroup G, MonoidAlgebra R (H →* A)) where
  carrier := {f | IsGhostInvariant R G A f}
  mul_mem' {f₁ f₂} hf₁ hf₂ g H := by
    change f₁ (MulAut.conj g • H) * f₂ (MulAut.conj g • H) =
      MonoidAlgebra.mapDomain (conjHomMonoidHom g H) (f₁ H * f₂ H)
    rw [hf₁ g H, hf₂ g H]
    let φ := MonoidAlgebra.mapDomainAlgHom (R := R) (A := R) (conjHomMonoidHom (A := A) g H)
    exact (map_mul φ (f₁ H) (f₂ H)).symm
  one_mem' g H := by
    change (1 : MonoidAlgebra R ((MulAut.conj g • H : Subgroup G) →* A)) =
      MonoidAlgebra.mapDomain (conjHomMonoidHom g H) 1
    exact (map_one
      (MonoidAlgebra.mapDomainAlgHom (R := R) (A := R) (conjHomMonoidHom g H))).symm
  add_mem' {f₁ f₂} hf₁ hf₂ g H := by
    change f₁ (MulAut.conj g • H) + f₂ (MulAut.conj g • H) =
      MonoidAlgebra.mapDomain (Subcharacter.conjHom g) (f₁ H + f₂ H)
    rw [hf₁ g H, hf₂ g H, MonoidAlgebra.mapDomain_add]
  zero_mem' g H := by
    change (0 : MonoidAlgebra R ((MulAut.conj g • H : Subgroup G) →* A)) =
      MonoidAlgebra.mapDomain (Subcharacter.conjHom g) 0
    rw [MonoidAlgebra.mapDomain_zero]
  algebraMap_mem' r g H := by
    change MonoidAlgebra.single 1 r =
      MonoidAlgebra.mapDomain (conjHomMonoidHom g H) (MonoidAlgebra.single 1 r)
    rw [MonoidAlgebra.mapDomain_single, map_one]

variable {R G A}

/-- Extracting the $(H, \varphi)$-coefficient of an element in `GhostRing R G A`. -/
def ghostCoeff (x : GhostRing R G A) (p : Subcharacter G A) : R :=
  (x.1 p.subgroup).coeff p.hom

/-- Unfolding lemma for `ghostCoeff`. -/
lemma ghostCoeff_def (x : GhostRing R G A) (p : Subcharacter G A) :
    ghostCoeff x p = (x.1 p.subgroup).coeff p.hom := rfl

@[simp]
lemma ghostCoeff_zero (p : Subcharacter G A) : ghostCoeff (0 : GhostRing R G A) p = 0 := rfl

@[simp]
lemma ghostCoeff_add (x y : GhostRing R G A) (p : Subcharacter G A) :
    ghostCoeff (x + y) p = ghostCoeff x p + ghostCoeff y p := rfl

@[simp]
lemma ghostCoeff_sub (x y : GhostRing R G A) (p : Subcharacter G A) :
    ghostCoeff (x - y) p = ghostCoeff x p - ghostCoeff y p := rfl

@[simp]
lemma ghostCoeff_smul (r : R) (x : GhostRing R G A) (p : Subcharacter G A) :
    ghostCoeff (r • x) p = r * ghostCoeff x p := rfl

/-- Extensionality for `GhostRing R G A`: two ghost elements are equal iff all their
$(H, \varphi)$-coefficients agree. -/
@[ext]
lemma GhostRing.ext_coeff {x y : GhostRing R G A}
    (h : ∀ p : Subcharacter G A, ghostCoeff x p = ghostCoeff y p) : x = y := by
  ext H φ
  exact h ⟨H, φ⟩

private lemma conjHom_injective (g : G) (H : Subgroup G) :
    Function.Injective (Subcharacter.conjHom (A := A) (H := H) g) := by
  intro φ₁ φ₂ h
  ext ⟨x, hx⟩
  have hx' : g * x * g⁻¹ ∈ (MulAut.conj g • H : Subgroup G) :=
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by simpa [mul_assoc] using hx)
  have happ := DFunLike.congr_fun h ⟨g * x * g⁻¹, hx'⟩
  simp only [Subcharacter.conjHom_apply] at happ
  have heq : (⟨g⁻¹ * (g * x * g⁻¹) * g, by
      simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx'⟩ : H) =
      ⟨x, hx⟩ := Subtype.ext (by group)
  simpa [heq] using happ

/-- Ghost coefficients are invariant under $G$-conjugation of subcharacters. -/
@[simp]
lemma ghostCoeff_conj (x : GhostRing R G A) (g : G) (p : Subcharacter G A) :
    ghostCoeff x (g • p) = ghostCoeff x p := by
  change (x.1 (MulAut.conj g • p.subgroup)).coeff (Subcharacter.conjHom g p.hom) =
    (x.1 p.subgroup).coeff p.hom
  rw [x.2 g p.subgroup]
  exact Finsupp.mapDomain_apply_of_injective (conjHom_injective g p.subgroup)
    (x.1 p.subgroup).coeff p.hom

end GhostRingDef

/-! ### 2. Mark Multiplicities and Ghost Basis Elements $\rho_G([H, \varphi]_G)$ -/

section MarkCoords

variable {R : Type*} {G : Type u} {A : Type v} [CommRing R] [Group G] [Finite G] [CommGroup A]

omit [Finite G] in
private lemma conj_smul_subgroup_eq_of_leftRel {H : Subgroup G} {g₁ g₂ : G}
    (hrel : QuotientGroup.leftRel H g₁ g₂) :
    MulAut.conj g₁ • H = MulAut.conj g₂ • H := by
  rw [QuotientGroup.leftRel_apply] at hrel
  have h12 : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
  rw [h12, map_mul, mul_smul]
  congr 1
  ext y
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  have hact : (MulAut.conj (g₁⁻¹ * g₂))⁻¹ • y = (g₁⁻¹ * g₂)⁻¹ * y * (g₁⁻¹ * g₂) := by
    simp [MulAut.smul_def, mul_assoc]
  rw [hact]
  refine ⟨fun hy ↦ H.mul_mem (H.mul_mem (H.inv_mem hrel) hy) hrel, fun hy ↦ ?_⟩
  have hy' : y = (g₁⁻¹ * g₂) * ((g₁⁻¹ * g₂)⁻¹ * y * (g₁⁻¹ * g₂)) * (g₁⁻¹ * g₂)⁻¹ := by group
  rw [hy']
  exact H.mul_mem (H.mul_mem hrel hy) (H.inv_mem hrel)

/-- Single left-coset contribution to the $K$-th mark coordinate of $p = (H, \varphi)$. -/
noncomputable def cosetMarkTerm (p : Subcharacter G A) (K : Subgroup G) :
    G ⧸ p.subgroup → MonoidAlgebra R (K →* A) := by
  classical
  exact Quotient.lift
    (fun g : G ↦
      if h : K ≤ MulAut.conj g • p.subgroup then
        MonoidAlgebra.single ((Subcharacter.conjHom g p.hom).comp (Subgroup.inclusion h)) (1 : R)
      else 0)
    (fun g₁ g₂ hrel ↦ by
      have hsub : MulAut.conj g₁ • p.subgroup = MulAut.conj g₂ • p.subgroup :=
        conj_smul_subgroup_eq_of_leftRel hrel
      have hmem_rel : g₁⁻¹ * g₂ ∈ p.subgroup := QuotientGroup.leftRel_apply.mp hrel
      by_cases h1 : K ≤ MulAut.conj g₁ • p.subgroup
      · have h2 : K ≤ MulAut.conj g₂ • p.subgroup := hsub ▸ h1
        split_ifs
        congr 1
        ext ⟨x, hx⟩
        simp only [MonoidHom.comp_apply, Subgroup.coe_inclusion, Subcharacter.conjHom_apply]
        have h12 : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
        have h2x : g₂⁻¹ * x * g₂ ∈ p.subgroup :=
          Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp (h2 hx)
        have hmem : (g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * x * g₁) * (g₁⁻¹ * g₂) ∈ p.subgroup := by
          convert h2x using 1
          rw [h12]
          group
        have hmem0 : g₁⁻¹ * x * g₁ ∈ p.subgroup :=
          Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp (h1 hx)
        have hmem_conj : (g₁⁻¹ * x * g₁) ∈ (MulAut.conj (g₁⁻¹ * g₂) • p.subgroup : Subgroup G) :=
          Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr hmem
        have htriv := Subcharacter.conjHom_triv_apply hmem_rel p.hom (g₁⁻¹ * x * g₁)
          hmem_conj hmem0
        simp only [Subcharacter.conjHom_apply] at htriv
        refine htriv.symm.trans (congrArg p.hom (Subtype.ext ?_))
        change (g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * x * g₁) * (g₁⁻¹ * g₂) = g₂⁻¹ * x * g₂
        rw [h12]; group
      · have h2 : ¬ (K ≤ MulAut.conj g₂ • p.subgroup) := hsub ▸ h1
        split_ifs
        rfl)

omit [Finite G] in
/-- Evaluating `cosetMarkTerm` on a left coset `QuotientGroup.mk g`. -/
@[simp]
lemma cosetMarkTerm_mk (p : Subcharacter G A) (K : Subgroup G) (g : G) :
    cosetMarkTerm (R := R) p K (QuotientGroup.mk g) =
      let _ := Classical.decPred fun x : G ↦ K ≤ MulAut.conj x • p.subgroup
      if h : K ≤ MulAut.conj g • p.subgroup then
        MonoidAlgebra.single ((Subcharacter.conjHom g p.hom).comp (Subgroup.inclusion h)) (1 : R)
      else 0 := by
  classical
  dsimp [cosetMarkTerm]

omit [Finite G] in
private lemma cosetMarkTerm_apply_eq_one_iff (p q : Subcharacter G A) (c : G ⧸ p.subgroup) :
    (cosetMarkTerm (R := ℤ) p q.subgroup c).coeff q.hom = 1 ↔
      ∃ (g : G), QuotientGroup.mk g = c ∧
        ∃ (h : q.subgroup ≤ MulAut.conj g • p.subgroup),
          (Subcharacter.conjHom g p.hom).comp (Subgroup.inclusion h) = q.hom := by
  classical
  induction c using QuotientGroup.induction_on with | H g₀ =>
  constructor
  · intro h1
    rw [cosetMarkTerm_mk] at h1
    split_ifs at h1 with hle
    · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply] at h1
      split_ifs at h1 with hψ
      · exact ⟨g₀, rfl, hle, hψ⟩
      · exact absurd h1 zero_ne_one
    · simp at h1
  · rintro ⟨g, hgc, hle, hψ⟩
    rw [← hgc, cosetMarkTerm_mk]
    dsimp only
    split_ifs
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left_iff]
    intro hne; exact absurd hψ hne

/-- The mark multiplicity $\gamma^G_{(K, \psi), (H, \varphi)} =
\#\{gH \in G/H \mid K \le {}^g H,\; \psi = {}^g\varphi|_K\}$. -/
noncomputable def markMultiplicity (q p : Subcharacter G A) : ℕ :=
  Nat.card {c : G ⧸ p.subgroup //
    ∃ (g : G), QuotientGroup.mk g = c ∧
      ∃ (h : q.subgroup ≤ MulAut.conj g • p.subgroup),
        (Subcharacter.conjHom g p.hom).comp (Subgroup.inclusion h) = q.hom}

omit [Finite G] in
/-- Unfolding lemma for `markMultiplicity`. -/
lemma markMultiplicity_def (q p : Subcharacter G A) :
    markMultiplicity q p =
      Nat.card {c : G ⧸ p.subgroup //
        ∃ (g : G), QuotientGroup.mk g = c ∧
          ∃ (h : q.subgroup ≤ MulAut.conj g • p.subgroup),
            (Subcharacter.conjHom g p.hom).comp (Subgroup.inclusion h) = q.hom} := rfl

/-- Representative-level $K$-th mark coordinate $\sum_{gH \in G/H,\, K \le {}^g H} {}^g\varphi|_K$
in $R\,\mathrm{Hom}(K, A)$. -/
noncomputable def pairMark (p : Subcharacter G A) (K : Subgroup G) :
    MonoidAlgebra R (K →* A) :=
  let _ := Fintype.ofFinite (G ⧸ p.subgroup)
  ∑ c : G ⧸ p.subgroup, cosetMarkTerm p K c

/-- Unfolding lemma for `pairMark`. -/
lemma pairMark_def (p : Subcharacter G A) (K : Subgroup G) :
    (pairMark p K : MonoidAlgebra R (K →* A)) =
      let _ := Fintype.ofFinite (G ⧸ p.subgroup)
      ∑ c : G ⧸ p.subgroup, cosetMarkTerm p K c := rfl

/-- Coefficient of $\psi \in \mathrm{Hom}(K, A)$ in `pairMark p K` equals
$(\gamma^G_{(K, \psi), p} : R)$. -/
theorem coeff_pairMark (p q : Subcharacter G A) :
    (pairMark (R := R) p q.subgroup).coeff q.hom = (markMultiplicity q p : R) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ p.subgroup)
  have hsum_eval : ∀ s : Finset (G ⧸ p.subgroup),
      (∑ c ∈ s, cosetMarkTerm (R := R) p q.subgroup c).coeff q.hom =
        ∑ c ∈ s, (cosetMarkTerm (R := R) p q.subgroup c).coeff q.hom :=
    fun s ↦ Finset.induction_on s (by simp) fun a s ha _ ↦ by simp [Finset.sum_insert ha]
  rw [pairMark_def, hsum_eval]
  have hterm : ∀ c : G ⧸ p.subgroup,
      (cosetMarkTerm (R := R) p q.subgroup c).coeff q.hom =
        if (cosetMarkTerm (R := ℤ) p q.subgroup c).coeff q.hom = 1 then (1 : R) else 0 := by
    intro c
    induction c using QuotientGroup.induction_on with | H g₀ =>
    simp only [cosetMarkTerm_mk]
    split_ifs with h1 h2 h3
    · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left_iff] at h2
      by_cases hψ : (Subcharacter.conjHom g₀ p.hom).comp (Subgroup.inclusion h1) = q.hom <;>
        simp_all
    · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply] at h2 ⊢
      by_cases hψ : (Subcharacter.conjHom g₀ p.hom).comp (Subgroup.inclusion h1) = q.hom <;>
        simp_all
    · exact absurd (show (0 : ℤ) = 1 from h3) zero_ne_one
    · rfl
  rw [Finset.sum_congr rfl fun c _ ↦ hterm c]
  rw [Finset.sum_boole, ← Fintype.card_subtype, markMultiplicity_def, Nat.card_eq_fintype_card]
  congr 1
  exact Fintype.card_congr
    { toFun := fun ⟨c, hc⟩ ↦ ⟨c, (cosetMarkTerm_apply_eq_one_iff p q c).mp hc⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨c, (cosetMarkTerm_apply_eq_one_iff p q c).mpr hc⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Conjugating $p = (H, \varphi)$ by $g \in G$ leaves `pairMark p K` invariant. -/
theorem pairMark_conj (g : G) (p : Subcharacter G A) (K : Subgroup G) :
    pairMark (R := R) (g • p) K = pairMark (R := R) p K := by
  classical
  let _ := Fintype.ofFinite (G ⧸ p.subgroup)
  let _ := Fintype.ofFinite (G ⧸ (g • p).subgroup)
  let e : G ⧸ p.subgroup ≃ G ⧸ (g • p).subgroup :=
    { toFun := Quotient.map' (fun x ↦ x * g⁻¹) fun x₁ x₂ h ↦ by
        rw [QuotientGroup.leftRel_apply] at h ⊢
        change (x₁ * g⁻¹)⁻¹ * (x₂ * g⁻¹) ∈ MulAut.conj g • p.subgroup
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
        simpa [mul_assoc, mul_inv_rev] using h
      invFun := Quotient.map' (fun y ↦ y * g) fun y₁ y₂ h ↦ by
        rw [QuotientGroup.leftRel_apply] at h ⊢
        change y₁⁻¹ * y₂ ∈ MulAut.conj g • p.subgroup at h
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at h
        simpa [mul_assoc, mul_inv_rev] using h
      left_inv := fun c ↦ Quotient.inductionOn' c fun x ↦ by
        change QuotientGroup.mk (x * g⁻¹ * g) = QuotientGroup.mk x
        rw [inv_mul_cancel_right]
      right_inv := fun c ↦ Quotient.inductionOn' c fun y ↦ by
        change QuotientGroup.mk (y * g * g⁻¹) = QuotientGroup.mk y
        rw [mul_inv_cancel_right] }
  rw [pairMark_def, pairMark_def]
  symm
  refine Fintype.sum_equiv e (fun c ↦ cosetMarkTerm (R := R) p K c)
    (fun c ↦ cosetMarkTerm (R := R) (g • p) K c) fun c ↦ ?_
  induction c using QuotientGroup.induction_on with | H x =>
  change cosetMarkTerm p K (QuotientGroup.mk x) =
    cosetMarkTerm (g • p) K (QuotientGroup.mk (x * g⁻¹))
  rw [cosetMarkTerm_mk, cosetMarkTerm_mk]
  have hsub : MulAut.conj (x * g⁻¹) • (g • p).subgroup = MulAut.conj x • p.subgroup := by
    rw [Subcharacter.smul_subgroup, ← mul_smul, ← map_mul, inv_mul_cancel_right]
  by_cases h1 : K ≤ MulAut.conj x • p.subgroup
  · have h2 : K ≤ MulAut.conj (x * g⁻¹) • (g • p).subgroup := hsub.symm ▸ h1
    split_ifs
    congr 1; ext ⟨y, hy⟩
    simp only [MonoidHom.comp_apply, Subgroup.coe_inclusion, Subcharacter.conjHom_apply,
      Subcharacter.smul_hom_apply]
    exact congrArg p.hom (Subtype.ext (by group))
  · have h2 : ¬ (K ≤ MulAut.conj (x * g⁻¹) • (g • p).subgroup) := hsub.symm ▸ h1
    split_ifs
    rfl

/-- Orbit-level $K$-th mark coordinate $\rho_G([H, \varphi]_G)_K \in R\,\mathrm{Hom}(K, A)$. -/
noncomputable def orbitMark (o : SubcharacterOrbit G A) (K : Subgroup G) :
    MonoidAlgebra R (K →* A) :=
  Quotient.lift (fun p ↦ pairMark p K)
    (fun _ p₂ h ↦ by obtain ⟨g, rfl⟩ := h; exact pairMark_conj g p₂ K) o

/-- Unfolding lemma for `orbitMark`. -/
lemma orbitMark_def (o : SubcharacterOrbit G A) (K : Subgroup G) :
    (orbitMark o K : MonoidAlgebra R (K →* A)) =
      Quotient.lift (fun p ↦ pairMark p K)
        (fun _ p₂ h ↦ by obtain ⟨g, rfl⟩ := h; exact pairMark_conj g p₂ K) o := rfl

/-- Evaluating `orbitMark` on an orbit class `SubcharacterOrbit.mk p`. -/
@[simp]
lemma orbitMark_mk (p : Subcharacter G A) (K : Subgroup G) :
    orbitMark (R := R) (SubcharacterOrbit.mk p) K = pairMark p K := rfl

/-- Every `orbitMark o` is $G$-invariant, hence belongs to `GhostRing R G A`. -/
theorem isGhostInvariant_orbitMark (o : SubcharacterOrbit G A) :
    IsGhostInvariant R G A (orbitMark o) := by
  classical
  induction o using SubcharacterOrbit.ind with | h p =>
  intro g K
  let _ := Fintype.ofFinite (G ⧸ p.subgroup)
  let e : G ⧸ p.subgroup ≃ G ⧸ p.subgroup :=
    { toFun := Quotient.map' (fun x ↦ g⁻¹ * x) fun x₁ x₂ h ↦ by
        rw [QuotientGroup.leftRel_apply] at h ⊢
        simpa [mul_assoc] using h
      invFun := Quotient.map' (fun x ↦ g * x) fun x₁ x₂ h ↦ by
        rw [QuotientGroup.leftRel_apply] at h ⊢
        simpa [mul_assoc] using h
      left_inv := fun c ↦ Quotient.inductionOn' c fun x ↦ by
        change QuotientGroup.mk (g * (g⁻¹ * x)) = QuotientGroup.mk x
        rw [mul_inv_cancel_left]
      right_inv := fun c ↦ Quotient.inductionOn' c fun x ↦ by
        change QuotientGroup.mk (g⁻¹ * (g * x)) = QuotientGroup.mk x
        rw [inv_mul_cancel_left] }
  change pairMark (R := R) p (MulAut.conj g • K) =
    MonoidAlgebra.mapDomainAlgHom (R := R) (A := R) (conjHomMonoidHom g K)
      (pairMark (R := R) p K)
  rw [pairMark_def, pairMark_def, map_sum]
  refine Fintype.sum_equiv e (fun c ↦ cosetMarkTerm (R := R) p (MulAut.conj g • K) c)
    (fun c ↦ MonoidAlgebra.mapDomain (R := R) (Subcharacter.conjHom g)
      (cosetMarkTerm (R := R) p K c))
    fun c ↦ ?_
  induction c using QuotientGroup.induction_on with | H x =>
  change cosetMarkTerm p (MulAut.conj g • K) (QuotientGroup.mk x) =
    MonoidAlgebra.mapDomain (R := R) (Subcharacter.conjHom g)
      (cosetMarkTerm p K (QuotientGroup.mk (g⁻¹ * x)))
  rw [cosetMarkTerm_mk, cosetMarkTerm_mk]
  have hiff : MulAut.conj g • K ≤ MulAut.conj x • p.subgroup ↔
      K ≤ MulAut.conj (g⁻¹ * x) • p.subgroup := by
    have hx : MulAut.conj x • p.subgroup =
        MulAut.conj g • (MulAut.conj (g⁻¹ * x) • p.subgroup) := by
      rw [← mul_smul, ← map_mul, mul_inv_cancel_left]
    rw [hx, Subgroup.pointwise_smul_le_pointwise_smul_iff]
  by_cases h1 : K ≤ MulAut.conj (g⁻¹ * x) • p.subgroup
  · have h2 : MulAut.conj g • K ≤ MulAut.conj x • p.subgroup := hiff.mpr h1
    split_ifs
    rw [MonoidAlgebra.mapDomain_single]
    congr 1; ext ⟨y, hy⟩
    simp only [MonoidHom.comp_apply, Subgroup.coe_inclusion, Subcharacter.conjHom_apply]
    exact congrArg p.hom (Subtype.ext (by group))
  · have h2 : ¬ (MulAut.conj g • K ≤ MulAut.conj x • p.subgroup) := mt hiff.mp h1
    split_ifs
    rw [MonoidAlgebra.mapDomain_zero]

variable (R) in
/-- Ghost-ring element $\rho_G(o) \in \widetilde{B_R^A}(G)$ attached to a basis orbit $o$. -/
noncomputable def ghostBasis (o : SubcharacterOrbit G A) :
    GhostRing R G A :=
  ⟨orbitMark o, isGhostInvariant_orbitMark o⟩

/-- On $1 = [G, 1]_G$, `ghostBasis` evaluates to $1 \in \widetilde{B_R^A}(G)$. -/
@[simp]
theorem ghostBasis_top :
    ghostBasis R (SubcharacterOrbit.mk (⟨(⊤ : Subgroup G), 1⟩ : Subcharacter G A)) = 1 := by
  classical
  refine GhostRing.ext_coeff fun ⟨K, φ⟩ ↦ ?_
  let _ := Fintype.ofFinite (G ⧸ (⊤ : Subgroup G))
  have hsub : Subsingleton (G ⧸ (⊤ : Subgroup G)) :=
    ⟨fun c₁ c₂ ↦ Quotient.inductionOn₂' c₁ c₂ fun _ _ ↦
      QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
  change (pairMark (R := R) ⟨⊤, 1⟩ K).coeff φ = (1 : MonoidAlgebra R (K →* A)).coeff φ
  rw [pairMark_def, Fintype.sum_subsingleton _ (QuotientGroup.mk 1), cosetMarkTerm_mk]
  dsimp only
  split_ifs with hle
  · have h1 : (Subcharacter.conjHom (1 : G) (1 : (⊤ : Subgroup G) →* A)).comp
        (Subgroup.inclusion hle) = 1 := by ext; rfl
    rw [h1]; rfl
  · exact absurd (le_top.trans_eq (by simp : (⊤ : Subgroup G) = MulAut.conj (1 : G) • ⊤)) hle

private noncomputable def doubleCosetCosetEquiv (H L : Subgroup G) :
    (Σ d : DoubleCoset.Quotient (H : Set G) L,
        G ⧸ (H ⊓ (MulAut.conj d.out • L))) ≃
      (G ⧸ H) × (G ⧸ L) :=
  Equiv.ofBijective
    (fun ⟨d, c⟩ ↦
      (Quotient.lift (fun g : G ↦ (QuotientGroup.mk g : G ⧸ H)) (fun g₁ g₂ h ↦ by
          have h' : g₁⁻¹ * g₂ ∈ H ⊓ (MulAut.conj d.out • L) := QuotientGroup.leftRel_apply.mp h
          exact QuotientGroup.eq.mpr h'.1) c,
       Quotient.lift (fun g : G ↦ (QuotientGroup.mk (g * d.out) : G ⧸ L)) (fun g₁ g₂ h ↦ by
          have h' : g₁⁻¹ * g₂ ∈ H ⊓ (MulAut.conj d.out • L) := QuotientGroup.leftRel_apply.mp h
          refine QuotientGroup.eq.mpr ?_
          have h2 : d.out⁻¹ * (g₁⁻¹ * g₂) * d.out ∈ L :=
            Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp h'.2
          convert h2 using 1
          group) c))
    ⟨by
      rintro ⟨d₁, c₁⟩ ⟨d₂, c₂⟩ heq
      induction c₁ using QuotientGroup.induction_on with | H g₁ =>
      induction c₂ using QuotientGroup.induction_on with | H g₂ =>
      obtain ⟨hH, hL⟩ := Prod.mk.inj heq
      dsimp only [Quotient.lift_mk] at hH hL
      rw [QuotientGroup.eq] at hH hL
      have hd : d₁ = d₂ := by
        rw [← DoubleCoset.out_eq' d₁, ← DoubleCoset.out_eq' d₂]
        have hL' : d₁.out⁻¹ * (g₁⁻¹ * g₂) * d₂.out ∈ L := by
          convert hL using 1
          group
        exact DoubleCoset.eq.mpr ⟨(g₁⁻¹ * g₂)⁻¹, H.inv_mem hH, d₁.out⁻¹ * (g₁⁻¹ * g₂) * d₂.out,
          hL', by group⟩
      subst hd
      refine Sigma.ext rfl (heq_of_eq (QuotientGroup.eq.mpr ⟨hH, ?_⟩))
      refine Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr ?_
      convert hL using 1
      simp [MulAut.smul_def, mul_assoc],
     by
      rintro ⟨c₁, c₂⟩
      induction c₁ using QuotientGroup.induction_on with | H g₁ =>
      induction c₂ using QuotientGroup.induction_on with | H g₂ =>
      let d : DoubleCoset.Quotient (H : Set G) L := DoubleCoset.mk H L (g₁⁻¹ * g₂)
      have hout : DoubleCoset.mk H L d.out = d := DoubleCoset.out_eq' d
      obtain ⟨h, hh, l, hl, hrel⟩ := DoubleCoset.eq.mp hout
      refine ⟨⟨d, QuotientGroup.mk (g₁ * h)⟩, Prod.ext ?_ ?_⟩
      · dsimp only [Quotient.lift_mk]
        exact QuotientGroup.eq.mpr (by simpa using hh)
      · dsimp only [Quotient.lift_mk]
        refine QuotientGroup.eq.mpr ?_
        have heq : (g₁ * h * d.out)⁻¹ * g₂ = l := by
          calc (g₁ * h * d.out)⁻¹ * g₂
              = d.out⁻¹ * h⁻¹ * (g₁⁻¹ * g₂) := by group
            _ = d.out⁻¹ * h⁻¹ * (h * d.out * l) := by rw [← hrel]
            _ = l := by group
        rw [heq]; exact hl⟩

/-- Multiplicativity of `ghostBasis` with respect to double-coset multiplication `basisMul`. -/
theorem ghostBasis_basisMul (o₁ o₂ : SubcharacterOrbit G A) :
    (∑ d ∈ (FiberedBurnsideAlgebra.basisMul (R := ℤ) o₁ o₂).support,
        (FiberedBurnsideAlgebra.basisMul (R := ℤ) o₁ o₂).coeff d • ghostBasis R d) =
      ghostBasis R o₁ * ghostBasis R o₂ := by
  classical
  induction o₁ using SubcharacterOrbit.ind with | h p₁ =>
  induction o₂ using SubcharacterOrbit.ind with | h p₂ =>
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup)
  let _ := Fintype.ofFinite (G ⧸ p₁.subgroup)
  let _ := Fintype.ofFinite (G ⧸ p₂.subgroup)
  have hterm : ∀ d : DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup,
      FiberedBurnsideAlgebra.doubleCosetTerm p₁ p₂ d =
        SubcharacterOrbit.mk
          ⟨p₁.subgroup ⊓ (MulAut.conj d.out • p₂.subgroup),
            p₁.hom.comp (Subgroup.inclusion inf_le_left) *
              (Subcharacter.conjHom d.out p₂.hom).comp (Subgroup.inclusion inf_le_right)⟩ := by
    intro d
    conv_lhs => rw [← DoubleCoset.out_eq' d, FiberedBurnsideAlgebra.doubleCosetTerm_mk]
  have hsum_eq :
      (∑ o ∈ (FiberedBurnsideAlgebra.basisMul (R := ℤ) (SubcharacterOrbit.mk p₁)
          (SubcharacterOrbit.mk p₂)).support,
        (FiberedBurnsideAlgebra.basisMul (R := ℤ) (SubcharacterOrbit.mk p₁)
          (SubcharacterOrbit.mk p₂)).coeff o • ghostBasis R o) =
      ∑ d : DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup,
        ghostBasis R (FiberedBurnsideAlgebra.doubleCosetTerm p₁ p₂ d) := by
    have h1 :
        (∑ o ∈ (FiberedBurnsideAlgebra.basisMul (R := ℤ) (SubcharacterOrbit.mk p₁)
            (SubcharacterOrbit.mk p₂)).support,
          (FiberedBurnsideAlgebra.basisMul (R := ℤ) (SubcharacterOrbit.mk p₁)
            (SubcharacterOrbit.mk p₂)).coeff o • ghostBasis R o) =
        ∑ o ∈ (FiberedBurnsideAlgebra.basisMul (R := ℤ) (SubcharacterOrbit.mk p₁)
            (SubcharacterOrbit.mk p₂)).support,
          ∑ d : DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup,
            (FiberedBurnsideAlgebra.basis
              (FiberedBurnsideAlgebra.doubleCosetTerm p₁ p₂ d) :
                FiberedBurnsideRing G A).coeff o • ghostBasis R o := by
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      rw [FiberedBurnsideAlgebra.basisMul_mk, FiberedBurnsideAlgebra.coeff_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [hterm d]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hmem : FiberedBurnsideAlgebra.doubleCosetTerm p₁ p₂ d ∈
        (FiberedBurnsideAlgebra.basisMul (R := ℤ) (SubcharacterOrbit.mk p₁)
          (SubcharacterOrbit.mk p₂)).support := by
      rw [FiberedBurnsideAlgebra.mem_support_iff, FiberedBurnsideAlgebra.basisMul_mk,
        FiberedBurnsideAlgebra.coeff_sum]
      simp only [FiberedBurnsideAlgebra.coeff_basis]
      have hpos : 0 < ∑ i : DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup,
          if SubcharacterOrbit.mk
              ⟨p₁.subgroup ⊓ (MulAut.conj i.out • p₂.subgroup),
                p₁.hom.comp (Subgroup.inclusion inf_le_left) *
                  (Subcharacter.conjHom i.out p₂.hom).comp (Subgroup.inclusion inf_le_right)⟩ =
              FiberedBurnsideAlgebra.doubleCosetTerm p₁ p₂ d then (1 : ℤ) else 0 :=
        Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> omega)
          ⟨d, Finset.mem_univ d, by rw [← hterm d]; simp⟩
      exact ne_of_gt hpos
    rw [Finset.sum_eq_single (FiberedBurnsideAlgebra.doubleCosetTerm p₁ p₂ d)]
    · simp
    · intro o _ hne
      rw [FiberedBurnsideAlgebra.coeff_basis_of_ne hne.symm, zero_zsmul]
    · intro hnot; exact absurd hmem hnot
  rw [hsum_eq]
  refine Subtype.ext (funext fun K ↦ ?_)
  have hcoe : ((∑ d, ghostBasis R (FiberedBurnsideAlgebra.doubleCosetTerm p₁ p₂ d) :
      GhostRing R G A) : ∀ H : Subgroup G, MonoidAlgebra R (H →* A)) =
      ∑ d, (ghostBasis R (FiberedBurnsideAlgebra.doubleCosetTerm p₁ p₂ d)).1 :=
    map_sum (GhostRing R G A).val _ _
  rw [hcoe, Finset.sum_apply]
  simp_rw [hterm]
  change ∑ d : DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup,
      pairMark (R := R)
        ⟨p₁.subgroup ⊓ (MulAut.conj d.out • p₂.subgroup),
          p₁.hom.comp (Subgroup.inclusion inf_le_left) *
            (Subcharacter.conjHom d.out p₂.hom).comp (Subgroup.inclusion inf_le_right)⟩ K =
    pairMark (R := R) p₁ K * pairMark (R := R) p₂ K
  simp_rw [pairMark_def]
  let _ : ∀ d : DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup,
      Fintype (G ⧸ (p₁.subgroup ⊓ (MulAut.conj d.out • p₂.subgroup))) :=
    fun _ ↦ Fintype.ofFinite _
  have hbi := Fintype.sum_equiv (doubleCosetCosetEquiv p₁.subgroup p₂.subgroup)
    (fun ⟨d, c⟩ ↦ cosetMarkTerm (R := R)
      ⟨p₁.subgroup ⊓ (MulAut.conj d.out • p₂.subgroup),
        p₁.hom.comp (Subgroup.inclusion inf_le_left) *
          (Subcharacter.conjHom d.out p₂.hom).comp (Subgroup.inclusion inf_le_right)⟩ K c)
    (fun ⟨c₁, c₂⟩ ↦ cosetMarkTerm (R := R) p₁ K c₁ * cosetMarkTerm (R := R) p₂ K c₂)
    (by
      rintro ⟨d, c⟩
      induction c using QuotientGroup.induction_on with | H g =>
      change cosetMarkTerm (R := R) _ K (QuotientGroup.mk g) =
        cosetMarkTerm (R := R) p₁ K (QuotientGroup.mk g) *
          cosetMarkTerm (R := R) p₂ K (QuotientGroup.mk (g * d.out))
      rw [cosetMarkTerm_mk, cosetMarkTerm_mk, cosetMarkTerm_mk]
      dsimp only
      have hsub : MulAut.conj g • (p₁.subgroup ⊓ (MulAut.conj d.out • p₂.subgroup)) =
          (MulAut.conj g • p₁.subgroup) ⊓ (MulAut.conj (g * d.out) • p₂.subgroup) := by
        rw [Subgroup.smul_inf, ← mul_smul, ← map_mul]
      have hiff : K ≤ MulAut.conj g • (p₁.subgroup ⊓ (MulAut.conj d.out • p₂.subgroup)) ↔
          K ≤ MulAut.conj g • p₁.subgroup ∧ K ≤ MulAut.conj (g * d.out) • p₂.subgroup := by
        rw [hsub, le_inf_iff]
      by_cases h1 : K ≤ MulAut.conj g • p₁.subgroup
      · by_cases h2 : K ≤ MulAut.conj (g * d.out) • p₂.subgroup
        · have h12 : K ≤ MulAut.conj g • (p₁.subgroup ⊓ (MulAut.conj d.out • p₂.subgroup)) :=
            hiff.mpr ⟨h1, h2⟩
          split_ifs
          rw [MonoidAlgebra.single_mul_single, one_mul]
          congr 1; ext ⟨x, hx⟩
          simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, Subgroup.coe_inclusion,
            Subcharacter.conjHom_apply]
          congr 1
          exact congrArg p₂.hom (Subtype.ext (by group))
        · have h12 : ¬ (K ≤ MulAut.conj g • (p₁.subgroup ⊓ (MulAut.conj d.out • p₂.subgroup))) :=
            fun h ↦ h2 (hiff.mp h).2
          split_ifs
          rw [mul_zero]
      · have h12 : ¬ (K ≤ MulAut.conj g • (p₁.subgroup ⊓ (MulAut.conj d.out • p₂.subgroup))) :=
          fun h ↦ h1 (hiff.mp h).1
        split_ifs
        all_goals rw [zero_mul])
  rw [Fintype.sum_sigma, Fintype.sum_prod_type, ← Finset.sum_mul_sum] at hbi
  exact hbi

end MarkCoords

end Papers.arxiv_2406_14513
