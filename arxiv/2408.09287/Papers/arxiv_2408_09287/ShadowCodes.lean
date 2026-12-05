module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Tasbihi, Frank R. Kschischang, "On
   Binary Shadow Codes", arXiv:2408.09287 (v1), https://arxiv.org/abs/2408.09287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09287.KummerCurveBound
public import TauCeti.InformationTheory.Coding.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Binary Shadow Codes: Construction and Linear Structure

This module formalizes the core definitions and Theorem 3(a)–(b) of Subsection 3.1 of Amir Tasbihi
and Frank R. Kschischang, *"On Binary Shadow Codes"* (`arXiv:2408.09287v1`).

## Main declarations

1. **Quadratic logarithmic homomorphism and primitive elements** (Subsection 3.1):
   - `lgVal`, `lgHom`: the nontrivial homomorphism
     $\lg : F^\times \to \mathrm{Multiplicative}(\mathrm{ZMod}\,2)$ for a finite field $F$ of odd
     characteristic (`ringChar F ≠ 2`), together with uniqueness (`eq_lgHom_of_nontrivial`), square
     characterization (`lgHom_eq_one_iff_isSquare`), and primitive-element evaluation
     (`lgVal_zpow_of_generator`).
   - `IsFieldPrimitiveElement`: predicate for a primitive element $\alpha \in F$ generating
     $F^\times$, with `IsFieldPrimitiveElement.not_isSquare` and `exists_isFieldPrimitiveElement`.
2. **Basic polynomial sets, generated submonoid, and Definition 1** (Eqs. (2)–(6)):
   - `nonVanishingSubmonoid`:
     $\mathcal{N}_{\mathcal{E}} = \{P \in F[x] : \forall \beta \in \mathcal{E},\ P(\beta) \ne 0\}$.
   - `IsBasicPolynomialSet`: valid basic polynomial set
     $\mathcal{B} \subseteq \mathcal{N}_{\mathcal{E}}$ matching conditions (i) and (ii).
   - `generatedSubmonoid`: $\mathcal{S}_{\mathcal{B}} = \langle \mathcal{B} \rangle$.
   - `shadowEval`, `shadowEvalHom`: evaluation map
     $\Lambda_{\mathcal{E}} : \mathcal{N}_{\mathcal{E}} \to (\mathcal{E} \to \mathrm{ZMod}\,2)$.
   - `binaryShadowCodeSet`, `binaryShadowCode`: Definition 1 ($C(\mathcal{E}, \mathcal{B}) =
     \Lambda_{\mathcal{E}}(\mathcal{S}_{\mathcal{B}})$ as both a `Set` and a canonical
     `TauCeti.LinearCode (ZMod 2) ℰ`).
   - `basicTotalDegree`, `shadowDelta`: total degree $d_{\mathcal{B}}$ and distance bound
     $\Delta(\mathcal{E}, \mathcal{B})$ (Eq. (6)).
3. **Theorem 3(a)–(b)**:
   - `thm_shadow_code_eq_span`: $C(\mathcal{E}, \mathcal{B})$ is a binary linear code of length
     $|\mathcal{E}|$ equal to $\mathrm{span}_{\mathbb{F}_2}(\Lambda_{\mathcal{E}}(\mathcal{B}))$.

## Source correspondence
- Subsection 3.1 (`main.tex` lines 235–321), Eqs. (2)–(6), Definition 1, and Theorem 3(a)–(b)
  (`thm:shadow code properties`), `arXiv:2408.09287v1`.

## Formalization Notes
None.
-/

public section

noncomputable section

open Finset Polynomial TauCeti
open scoped BigOperators

namespace Papers.arxiv_2408_09287

/-! ### 1. Quadratic logarithmic homomorphism $\lg : F^\times \to \mathbb{Z}/2\mathbb{Z}$ -/

/-- The logarithmic quadratic character map $\lg : F \to \mathbb{Z}/2\mathbb{Z}$ sending squares
(including $0$) to $0$ and non-squares to $1$ (Subsection 3.1, lines 238–242). -/
def lgVal {F : Type*} [Field F] (β : F) : ZMod 2 :=
  let _ := Classical.propDecidable
  if IsSquare β then 0 else 1

theorem lgVal_def {F : Type*} [Field F] (β : F) :
    lgVal β = (let _ := Classical.propDecidable; if IsSquare β then 0 else 1) := by rfl

@[simp]
theorem lgVal_eq_zero_iff {F : Type*} [Field F] {β : F} :
    lgVal β = 0 ↔ IsSquare β := by
  classical
  simp [lgVal]

@[simp]
theorem lgVal_eq_one_iff {F : Type*} [Field F] {β : F} :
    lgVal β = 1 ↔ ¬ IsSquare β := by
  classical
  simp [lgVal]

@[simp]
theorem lgVal_one {F : Type*} [Field F] : lgVal (1 : F) = 0 :=
  lgVal_eq_zero_iff.mpr IsSquare.one

/-- Over a finite field $F$, $\lg(\beta_1 \beta_2) = \lg(\beta_1) + \lg(\beta_2)$ for all
$\beta_1, \beta_2 \in F^\times$ (in characteristic $2$, every element is a square so both sides
equal $0$). -/
theorem lgVal_mul_of_ne_zero {F : Type*} [Field F] [Finite F]
    {β₁ β₂ : F} (h₁ : β₁ ≠ 0) (h₂ : β₂ ≠ 0) :
    lgVal (β₁ * β₂) = lgVal β₁ + lgVal β₂ := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hq_iff : ∀ x : F, x ≠ 0 → (IsSquare x ↔ quadraticChar F x = 1) := fun x hx ↦
    (quadraticChar_one_iff_isSquare hx).symm
  have hq_dich : ∀ x : F, x ≠ 0 → ¬ IsSquare x → quadraticChar F x = -1 := fun x hx hns ↦ by
    rcases quadraticChar_dichotomy hx with h1 | hm1
    · exact False.elim (hns ((hq_iff x hx).mpr h1))
    · exact hm1
  have h12 : β₁ * β₂ ≠ 0 := mul_ne_zero h₁ h₂
  by_cases hs₁ : IsSquare β₁ <;> by_cases hs₂ : IsSquare β₂
  · have hs12 : IsSquare (β₁ * β₂) := hs₁.mul hs₂
    simp [lgVal, hs₁, hs₂, hs12]
  · have hns12 : ¬ IsSquare (β₁ * β₂) := by
      rw [hq_iff _ h12, map_mul, (hq_iff _ h₁).mp hs₁, hq_dich _ h₂ hs₂, one_mul]
      decide
    simp [lgVal, hs₁, hs₂, hns12]
  · have hns12 : ¬ IsSquare (β₁ * β₂) := by
      rw [hq_iff _ h12, map_mul, hq_dich _ h₁ hs₁, (hq_iff _ h₂).mp hs₂, mul_one]
      decide
    simp [lgVal, hs₁, hs₂, hns12]
  · have hs12 : IsSquare (β₁ * β₂) := by
      rw [hq_iff _ h12, map_mul, hq_dich _ h₁ hs₁, hq_dich _ h₂ hs₂]
      norm_num
    have hadd : (1 : ZMod 2) + 1 = 0 := by decide
    simp [lgVal, hs₁, hs₂, hs12, hadd]

/-- Bundled group homomorphism $\lg : F^\times \to \mathrm{Multiplicative}(\mathrm{ZMod}\,2)$ for a
finite field $F$ (Subsection 3.1, line 238). -/
def lgHom {F : Type*} [Field F] [Finite F] :
    Fˣ →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (lgVal (u : F))
  map_one' := by simp [lgVal_one]
  map_mul' u v := by
    rw [Units.val_mul, lgVal_mul_of_ne_zero u.ne_zero v.ne_zero, ofAdd_add]

@[simp]
theorem toAdd_lgHom_apply {F : Type*} [Field F] [Finite F] (u : Fˣ) :
    Multiplicative.toAdd (lgHom u) = lgVal (u : F) := by rfl

/-- A unit $\beta \in F^\times$ lies in $\ker(\lg)$ if and only if $\beta$ is a square in $F$
(Subsection 3.1, lines 241–242). -/
theorem lgHom_eq_one_iff_isSquare {F : Type*} [Field F] [Finite F] (u : Fˣ) :
    lgHom u = 1 ↔ IsSquare (u : F) := by
  rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_lgHom_apply, toAdd_one, lgVal_eq_zero_iff]

/-- Any generator $\alpha$ of the cyclic group $F^\times$ in a finite field $F$ of odd
characteristic is a non-square in $F$. -/
theorem not_isSquare_of_generator {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2)
    {α : Fˣ} (hα : ∀ u : Fˣ, u ∈ Subgroup.zpowers α) :
    ¬ IsSquare (α : F) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' (F := F) hchar
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hα u)
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := fun h0 ↦ α.ne_zero (by rw [hr, h0, mul_zero])
  set ru : Fˣ := Units.mk0 r hr0
  have hα_sq : α = ru ^ 2 := Units.ext (by simp [ru, sq, hr])
  have hu_sq : IsSquare (u : F) := by
    have hval := congrArg (fun v : Fˣ ↦ (v : F)) hk
    rw [hα_sq, ← zpow_natCast ru 2, ← zpow_mul, mul_comm _ k, zpow_mul,
      zpow_natCast] at hval
    exact ⟨((ru ^ k : Fˣ) : F), by simpa [sq, Units.val_pow_eq_pow_val] using hval.symm⟩
  have h1 : quadraticChar F (u : F) = 1 := (quadraticChar_one_iff_isSquare u.ne_zero).mpr hu_sq
  omega

/-- An element $\alpha \in F$ is a **primitive element** of the field $F$ if $\alpha$ is a unit
whose powers generate the multiplicative group $F^\times$ (Subsection 3.1, lines 240, 261). -/
def IsFieldPrimitiveElement {F : Type*} [Field F] (α : F) : Prop :=
  ∃ u : Fˣ, (u : F) = α ∧ ∀ v : Fˣ, v ∈ Subgroup.zpowers u

theorem isFieldPrimitiveElement_def {F : Type*} [Field F] (α : F) :
    IsFieldPrimitiveElement α = (∃ u : Fˣ, (u : F) = α ∧ ∀ v : Fˣ, v ∈ Subgroup.zpowers u) := by
  rfl

@[simp]
theorem isFieldPrimitiveElement_iff {F : Type*} [Field F] {α : F} :
    IsFieldPrimitiveElement α ↔ ∃ u : Fˣ, (u : F) = α ∧ ∀ v : Fˣ, v ∈ Subgroup.zpowers u := by
  rfl

/-- Every primitive element $\alpha$ of $F$ is nonzero. -/
theorem IsFieldPrimitiveElement.ne_zero {F : Type*} [Field F] {α : F}
    (hα : IsFieldPrimitiveElement α) : α ≠ 0 := by
  obtain ⟨u, rfl, _⟩ := hα
  exact u.ne_zero

/-- Over a finite field $F$ of odd characteristic, every primitive element $\alpha$ of $F$ is a
non-square in $F$. -/
theorem IsFieldPrimitiveElement.not_isSquare {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {α : F} (hα : IsFieldPrimitiveElement α) : ¬ IsSquare α := by
  obtain ⟨u, rfl, hu⟩ := hα
  exact not_isSquare_of_generator hchar hu

/-- Every finite field $F$ admits a primitive element $\alpha \in F$. -/
theorem exists_isFieldPrimitiveElement (F : Type*) [Field F] [Finite F] :
    ∃ α : F, IsFieldPrimitiveElement α := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  exact ⟨(u : F), u, rfl, hu⟩

/-- For any primitive element $\alpha \in F^\times$ of a finite field $F$ of odd characteristic and
every $k \in \mathbb{Z}$, $\lg(\alpha^k) = (k : \mathrm{ZMod}\,2)$ (Subsection 3.1,
lines 240–241). -/
theorem lgVal_zpow_of_generator {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2)
    {α : Fˣ} (hα : ∀ u : Fˣ, u ∈ Subgroup.zpowers α) (k : ℤ) :
    lgVal (((α ^ k : Fˣ) : F)) = (k : ZMod 2) := by
  have hns : ¬ IsSquare (α : F) := not_isSquare_of_generator hchar hα
  have hα1 : lgVal (α : F) = 1 := lgVal_eq_one_iff.mpr hns
  have hhom : Multiplicative.toAdd (lgHom (α ^ k)) = k • Multiplicative.toAdd (lgHom α) := by
    rw [map_zpow, toAdd_zpow]
  rw [toAdd_lgHom_apply, toAdd_lgHom_apply, hα1, zsmul_eq_mul, mul_one] at hhom
  exact hhom

/-- `lgHom` is nontrivial, and is the *unique* nontrivial homomorphism
$F^\times \to \mathrm{Multiplicative}(\mathrm{ZMod}\,2)$ for a finite field $F$ of odd
characteristic (Subsection 3.1, line 238: *"\emph{the} nontrivial homomorphism"*). -/
theorem eq_lgHom_of_nontrivial {F : Type*} [Field F] [Finite F] (hchar : ringChar F ≠ 2) :
    (lgHom : Fˣ →* Multiplicative (ZMod 2)) ≠ 1 ∧
      ∀ φ : Fˣ →* Multiplicative (ZMod 2), φ ≠ 1 → φ = lgHom := by
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hα_lg : lgHom α = Multiplicative.ofAdd (1 : ZMod 2) := by
    rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_lgHom_apply, toAdd_ofAdd,
      lgVal_eq_one_iff]
    exact not_isSquare_of_generator hchar hα
  refine ⟨fun h1 ↦ ?_, fun φ hφ ↦ ?_⟩
  · have := congrArg (fun ψ : Fˣ →* Multiplicative (ZMod 2) ↦ Multiplicative.toAdd (ψ α)) h1
    rw [hα_lg, toAdd_ofAdd, MonoidHom.one_apply, toAdd_one] at this
    exact absurd this (by decide)
  · have hφα_ne : φ α ≠ 1 := fun h1 ↦ hφ <| MonoidHom.ext fun u ↦ by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hα u)
      rw [map_zpow, h1, one_zpow, MonoidHom.one_apply]
    have hφα : φ α = lgHom α := by
      rw [hα_lg]
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd (φ α)) with h0 | h1
      · exact False.elim (hφα_ne (Multiplicative.toAdd.injective (by simpa using h0)))
      · exact Multiplicative.toAdd.injective (by simpa using h1)
    exact MonoidHom.ext fun u ↦ by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hα u)
      rw [map_zpow, map_zpow, hφα]

/-! ### 2. Non-vanishing submonoid, basic sets $\mathcal{B}$, and $\Lambda_{\mathcal{E}}$ -/

/-- The submonoid $\mathcal{N}_{\mathcal{E}} = \{P \in F[X] : \forall \beta \in \mathcal{E},\
P(\beta) \ne 0\}$ of polynomials non-vanishing on $\mathcal{E}$ (Eq. (2)). -/
def nonVanishingSubmonoid {F : Type*} [Field F] (ℰ : Finset F) : Submonoid F[X] where
  carrier := {P : F[X] | ∀ β ∈ ℰ, P.eval β ≠ 0}
  one_mem' _ _ := by simp
  mul_mem' hP hQ β hβ := by rw [eval_mul]; exact mul_ne_zero (hP β hβ) (hQ β hβ)

@[simp]
theorem mem_nonVanishingSubmonoid_iff {F : Type*} [Field F] {ℰ : Finset F} {P : F[X]} :
    P ∈ nonVanishingSubmonoid ℰ ↔ ∀ β ∈ ℰ, P.eval β ≠ 0 := by rfl

/-- Every irreducible polynomial of degree $\ne 1$ in $F[X]$ belongs to $\mathcal{N}_{\mathcal{E}}$
(Subsection 3.1, line 252). -/
theorem irreducible_mem_nonVanishingSubmonoid_of_natDegree_ne_one {F : Type*} [Field F]
    (ℰ : Finset F) {P : F[X]} (hP : Irreducible P) (hdeg : P.natDegree ≠ 1) :
    P ∈ nonVanishingSubmonoid ℰ := by
  intro β _ h0
  have hdvd : X - C β ∣ P := dvd_iff_isRoot.mpr h0
  have hass : Associated (X - C β) P :=
    (irreducible_X_sub_C β).associated_of_dvd hP hdvd
  have hdeg_eq : (X - C β).natDegree = P.natDegree := by
    obtain ⟨u, rfl⟩ := hass
    obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
    rw [← hc_eq, mul_comm, natDegree_C_mul hc_unit.ne_zero]
  exact hdeg (hdeg_eq.symm.trans (natDegree_X_sub_C β))

/-- A finite set $\mathcal{B} \subseteq F[X]$ is a valid **set of basic polynomials** for the
evaluation set $\mathcal{E}$ (`IsBasicPolynomialSet ℰ ℬ`) if:
1. every $P \in \mathcal{B}$ does not vanish at any point of $\mathcal{E}$ ($\mathcal{B} \subseteq
   \mathcal{N}_{\mathcal{E}}$),
2. every non-constant polynomial $P \in \mathcal{B}$ ($\deg P \ge 1$) is monic and irreducible, and
3. $\mathcal{B}$ contains at most one polynomial of degree $0$, and any such degree-$0$ polynomial
   has the form $C \alpha$ for a primitive element $\alpha \in F$ (Subsection 3.1,
   lines 257–262). -/
structure IsBasicPolynomialSet {F : Type*} [Field F] (ℰ : Finset F) (ℬ : Finset F[X]) : Prop where
  /-- Every basic polynomial is non-vanishing on $\mathcal{E}$. -/
  sub_nonVanishing : (ℬ : Set F[X]) ⊆ nonVanishingSubmonoid ℰ
  /-- Every non-constant basic polynomial is monic and irreducible. -/
  monic_irreducible_of_pos : ∀ P ∈ ℬ, 0 < P.natDegree → P.Monic ∧ Irreducible P
  /-- At most one constant polynomial belongs to $\mathcal{B}$. -/
  unique_deg_zero : ∀ P₁ ∈ ℬ, ∀ P₂ ∈ ℬ, P₁.natDegree = 0 → P₂.natDegree = 0 → P₁ = P₂
  /-- Any constant basic polynomial is $C \alpha$ for a primitive element $\alpha \in F$. -/
  deg_zero_primitive : ∀ P ∈ ℬ, P.natDegree = 0 → ∃ α : F, IsFieldPrimitiveElement α ∧ P = C α

/-- The submonoid $\mathcal{S}_{\mathcal{B}} = \langle \mathcal{B} \rangle \le F[X]$ generated by a
basic polynomial set $\mathcal{B}$ (Eq. (3)). -/
def generatedSubmonoid {F : Type*} [Field F] (ℬ : Finset F[X]) : Submonoid F[X] :=
  Submonoid.closure (ℬ : Set F[X])

theorem generatedSubmonoid_def {F : Type*} [Field F] (ℬ : Finset F[X]) :
    generatedSubmonoid ℬ = Submonoid.closure (ℬ : Set F[X]) := by rfl

/-- $\mathcal{S}_{\mathcal{B}}$ is a submonoid of $\mathcal{N}_{\mathcal{E}}$ whenever
$\mathcal{B} \subseteq \mathcal{N}_{\mathcal{E}}$ (Subsection 3.1, line 274). -/
theorem generatedSubmonoid_le_nonVanishingSubmonoid {F : Type*} [Field F] {ℰ : Finset F}
    {ℬ : Finset F[X]} (hsub : (ℬ : Set F[X]) ⊆ nonVanishingSubmonoid ℰ) :
    generatedSubmonoid ℬ ≤ nonVanishingSubmonoid ℰ :=
  Submonoid.closure_le.mpr hsub

/-- Explicit product characterization of $\mathcal{S}_{\mathcal{B}}$ matching Eq. (3): $Q \in
\mathcal{S}_{\mathcal{B}} \iff \exists n : F[X] \to \mathbb{N},\
\prod_{P \in \mathcal{B}} P^{n_P} = Q$. -/
theorem mem_generatedSubmonoid_iff {F : Type*} [Field F] (ℬ : Finset F[X]) (Q : F[X]) :
    Q ∈ generatedSubmonoid ℬ ↔ ∃ n : F[X] → ℕ, ∏ P ∈ ℬ, P ^ (n P) = Q := by
  classical
  constructor
  · intro hQ
    induction hQ using Submonoid.closure_induction with
    | mem x hx =>
      refine ⟨fun P ↦ if P = x then 1 else 0, ?_⟩
      rw [Finset.prod_eq_single x
        (fun P _ hne ↦ by simp [hne])
        (fun hnot ↦ False.elim (hnot hx))]
      simp
    | one =>
      exact ⟨fun _ ↦ 0, by simp⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨nx, rfl⟩ := ihx
      obtain ⟨ny, rfl⟩ := ihy
      refine ⟨fun P ↦ nx P + ny P, ?_⟩
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun P _ ↦ pow_add P (nx P) (ny P)
  · rintro ⟨n, rfl⟩
    exact Submonoid.prod_mem _ fun P hP ↦
      Submonoid.pow_mem _ (Submonoid.subset_closure hP) (n P)

/-- The shadow evaluation map
$\Lambda_{\mathcal{E}} : F[X] \to (\mathcal{E} \to \mathbb{Z}/2\mathbb{Z})$ given by
$\Lambda_{\mathcal{E}}(P)(\beta) = \lg(P(\beta))$ (Eq. (4)). -/
def shadowEval {F : Type*} [Field F] (ℰ : Finset F) (P : F[X]) (β : ℰ) : ZMod 2 :=
  lgVal (P.eval β.1)

theorem shadowEval_def {F : Type*} [Field F] (ℰ : Finset F) (P : F[X]) :
    shadowEval ℰ P = fun β : ℰ ↦ lgVal (P.eval β.1) := by rfl

@[simp]
theorem shadowEval_apply {F : Type*} [Field F] (ℰ : Finset F) (P : F[X]) (β : ℰ) :
    shadowEval ℰ P β = lgVal (P.eval β.1) := by rfl

@[simp]
theorem shadowEval_one {F : Type*} [Field F] (ℰ : Finset F) :
    shadowEval ℰ 1 = 0 := by
  ext β; simp [shadowEval]

/-- Homomorphism property $\Lambda_{\mathcal{E}}(P Q) = \Lambda_{\mathcal{E}}(P) +
\Lambda_{\mathcal{E}}(Q)$ for $P, Q \in \mathcal{N}_{\mathcal{E}}$ over a finite field
(Subsection 3.1, lines 281–284). -/
theorem shadowEval_mul {F : Type*} [Field F] [Finite F]
    {ℰ : Finset F} {P Q : F[X]} (hP : P ∈ nonVanishingSubmonoid ℰ)
    (hQ : Q ∈ nonVanishingSubmonoid ℰ) :
    shadowEval ℰ (P * Q) = shadowEval ℰ P + shadowEval ℰ Q := by
  ext β
  rw [shadowEval_apply, eval_mul, lgVal_mul_of_ne_zero (hP β.1 β.2) (hQ β.1 β.2),
    Pi.add_apply, shadowEval_apply, shadowEval_apply]

/-- Bundled monoid homomorphism $\Lambda_{\mathcal{E}} : \mathcal{N}_{\mathcal{E}} \to*
\mathrm{Multiplicative}(\mathcal{E} \to \mathrm{ZMod}\,2)$ (Subsection 3.1, line 284). -/
def shadowEvalHom {F : Type*} [Field F] [Finite F] (ℰ : Finset F) :
    nonVanishingSubmonoid ℰ →* Multiplicative (ℰ → ZMod 2) where
  toFun P := Multiplicative.ofAdd (shadowEval ℰ P.1)
  map_one' := by simp
  map_mul' P Q := by rw [Submonoid.coe_mul, shadowEval_mul P.2 Q.2, ofAdd_add]

@[simp]
theorem toAdd_shadowEvalHom_apply {F : Type*} [Field F] [Finite F]
    (ℰ : Finset F) (P : nonVanishingSubmonoid ℰ) :
    Multiplicative.toAdd (shadowEvalHom ℰ P) = shadowEval ℰ P.1 := by rfl

/-- Power-evaluation formula for `shadowEval`. -/
theorem shadowEval_pow {F : Type*} [Field F] [Finite F]
    {ℰ : Finset F} {P : F[X]} (hP : P ∈ nonVanishingSubmonoid ℰ) (n : ℕ) :
    shadowEval ℰ (P ^ n) = (n : ZMod 2) • shadowEval ℰ P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, shadowEval_mul ((nonVanishingSubmonoid ℰ).pow_mem hP n) hP,
      ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]

/-- Finite-product evaluation formula for `shadowEval`. -/
theorem shadowEval_prod {F ι : Type*} [Field F] [Finite F]
    {ℰ : Finset F} (s : Finset ι) (f : ι → F[X])
    (hf : ∀ i ∈ s, f i ∈ nonVanishingSubmonoid ℰ) :
    shadowEval ℰ (∏ i ∈ s, f i) = ∑ i ∈ s, shadowEval ℰ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      shadowEval_mul (hf a (mem_insert_self a t))
        ((nonVanishingSubmonoid ℰ).prod_mem fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

/-! ### 3. Definition 1: Binary Shadow Code $C(\mathcal{E}, \mathcal{B})$ and Theorem 3(a)–(b) -/

/-- **Definition 1 (Set presentation, Eq. (5))**: The binary shadow code
$C(\mathcal{E}, \mathcal{B}) = \Lambda_{\mathcal{E}}(\mathcal{S}_{\mathcal{B}})$ as the image of
$\mathcal{S}_{\mathcal{B}}$ under $\Lambda_{\mathcal{E}}$. -/
def binaryShadowCodeSet {F : Type*} [Field F] (ℰ : Finset F) (ℬ : Finset F[X]) :
    Set (ℰ → ZMod 2) :=
  shadowEval ℰ '' (generatedSubmonoid ℬ : Set F[X])

theorem binaryShadowCodeSet_def {F : Type*} [Field F] (ℰ : Finset F) (ℬ : Finset F[X]) :
    binaryShadowCodeSet ℰ ℬ = shadowEval ℰ '' (generatedSubmonoid ℬ : Set F[X]) := by rfl

/-- **Definition 1 (Linear code presentation)**: The binary shadow code
$C(\mathcal{E}, \mathcal{B})$ as a canonical `TauCeti.LinearCode (ZMod 2) ℰ` spanned by
$\Lambda_{\mathcal{E}}(\mathcal{B})$. Theorem 3(a)–(b) (`thm_shadow_code_eq_span`) proves that its
carrier coincides with `binaryShadowCodeSet ℰ ℬ = Λ_ℰ(𝒮_ℬ)`. -/
def binaryShadowCode {F : Type*} [Field F] (ℰ : Finset F) (ℬ : Finset F[X]) :
    TauCeti.LinearCode (ZMod 2) ℰ :=
  Submodule.span (ZMod 2) (shadowEval ℰ '' (ℬ : Set F[X]))

theorem binaryShadowCode_def {F : Type*} [Field F] (ℰ : Finset F) (ℬ : Finset F[X]) :
    binaryShadowCode ℰ ℬ = Submodule.span (ZMod 2) (shadowEval ℰ '' (ℬ : Set F[X])) := by rfl

/-- The **total degree** $d_{\mathcal{B}} = \deg(\prod_{P \in \mathcal{B}} P)$ of a basic polynomial
set $\mathcal{B}$ (Subsection 3.1, line 300). -/
def basicTotalDegree {F : Type*} [Field F] (ℬ : Finset F[X]) : ℕ :=
  (∏ P ∈ ℬ, P).natDegree

theorem basicTotalDegree_def {F : Type*} [Field F] (ℬ : Finset F[X]) :
    basicTotalDegree ℬ = (∏ P ∈ ℬ, P).natDegree := by rfl

/-- When every polynomial in $\mathcal{B}$ is nonzero (in particular when $\mathcal{E}$ is nonempty
and $\mathcal{B} \subseteq \mathcal{N}_{\mathcal{E}}$), $d_{\mathcal{B}} = \sum_{P \in \mathcal{B}}
\deg(P)$. -/
theorem basicTotalDegree_eq_sum {F : Type*} [Field F] {ℬ : Finset F[X]}
    (hne : ∀ P ∈ ℬ, P ≠ 0) :
    basicTotalDegree ℬ = ∑ P ∈ ℬ, P.natDegree :=
  natDegree_prod ℬ id hne

/-- The shadow code distance parameter $\Delta(\mathcal{E}, \mathcal{B}) =
|\mathcal{E}| - \frac{q}{2} - \frac{\sqrt{q}}{2}(d_{\mathcal{B}} - 1)$ (Eq. (6)). -/
def shadowDelta {F : Type*} [Field F] [Fintype F] (ℰ : Finset F) (ℬ : Finset F[X]) : ℝ :=
  (ℰ.card : ℝ) - (Fintype.card F : ℝ) / 2 -
    Real.sqrt (Fintype.card F) / 2 * ((basicTotalDegree ℬ : ℝ) - 1)

theorem shadowDelta_def {F : Type*} [Field F] [Fintype F] (ℰ : Finset F) (ℬ : Finset F[X]) :
    shadowDelta ℰ ℬ =
      (ℰ.card : ℝ) - (Fintype.card F : ℝ) / 2 -
        Real.sqrt (Fintype.card F) / 2 * ((basicTotalDegree ℬ : ℝ) - 1) := by rfl

/-- **Theorem 3(a) & 3(b) (`thm:shadow code properties`)**: For a finite field $F$ and
$\mathcal{B} \subseteq \mathcal{N}_{\mathcal{E}}$, the image
$C(\mathcal{E}, \mathcal{B}) = \Lambda_{\mathcal{E}}(\mathcal{S}_{\mathcal{B}})$ is a binary linear
code of length $|\mathcal{E}|$ equal to
$\mathrm{span}_{\mathbb{F}_2}(\Lambda_{\mathcal{E}}(\mathcal{B}))$. -/
theorem thm_shadow_code_eq_span {F : Type*} [Field F] [Finite F]
    {ℰ : Finset F} {ℬ : Finset F[X]}
    (hsub : (ℬ : Set F[X]) ⊆ nonVanishingSubmonoid ℰ) :
    binaryShadowCodeSet ℰ ℬ = (binaryShadowCode ℰ ℬ : Set (ℰ → ZMod 2)) ∧
      Fintype.card ℰ = ℰ.card := by
  classical
  refine ⟨?_, Fintype.card_coe ℰ⟩
  ext v
  simp only [binaryShadowCodeSet, Set.mem_image, SetLike.mem_coe, mem_generatedSubmonoid_iff,
    binaryShadowCode]
  constructor
  · rintro ⟨Q, ⟨n, rfl⟩, rfl⟩
    rw [shadowEval_prod ℬ (fun P ↦ P ^ n P)
      (fun P hP ↦ (nonVanishingSubmonoid ℰ).pow_mem (hsub hP) (n P))]
    refine Submodule.sum_mem _ fun P hP ↦ ?_
    rw [shadowEval_pow (hsub hP)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨P, hP, rfl⟩)
  · intro hv
    have hmem : v ∈ Submodule.span (ZMod 2) (Set.range fun P : ℬ ↦ shadowEval ℰ P.1) := by
      convert hv using 2
      ext w; simp
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    have hc_sum : (c.sum fun P a ↦ a • shadowEval ℰ P.1) =
        ∑ P : ℬ, c P • shadowEval ℰ P.1 :=
      Finsupp.sum_fintype c _ (fun _ ↦ zero_smul _ _)
    rw [hc_sum]
    refine ⟨∏ P ∈ ℬ, P ^ (if hP : P ∈ ℬ then (c ⟨P, hP⟩).val else 0),
      ⟨fun P ↦ if hP : P ∈ ℬ then (c ⟨P, hP⟩).val else 0, rfl⟩, ?_⟩
    rw [shadowEval_prod ℬ _ (fun P hP ↦ (nonVanishingSubmonoid ℰ).pow_mem (hsub hP) _),
      ← Finset.sum_attach ℬ]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [dite_eq_left P.2, shadowEval_pow (hsub P.2), ZMod.natCast_zmod_val]

end Papers.arxiv_2408_09287
