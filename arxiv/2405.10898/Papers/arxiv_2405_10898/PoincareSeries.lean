module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Némethi, Willem Veys, "Filtrations
   associated with singularities", arXiv:2405.10898, https://arxiv.org/abs/2405.10898. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Papers.arxiv_2405_10898.LimitFiltration

import Mathlib.RingTheory.LocalRing.Length

/-!
# Multivariable Poincaré Series of Singularity Filtrations and Convergence

This module formalizes Section 3 of Némethi and Veys on $\mathbb{Z}^{|I|}$-indexed
extensions of multi-index filtrations, multivariable Poincaré series
$P_{\mathcal{F}_{I, m}}(t)$ and $P_{\overline{\mathcal{G}_I}}(t)$, the coefficientwise limit
theorem $\lim_m P_{\mathcal{F}_{I, m}}(t) = P_{\overline{\mathcal{G}_I}}(t)$ (Corollary 1.2),
specialization to reduced plane curve germs, and a concrete scheme-theoretic blowup tower witness on
$\mathbb{A}^2_{\mathbb{Q}}$.

## Main declarations

* `Papers.«arxiv-2405.10898».posPart`: componentwise positive part
  $\ell \mapsto (\max(0, \ell_i))_{i \in I}$ extending $\mathbb{N}^I$-indexed filtrations to
  $\mathbb{Z}^I$.
* `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.filtrationGBarZ`,
  `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.filtrationGZ`,
  `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.filtrationFZ`: $\mathbb{Z}^I$-indexed
  filtrations $\overline{\mathcal{G}_I}(\ell)$, $\mathcal{G}_I(\ell)$, and
  $\mathcal{F}_{I, m}(\ell)$.
* `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.quotientGEquivQuotientGBar`,
  `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.finrank_quotientGBar_eq_finrank_quotientG`:
  canonical $K$-linear isomorphism
  $\mathcal{G}_I(\ell)/\mathcal{G}_I(\ell+\bar{1}) \simeq_K
  \overline{\mathcal{G}_I}(\ell)/\overline{\mathcal{G}_I}(\ell+\bar{1})$ and equality of dimensions.
* `Papers.«arxiv-2405.10898».poincareNumerator`,
  `Papers.«arxiv-2405.10898».poincareSeries`,
  `Papers.«arxiv-2405.10898».prod_X_sub_one_mul_poincareSeries`,
  `Papers.«arxiv-2405.10898».poincareSeries_unit_coeff`: multivariable Poincaré series
  (Definition 1.1) in `MvPowerSeries I ℤ` (restoring the omitted $t^\ell$ monomial factor inside the
  summand of the compiled preprint display formulas), its rational generating identity
  $(\prod_{i \in I} t_i - 1) P_{\mathcal{F}}(t) = - N_{\mathcal{F}}(t)$, and its $1$-variable
  specialization when $|I| = 1$.
* `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.poincareSeriesF_coeff_eventually_eq`,
  `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.poincareSeriesF_eventually_eq_on`:
  Corollary 1.2, proving coefficientwise convergence
  $\lim_{m \to \infty} P_{\mathcal{F}_{I, m}}(t) = P_{\overline{\mathcal{G}_I}}(t)$.
* `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.curveVal_eq_centerVal`: specialization to
  reduced plane curve germs $(S, o) \subset (\mathbb{C}^2, o)$ (`arXiv:2405.10898`, Section 3).

## Source correspondence

* `main.tex` (`arXiv:2405.10898`, Section 3):
  * $\mathbb{Z}^I$-extension & quotient isomorphism: `posPart`, `filtrationGBarZ`, `filtrationGZ`,
    `filtrationFZ`, `quotientGEquivQuotientGBar`, `finrank_quotientGBar_eq_finrank_quotientG`.
  * Definition 1.1: `poincareNumerator`, `poincareSeries`, `prod_X_sub_one_mul_poincareSeries`,
    `poincareSeries_unit_coeff`.
  * Corollary 1.2: `poincareSeriesF_coeff_eventually_eq`, `poincareSeriesF_eventually_eq_on`.
  * Plane-curve specialization: `curveVal_eq_centerVal`.

## Formalization notes

* In Definition 1.1 (`main.tex`, lines 826 and 828), the display
  formulas for $P_{\mathcal{F}_{I, m}}(t)$ and $P_{\overline{\mathcal{G}_I}}(t)$ omit the formal
  monomial factor $t^\ell = \prod_{i \in I} t_i^{\ell_i}$ inside the sum over
  $\ell \in \mathbb{Z}^{|I|}$. We restore $t^\ell$ in `poincareNumerator` and `poincareSeries`;
  see `README.md#formalization-notes`.
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing Order TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace Papers.arxiv_2405_10898

universe u

section ZIndexExtension

/-- Componentwise positive part $\ell \mapsto (\max(0, \ell_i))_{i \in I}$ extending an
$\mathbb{N}^I$-indexed filtration to $\mathbb{Z}^I$ (`arXiv:2405.10898`, Section 3). -/
@[expose]
def posPart {I : Type*} (ℓ : I → ℤ) : I → ℕ :=
  fun i ↦ (ℓ i).toNat

@[simp]
theorem posPart_natCast {I : Type*} (γ : I → ℕ) :
    posPart (fun i ↦ (γ i : ℤ)) = γ := by
  ext i
  simp [posPart]

theorem posPart_le_of_le {I : Type*} {ℓ₁ ℓ₂ : I → ℤ} (h : ∀ i, ℓ₁ i ≤ ℓ₂ i) (i : I) :
    posPart ℓ₁ i ≤ posPart ℓ₂ i := by
  dsimp [posPart]
  have := h i
  omega

theorem posPart_apply {I : Type*} (ℓ : I → ℤ) (i : I) :
    posPart ℓ i = (ℓ i).toNat := by
  rfl

namespace EmbeddedResolutionTower

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {o : X} {I_S : Ideal (X.presheaf.stalk o)} {I : Type*} [Fintype I]
  (T : EmbeddedResolutionTower o I_S I)

/-- The $\mathbb{Z}^I$-indexed extension of $\overline{\mathcal{G}_I}$ on
$\mathcal{O}_{S, o} = \mathcal{O}_{X, o} / I_S$. -/
noncomputable abbrev filtrationGBarZ (ℓ : I → ℤ) : Ideal (X.presheaf.stalk o ⧸ I_S) :=
  T.filtrationGBar (posPart ℓ)

/-- The $\mathbb{Z}^I$-indexed extension of $\mathcal{G}_I$ on $\mathcal{O}_{X, o}$. -/
noncomputable abbrev filtrationGZ (ℓ : I → ℤ) : Ideal (X.presheaf.stalk o) :=
  T.filtrationG (posPart ℓ)

/-- The $\mathbb{Z}^I$-indexed extension of $\mathcal{F}_{I, m}$ on $\mathcal{O}_{X, o}$. -/
noncomputable abbrev filtrationFZ (m : ℕ) (ℓ : I → ℤ) : Ideal (X.presheaf.stalk o) :=
  T.filtrationF m (posPart ℓ)

/-- The quotient vector space
$\overline{\mathcal{G}_I}(\ell) / \overline{\mathcal{G}_I}(\ell + \bar{1})$
over a residue field $K$. -/
abbrev QuotientGBar (ℓ : I → ℤ) : Type u :=
  (T.filtrationGBarZ ℓ) ⧸
    (Submodule.comap (T.filtrationGBarZ ℓ).subtype (T.filtrationGBarZ (fun i ↦ ℓ i + 1)))

/-- The quotient vector space $\mathcal{G}_I(\ell) / \mathcal{G}_I(\ell + \bar{1})$
over a residue field $K$. -/
abbrev QuotientG (ℓ : I → ℤ) : Type u :=
  (T.filtrationGZ ℓ) ⧸
    (Submodule.comap (T.filtrationGZ ℓ).subtype (T.filtrationGZ (fun i ↦ ℓ i + 1)))

/-- Canonical $K$-linear isomorphism
$\mathcal{G}_I(\ell) / \mathcal{G}_I(\ell + \bar{1}) \simeq_K
\overline{\mathcal{G}_I}(\ell) / \overline{\mathcal{G}_I}(\ell + \bar{1})$
(`arXiv:2405.10898`, Definition 1.1). -/
noncomputable def quotientGEquivQuotientGBar (K : Type*) [Field K]
    [Algebra K (X.presheaf.stalk o)] (ℓ : I → ℤ) :
    T.QuotientG ℓ ≃ₗ[K] T.QuotientGBar ℓ := by
  let qK : X.presheaf.stalk o →ₗ[K] (X.presheaf.stalk o ⧸ I_S) :=
    (Ideal.Quotient.mkₐ K I_S).toLinearMap
  let φ : T.filtrationGZ ℓ →ₗ[K] T.QuotientGBar ℓ :=
    { toFun := fun x ↦ Submodule.Quotient.mk (⟨qK x.1, x.2⟩ : T.filtrationGBarZ ℓ)
      map_add' := fun x y ↦ by
        change Submodule.Quotient.mk (⟨qK (x.1 + y.1), _⟩ : T.filtrationGBarZ ℓ) =
          Submodule.Quotient.mk (⟨qK x.1, x.2⟩ : T.filtrationGBarZ ℓ) +
            Submodule.Quotient.mk (⟨qK y.1, y.2⟩ : T.filtrationGBarZ ℓ)
        rw [← Submodule.Quotient.mk_add]
        congr 1
      map_smul' := fun c x ↦ by
        change Submodule.Quotient.mk (⟨qK (c • x.1), _⟩ : T.filtrationGBarZ ℓ) =
          c • Submodule.Quotient.mk (⟨qK x.1, x.2⟩ : T.filtrationGBarZ ℓ)
        rw [← Submodule.Quotient.mk_smul]
        congr 1 }
  have hker : LinearMap.ker φ =
      (Submodule.comap (T.filtrationGZ ℓ).subtype
        (T.filtrationGZ (fun i ↦ ℓ i + 1))).restrictScalars K := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, Submodule.mem_comap,
      Submodule.coe_subtype]
    change Submodule.Quotient.mk (⟨qK x.1, x.2⟩ : T.filtrationGBarZ ℓ) = 0 ↔
      qK x.1 ∈ T.filtrationGBarZ (fun i ↦ ℓ i + 1)
    rw [Submodule.Quotient.mk_eq_zero]
    rfl
  have hsurj : Function.Surjective φ := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | H z =>
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective z.1
      have hr_mem : r ∈ T.filtrationGZ ℓ := by
        change Ideal.Quotient.mk I_S r ∈ T.filtrationGBar (posPart ℓ)
        rw [hr]
        exact z.2
      refine ⟨⟨r, hr_mem⟩, ?_⟩
      change Submodule.Quotient.mk (⟨Ideal.Quotient.mk I_S r, hr_mem⟩ : T.filtrationGBarZ ℓ) =
        Submodule.Quotient.mk z
      congr 1
      exact Subtype.ext hr
  exact (Submodule.quotEquivOfEq _ _ hker).symm.trans (LinearMap.quotKerEquivOfSurjective φ hsurj)

/-- Equality of $K$-vector space dimensions
$\dim_K(\overline{\mathcal{G}_I}(\ell)/\overline{\mathcal{G}_I}(\ell+\bar{1})) =
\dim_K(\mathcal{G}_I(\ell)/\mathcal{G}_I(\ell+\bar{1}))$. -/
theorem finrank_quotientGBar_eq_finrank_quotientG (K : Type*) [Field K]
    [Algebra K (X.presheaf.stalk o)] (ℓ : I → ℤ) :
    Module.finrank K (T.QuotientGBar ℓ) = Module.finrank K (T.QuotientG ℓ) :=
  (T.quotientGEquivQuotientGBar K ℓ).symm.finrank_eq

end EmbeddedResolutionTower

end ZIndexExtension

/-! ### 3.1 Multivariable Poincaré Series (Definition 1.1) -/

section PoincareSeriesDef

variable {R : Type*} [CommRing R]

/-- The $K$-vector space dimension $\dim_K(\mathcal{F}(\ell) / \mathcal{F}(\ell + \bar{1}))$
at multi-index $\ell : I \to \mathbb{Z}$ for a filtration
$\mathcal{F} : (I \to \mathbb{N}) \to \mathrm{Ideal}\,R$. -/
@[expose]
noncomputable def gradedPieceDim (K : Type*) [Field K] [Algebra K R] {I : Type*}
    (F : (I → ℕ) → Ideal R) (ℓ : I → ℤ) : ℕ :=
  Module.finrank K
    ((F (posPart ℓ)) ⧸
      (Submodule.comap (F (posPart ℓ)).subtype (F (posPart (fun i ↦ ℓ i + 1)))))

private lemma gradedPieceDim_congr (K : Type*) [Field K] [Algebra K R] {I : Type*}
    {F₁ F₂ : (I → ℕ) → Ideal R} {ℓ₁ ℓ₂ : I → ℤ}
    (h0 : F₁ (posPart ℓ₁) = F₂ (posPart ℓ₂))
    (h1 : F₁ (posPart (fun i ↦ ℓ₁ i + 1)) = F₂ (posPart (fun i ↦ ℓ₂ i + 1))) :
    gradedPieceDim K F₁ ℓ₁ = gradedPieceDim K F₂ ℓ₂ := by
  unfold gradedPieceDim
  let e : ↥(F₁ (posPart ℓ₁)) ≃ₗ[K] ↥(F₂ (posPart ℓ₂)) :=
    (LinearEquiv.ofEq _ _ h0).restrictScalars K
  let f1 : ((F₁ (posPart ℓ₁)) ⧸
      (Submodule.comap (F₁ (posPart ℓ₁)).subtype (F₁ (posPart (fun i ↦ ℓ₁ i + 1))))) →ₗ[K]
      ((F₂ (posPart ℓ₂)) ⧸
      (Submodule.comap (F₂ (posPart ℓ₂)).subtype (F₂ (posPart (fun i ↦ ℓ₂ i + 1))))) :=
    Submodule.mapQ
      ((Submodule.comap (F₁ (posPart ℓ₁)).subtype
        (F₁ (posPart (fun i ↦ ℓ₁ i + 1)))).restrictScalars K)
      ((Submodule.comap (F₂ (posPart ℓ₂)).subtype
        (F₂ (posPart (fun i ↦ ℓ₂ i + 1)))).restrictScalars K)
      e.toLinearMap
      (fun x hx ↦ h1 ▸ hx)
  let f2 : ((F₂ (posPart ℓ₂)) ⧸
      (Submodule.comap (F₂ (posPart ℓ₂)).subtype (F₂ (posPart (fun i ↦ ℓ₂ i + 1))))) →ₗ[K]
      ((F₁ (posPart ℓ₁)) ⧸
      (Submodule.comap (F₁ (posPart ℓ₁)).subtype (F₁ (posPart (fun i ↦ ℓ₁ i + 1))))) :=
    Submodule.mapQ
      ((Submodule.comap (F₂ (posPart ℓ₂)).subtype
        (F₂ (posPart (fun i ↦ ℓ₂ i + 1)))).restrictScalars K)
      ((Submodule.comap (F₁ (posPart ℓ₁)).subtype
        (F₁ (posPart (fun i ↦ ℓ₁ i + 1)))).restrictScalars K)
      e.symm.toLinearMap
      (fun x hx ↦ h1.symm ▸ hx)
  refine LinearEquiv.finrank_eq
    { toLinearMap := f1
      invFun := f2
      left_inv := fun q ↦ by
        induction q using Submodule.Quotient.induction_on with
        | H x => exact congrArg Submodule.Quotient.mk (Subtype.ext rfl)
      right_inv := fun q ↦ by
        induction q using Submodule.Quotient.induction_on with
        | H x => exact congrArg Submodule.Quotient.mk (Subtype.ext rfl) }

theorem gradedPieceDim_eq_zero_of_posPart_eq (K : Type*) [Field K] [Algebra K R] {I : Type*}
    (F : (I → ℕ) → Ideal R) {ℓ : I → ℤ}
    (h0 : posPart ℓ = posPart (fun i ↦ ℓ i + 1)) :
    gradedPieceDim K F ℓ = 0 := by
  unfold gradedPieceDim
  have htop : Submodule.comap (F (posPart ℓ)).subtype
      (F (posPart (fun i ↦ ℓ i + 1))) = ⊤ := by
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ h0 ▸ x.2⟩
  rw [htop]
  have : Subsingleton ((F (posPart ℓ)) ⧸ (⊤ : Submodule R (F (posPart ℓ)))) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

/-- The numerator power series
$$N_{\mathcal{F}}(t) := (-1)^{|I|-1} \sum_{\gamma \in \mathbb{N}^I}
  \left(\sum_{J \subseteq I} (-1)^{|J|} \dim_K
  \frac{\mathcal{F}(\gamma - e_J)}{\mathcal{F}(\gamma - e_J + \bar{1})}\right) t^\gamma
  \in \mathbb{Z}\llbracket t_i : i \in I \rrbracket,$$
whose negative equals $(\prod_{i \in I} t_i - 1) P_{\mathcal{F}}(t)$ (`arXiv:2405.10898`,
Definition 1.1). -/
noncomputable def poincareNumerator (K : Type*) [Field K] [Algebra K R]
    {I : Type*} [Fintype I] [DecidableEq I] (F : (I → ℕ) → Ideal R) :
    MvPowerSeries I ℤ :=
  fun γ ↦
    (-1 : ℤ) ^ (Fintype.card I - 1) *
      ∑ J ∈ Finset.univ.powerset,
        (-1 : ℤ) ^ J.card *
          (gradedPieceDim K F (fun i ↦ (γ i : ℤ) - if i ∈ J then 1 else 0) : ℤ)

@[simp]
theorem coeff_poincareNumerator (K : Type*) [Field K] [Algebra K R]
    {I : Type*} [Fintype I] [DecidableEq I] (F : (I → ℕ) → Ideal R)
    (γ : I →₀ ℕ) :
    MvPowerSeries.coeff γ (poincareNumerator K F) =
      (-1 : ℤ) ^ (Fintype.card I - 1) *
        ∑ J ∈ Finset.univ.powerset,
          (-1 : ℤ) ^ J.card *
            (gradedPieceDim K F (fun i ↦ (γ i : ℤ) - if i ∈ J then 1 else 0) : ℤ) :=
  MvPowerSeries.coeff_apply _ _

/-- The **multivariable Poincaré series** (`arXiv:2405.10898`, Definition 1.1)
$$P_{\mathcal{F}}(t) = \frac{\prod_{i \in I}(t_i - 1)}{\prod_{i \in I} t_i - 1}
  \sum_{\ell \in \mathbb{Z}^I}
  \dim_K\left(\frac{\mathcal{F}(\ell)}{\mathcal{F}(\ell + \bar{1})}\right) t^\ell
  \in \mathbb{Z}\llbracket t_i : i \in I \rrbracket$$
for a nonempty finite index set $I$. -/
noncomputable def poincareSeries (K : Type*) [Field K] [Algebra K R]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (F : (I → ℕ) → Ideal R) :
    MvPowerSeries I ℤ :=
  fun γ ↦
    ∑ k ∈ Finset.Iic (Finset.univ.inf' Finset.univ_nonempty fun i ↦ γ i),
      MvPowerSeries.coeff (γ - Finsupp.equivFunOnFinite.symm (fun _ ↦ k))
        (poincareNumerator K F)

@[simp]
theorem coeff_poincareSeries (K : Type*) [Field K] [Algebra K R]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (F : (I → ℕ) → Ideal R) (γ : I →₀ ℕ) :
    MvPowerSeries.coeff γ (poincareSeries K F) =
      ∑ k ∈ Finset.Iic (Finset.univ.inf' Finset.univ_nonempty fun i ↦ γ i),
        MvPowerSeries.coeff (γ - Finsupp.equivFunOnFinite.symm (fun _ ↦ k))
          (poincareNumerator K F) :=
  MvPowerSeries.coeff_apply _ _

private lemma sum_Iic_succ {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ k ∈ Finset.Iic (n + 1), f k = f (n + 1) + ∑ k ∈ Finset.Iic n, f k := by
  have hset : Finset.Iic (n + 1) = insert (n + 1) (Finset.Iic n) := by
    ext x
    simp only [Finset.mem_Iic, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp)]

private lemma sum_Iic_eq_zero_add {α : Type*} [AddCommMonoid α] (f : ℕ → α) {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Iic m, f k = f 0 + ∑ k ∈ Finset.Iic (m - 1), f (k + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.succ_eq_add_one] at *
  induction n with
  | zero =>
    have h1 : Finset.Iic 1 = {0, 1} := by decide
    have h0 : Finset.Iic 0 = {0} := by decide
    rw [h1, h0, Finset.sum_pair (by decide), Finset.sum_singleton]
  | succ n ih =>
    rw [sum_Iic_succ, ih (by omega)]
    simp only [Nat.add_sub_cancel]
    rw [sum_Iic_succ]
    ac_rfl

/-- Auxiliary formula for the coefficient of $(\prod_{i \in I} X_i) \cdot \psi$ in
`MvPowerSeries I ℤ`. -/
private lemma coeff_prod_X_mul {I : Type*} [Fintype I]
    (ψ : MvPowerSeries I ℤ) (γ : I →₀ ℕ) :
    MvPowerSeries.coeff γ ((∏ i : I, MvPowerSeries.X i) * ψ) =
      if ∀ i : I, 1 ≤ γ i then
        MvPowerSeries.coeff (γ - Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)) ψ
      else 0 := by
  classical
  have hprod : (∏ i : I, (MvPowerSeries.X i : MvPowerSeries I ℤ)) =
      MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)) 1 := by
    ext δ
    rw [MvPowerSeries.coeff_monomial]
    have hX : ∀ (s : Finset I) (δ : I →₀ ℕ),
        MvPowerSeries.coeff δ (∏ i ∈ s, (MvPowerSeries.X i : MvPowerSeries I ℤ)) =
          if δ = Finsupp.equivFunOnFinite.symm (fun i ↦ if i ∈ s then 1 else 0) then 1 else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro δ
        simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
        have h0 : (Finsupp.equivFunOnFinite.symm (fun _ : I ↦ 0) : I →₀ ℕ) = 0 := by
          ext i; simp
        rw [h0, MvPowerSeries.coeff_one]
      | @insert a s ha ih =>
        intro δ
        have hsing : (MvPowerSeries.X a : MvPowerSeries I ℤ) =
            MvPowerSeries.monomial (Finsupp.single a 1) 1 := by
          ext μ; simp [MvPowerSeries.coeff_X, MvPowerSeries.coeff_monomial]
        rw [Finset.prod_insert ha, hsing, mul_comm, MvPowerSeries.coeff_mul_monomial]
        by_cases hle : Finsupp.single a 1 ≤ δ
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, ih (δ - Finsupp.single a 1), mul_one]
          have heq : (δ - Finsupp.single a 1 =
              Finsupp.equivFunOnFinite.symm (fun i ↦ if i ∈ s then 1 else 0)) ↔
              (δ = Finsupp.equivFunOnFinite.symm (fun i ↦ if i ∈ insert a s then 1 else 0)) := by
            constructor
            · intro h
              ext i
              have hi := DFunLike.congr_fun h i
              simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
                Finset.mem_insert] at hi ⊢
              by_cases hia : i = a
              · subst hia
                have h1 : 1 ≤ δ i := by simpa using hle i
                simp only [Finsupp.single_eq_same, true_or, ↓reduceIte] at hi ⊢
                split_ifs at hi ⊢; omega
              · rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hia),
                  Nat.sub_zero] at hi
                simp only [hia, false_or] at hi ⊢
                exact hi
            · intro h
              ext i
              have hi := DFunLike.congr_fun h i
              simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
                Finset.mem_insert] at hi ⊢
              by_cases hia : i = a
              · subst hia
                simp [Finsupp.single_eq_same] at hi ⊢
                split_ifs at hi ⊢; omega
              · rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hia),
                  Nat.sub_zero]
                simp only [hia, false_or] at hi ⊢
                exact hi
          by_cases hcond : δ - Finsupp.single a 1 =
              Finsupp.equivFunOnFinite.symm (fun i ↦ if i ∈ s then 1 else 0)
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
              ite_eq_left_iff.mpr fun h ↦ absurd (heq.mp hcond) h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
              ite_eq_right_iff.mpr fun h ↦ absurd (heq.mpr h) hcond]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle,
            ite_eq_right_iff.mpr]
          intro h
          exfalso
          apply hle
          intro i
          have hi := DFunLike.congr_fun h i
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finset.mem_insert] at hi
          by_cases hia : i = a
          · subst hia; simp [hi]
          · rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hia)]
            exact Nat.zero_le _
    rw [hX Finset.univ δ]
    simp
  rw [hprod, mul_comm, MvPowerSeries.coeff_mul_monomial]
  by_cases hle : Finsupp.equivFunOnFinite.symm (fun _ ↦ 1) ≤ γ
  · have hall : ∀ i : I, 1 ≤ γ i := fun i ↦ by
      simpa using hle i
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h,
      ite_eq_left_iff.mpr fun h ↦ absurd hall h, mul_one]
  · have hnot : ¬ ∀ i : I, 1 ≤ γ i := fun hall ↦ hle fun i ↦ by simpa using hall i
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

/-- **Rational generating identity for Definition 1.1**: for any nonempty finite index set $I$,
$$\left(\prod_{i \in I} t_i - 1\right) P_{\mathcal{F}}(t) = - N_{\mathcal{F}}(t)$$
in $\mathbb{Z}\llbracket t_i : i \in I \rrbracket$. -/
theorem prod_X_sub_one_mul_poincareSeries (K : Type*) [Field K] [Algebra K R]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (F : (I → ℕ) → Ideal R) :
    (∏ i : I, MvPowerSeries.X i - 1) * poincareSeries K F = - poincareNumerator K F := by
  ext γ
  rw [sub_mul, one_mul, map_sub, map_neg, coeff_prod_X_mul, coeff_poincareSeries]
  set m := Finset.univ.inf' Finset.univ_nonempty fun i : I ↦ γ i
  by_cases hall : ∀ i : I, 1 ≤ γ i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
    have hm1 : 1 ≤ m := (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ hall i
    set γ' := γ - Finsupp.equivFunOnFinite.symm (fun _ ↦ (1 : ℕ))
    have hm' : (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦ γ' i) = m - 1 := by
      apply le_antisymm
      · refine Nat.le_sub_of_add_le
          ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_)
        have hi : (Finset.univ.inf' Finset.univ_nonempty fun j : I ↦ γ' j) ≤ γ' i :=
          Finset.inf'_le _ (Finset.mem_univ i)
        have hγ'i : γ' i = γ i - (1 : ℕ) := by simp [γ']
        have h1 : 1 ≤ γ i := hall i
        omega
      · refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_
        have hle_i : m ≤ γ i := Finset.inf'_le _ (Finset.mem_univ i)
        have hγ'i : γ' i = γ i - (1 : ℕ) := by simp [γ']
        omega
    rw [coeff_poincareSeries, hm']
    have hshift : ∀ k ∈ Finset.Iic (m - 1),
        MvPowerSeries.coeff (γ' - Finsupp.equivFunOnFinite.symm (fun _ ↦ k))
            (poincareNumerator K F) =
          MvPowerSeries.coeff (γ - Finsupp.equivFunOnFinite.symm (fun _ ↦ k + 1))
            (poincareNumerator K F) := by
      intro k _
      refine congrArg (fun μ ↦ MvPowerSeries.coeff μ (poincareNumerator K F))
        (Finsupp.ext fun i ↦ ?_)
      have hγ'i : γ' i = γ i - (1 : ℕ) := by simp [γ']
      change γ' i - k = γ i - (k + 1)
      omega
    rw [Finset.sum_congr rfl hshift, sum_Iic_eq_zero_add _ hm1]
    have h0 : γ - Finsupp.equivFunOnFinite.symm (fun _ : I ↦ (0 : ℕ)) = γ := by
      refine Finsupp.ext fun i ↦ ?_
      change γ i - (0 : ℕ) = γ i
      exact Nat.sub_zero (γ i)
    rw [h0]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall, zero_sub]
    have hm0 : (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦ γ i) = 0 := by
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have h0 : γ i₀ = 0 := by omega
      have hle : (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦ γ i) ≤ γ i₀ :=
        Finset.inf'_le _ (Finset.mem_univ i₀)
      omega
    rw [coeff_poincareSeries, hm0]
    have hIic0 : Finset.Iic (0 : ℕ) = {0} := by ext x; simp
    rw [hIic0, Finset.sum_singleton]
    have h0 : γ - Finsupp.equivFunOnFinite.symm (fun _ : I ↦ (0 : ℕ)) = γ := by
      refine Finsupp.ext fun i ↦ ?_
      change γ i - (0 : ℕ) = γ i
      exact Nat.sub_zero (γ i)
    rw [h0]

/-- **One-variable specialization ($|I| = 1$)**: when $I = \mathrm{Unit}$, the $n$-th coefficient
($n \in \mathbb{N}$) of `poincareSeries K F` equals
$\dim_K(\mathcal{F}(n) / \mathcal{F}(n + 1))$. -/
theorem poincareSeries_unit_coeff (K : Type*) [Field K] [Algebra K R]
    (F : (Unit → ℕ) → Ideal R) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single () n) (poincareSeries K F) =
      (gradedPieceDim K F (fun _ ↦ (n : ℤ)) : ℤ) := by
  rw [coeff_poincareSeries]
  have hinf :
      (Finset.univ.inf' Finset.univ_nonempty fun i : Unit ↦ (Finsupp.single () n) i) = n := by
    simp
  rw [hinf]
  have hnum : ∀ k ∈ Finset.Iic n,
      MvPowerSeries.coeff (Finsupp.single () n - Finsupp.equivFunOnFinite.symm (fun _ ↦ k))
        (poincareNumerator K F) =
      (gradedPieceDim K F (fun _ ↦ ((n - k : ℕ) : ℤ)) : ℤ) -
        if n - k = 0 then 0
        else (gradedPieceDim K F (fun _ ↦ ((n - k - 1 : ℕ) : ℤ)) : ℤ) := by
    intro k hk
    simp only [Finset.mem_Iic] at hk
    rw [coeff_poincareNumerator]
    simp only [Fintype.card_unit, Nat.sub_self, pow_zero, one_mul]
    have hpow : (Finset.univ : Finset Unit).powerset = {∅, {()}} := by decide
    rw [hpow, Finset.sum_pair (by decide)]
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.notMem_empty, ↓reduceIte,
      Finset.card_singleton, pow_one, neg_mul, Finset.mem_singleton]
    have hsub0 : (Finsupp.single () n - Finsupp.equivFunOnFinite.symm (fun _ : Unit ↦ k)) () =
        n - k := by simp
    simp only [hsub0, sub_zero]
    congr 1
    split_ifs with hnk
    · have h0 : posPart (fun _ : Unit ↦ ((n - k : ℕ) : ℤ) - 1) =
          posPart (fun _ : Unit ↦ (((n - k : ℕ) : ℤ) - 1) + 1) := by
        ext u; simp [posPart, hnk]
      have hdim0 : gradedPieceDim K F (fun _ : Unit ↦ ((n - k : ℕ) : ℤ) - 1) = 0 := by
        unfold gradedPieceDim
        have htop : Submodule.comap
            (F (posPart (fun _ : Unit ↦ ((n - k : ℕ) : ℤ) - 1))).subtype
            (F (posPart (fun _ : Unit ↦ (((n - k : ℕ) : ℤ) - 1) + 1))) = ⊤ := by
          ext x
          simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_top, iff_true]
          exact h0 ▸ x.2
        rw [htop]
        let _ : Subsingleton
            ((F (posPart (fun _ : Unit ↦ ((n - k : ℕ) : ℤ) - 1))) ⧸
              (⊤ : Submodule R (F (posPart (fun _ : Unit ↦ ((n - k : ℕ) : ℤ) - 1))))) :=
          Submodule.Quotient.subsingleton_iff.mpr rfl
        exact Module.finrank_zero_of_subsingleton
      rw [hdim0, Nat.cast_zero]
    · congr 2
      refine gradedPieceDim_congr K ?_ ?_ <;>
        (congr 1; ext u; simp only [posPart]; omega)
  rw [Finset.sum_congr rfl hnum]
  induction n with
  | zero =>
    have hIic0 : Finset.Iic (0 : ℕ) = {0} := by ext x; simp
    rw [hIic0, Finset.sum_singleton]
    simp
  | succ m ih =>
    rw [sum_Iic_succ]
    have htop_term :
        (gradedPieceDim K F (fun _ ↦ ((m + 1 - (m + 1) : ℕ) : ℤ)) : ℤ) -
          (if m + 1 - (m + 1) = 0 then 0
            else (gradedPieceDim K F (fun _ ↦ ((m + 1 - (m + 1) - 1 : ℕ) : ℤ)) : ℤ)) =
        (gradedPieceDim K F (fun _ ↦ (0 : ℤ)) : ℤ) := by simp
    have hshift : ∀ k ∈ Finset.Iic m,
        ((gradedPieceDim K F (fun _ ↦ ((m + 1 - k : ℕ) : ℤ)) : ℤ) -
          if m + 1 - k = 0 then 0
          else (gradedPieceDim K F (fun _ ↦ ((m + 1 - k - 1 : ℕ) : ℤ)) : ℤ)) =
        ((gradedPieceDim K F (fun _ ↦ ((m - k + 1 : ℕ) : ℤ)) : ℤ) -
          (gradedPieceDim K F (fun _ ↦ ((m - k : ℕ) : ℤ)) : ℤ)) := by
      intro k hk
      simp only [Finset.mem_Iic] at hk
      rw [ite_eq_right_iff.mpr (by omega)]
      congr 1
      · refine congrArg Nat.cast (gradedPieceDim_congr K ?_ ?_) <;>
          (congr 1; ext u; simp only [posPart]; omega)
      · refine congrArg Nat.cast (gradedPieceDim_congr K ?_ ?_) <;>
          (congr 1; ext u; simp only [posPart]; omega)
    rw [htop_term, Finset.sum_congr rfl hshift, Finset.sum_sub_distrib]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hmpos).symm
      have hsum1 : ∑ k ∈ Finset.Iic m, (gradedPieceDim K F (fun _ ↦ ((m - k + 1 : ℕ) : ℤ)) : ℤ) =
          (gradedPieceDim K F (fun _ ↦ ((m + 1 : ℕ) : ℤ)) : ℤ) +
            ∑ j ∈ Finset.Iic (m - 1), (gradedPieceDim K F (fun _ ↦ ((m - j : ℕ) : ℤ)) : ℤ) := by
        rw [sum_Iic_eq_zero_add _ hmpos]
        simp only [Nat.sub_zero]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Iic] at hj
        refine congrArg Nat.cast (gradedPieceDim_congr K ?_ ?_) <;>
          (congr 1; ext u; simp only [posPart]; have := hmpos; omega)
      have hsum2 : ∑ k ∈ Finset.Iic m, (gradedPieceDim K F (fun _ ↦ ((m - k : ℕ) : ℤ)) : ℤ) =
          (∑ j ∈ Finset.Iic (m - 1), (gradedPieceDim K F (fun _ ↦ ((m - j : ℕ) : ℤ)) : ℤ)) +
            (gradedPieceDim K F (fun _ ↦ (0 : ℤ)) : ℤ) := by
        nth_rw 1 [hm_eq]
        rw [sum_Iic_succ, add_comm]
        have hlast : m - ((m - 1) + 1) = 0 := by
          have := hmpos
          omega
        rw [hlast]
        simp only [Nat.cast_zero]
      rw [hsum1, hsum2]
      ring

end PoincareSeriesDef

/-! ### 3.2 Coefficientwise Convergence of Poincaré Series (Corollary 1.2) -/

section Corollary32

namespace EmbeddedResolutionTower

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {o : X} {I_S : Ideal (X.presheaf.stalk o)} {I : Type*} [Fintype I]
  (T : EmbeddedResolutionTower o I_S I)

/-- The multivariable Poincaré series $P_{\mathcal{F}_{I, m}}(t)$ associated with the $m$-th
approximating filtration $\mathcal{F}_{I, m}$ on $\mathcal{O}_{X, o}$ (`arXiv:2405.10898`,
Definition 1.1). -/
noncomputable def poincareSeriesF [DecidableEq I] [Nonempty I] (K : Type*) [Field K]
    [Algebra K (X.presheaf.stalk o)] (m : ℕ) : MvPowerSeries I ℤ :=
  poincareSeries K (T.filtrationF m)

/-- The multivariable Poincaré series $P_{\overline{\mathcal{G}_I}}(t)$ associated with the
divisorial filtration $\overline{\mathcal{G}_I}$ on $\mathcal{O}_{S, o}$ (`arXiv:2405.10898`,
Definition 1.1). -/
noncomputable def poincareSeriesGBar [DecidableEq I] [Nonempty I] (K : Type*) [Field K]
    [Algebra K (X.presheaf.stalk o)] : MvPowerSeries I ℤ :=
  poincareSeries K T.filtrationGBar

/-- Stabilization of the graded piece dimensions
$\dim_K(\mathcal{F}_{I, m}(\ell) / \mathcal{F}_{I, m}(\ell + \bar{1})) =
\dim_K(\overline{\mathcal{G}_I}(\ell) / \overline{\mathcal{G}_I}(\ell + \bar{1}))$
for all $m \ge \max_{i \in I} \max(0, \ell_i + 1)$. -/
theorem gradedPieceDim_filtrationF_eq_filtrationGBar (K : Type*) [Field K]
    [Algebra K (X.presheaf.stalk o)]
    (ℓ : I → ℤ) {m : ℕ} (hm : Finset.univ.sup (posPart (fun i ↦ ℓ i + 1)) ≤ m) :
    gradedPieceDim K (T.filtrationF m) ℓ = gradedPieceDim K T.filtrationGBar ℓ := by
  have hm₀ : Finset.univ.sup (posPart ℓ) ≤ m :=
    le_trans (Finset.sup_mono_fun fun i _ ↦ posPart_le_of_le (fun j ↦ by omega) i) hm
  have hF0 : T.filtrationF m (posPart ℓ) = T.filtrationG (posPart ℓ) := by
    rw [T.filtrationF_stabilizes (posPart ℓ) hm₀]
    exact le_antisymm (T.filtrationF_le_filtrationG _ _) (T.filtrationG_le_filtrationF_sup _)
  have hF1 : T.filtrationF m (posPart (fun i ↦ ℓ i + 1)) =
      T.filtrationG (posPart (fun i ↦ ℓ i + 1)) := by
    rw [T.filtrationF_stabilizes (posPart (fun i ↦ ℓ i + 1)) hm]
    exact le_antisymm (T.filtrationF_le_filtrationG _ _) (T.filtrationG_le_filtrationF_sup _)
  have hdimG : gradedPieceDim K (T.filtrationF m) ℓ = gradedPieceDim K T.filtrationG ℓ :=
    gradedPieceDim_congr K hF0 hF1
  rw [hdimG]
  dsimp only [gradedPieceDim]
  exact (EmbeddedResolutionTower.finrank_quotientGBar_eq_finrank_quotientG T K ℓ).symm

/-- **Corollary 1.2 (coefficientwise stabilization)** (`arXiv:2405.10898`):
for every multi-exponent $\gamma : I \to_0 \mathbb{N}$ and every
$m \ge (\max_{i \in I} \gamma_i) + 1$, the $\gamma$-coefficient of $P_{\mathcal{F}_{I, m}}(t)$
equals the $\gamma$-coefficient of $P_{\overline{\mathcal{G}_I}}(t)$. -/
theorem poincareSeriesF_coeff_eventually_eq [DecidableEq I] [Nonempty I] (K : Type*) [Field K]
    [Algebra K (X.presheaf.stalk o)]
    (γ : I →₀ ℕ) {m : ℕ} (hm : Finset.univ.sup γ + 1 ≤ m) :
    MvPowerSeries.coeff γ (T.poincareSeriesF K m) =
      MvPowerSeries.coeff γ (T.poincareSeriesGBar K) := by
  dsimp [poincareSeriesF, poincareSeriesGBar]
  rw [coeff_poincareSeries, coeff_poincareSeries]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set δ := γ - Finsupp.equivFunOnFinite.symm (fun _ ↦ k)
  rw [coeff_poincareNumerator, coeff_poincareNumerator]
  congr 1
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  congr 2
  refine T.gradedPieceDim_filtrationF_eq_filtrationGBar K _ ?_
  refine le_trans (Finset.sup_le fun i _ ↦ ?_) hm
  dsimp [posPart, δ]
  have hle : γ i ≤ Finset.univ.sup γ := Finset.le_sup (Finset.mem_univ i)
  split_ifs <;> omega

/-- **Corollary 1.2 (limit in the formal power series topology)** (`arXiv:2405.10898`):
for every finite set $S$ of multi-exponents in $\mathbb{N}^I$, there exists
$M_0 \in \mathbb{N}$ such that for all $m \ge M_0$ and all $\gamma \in S$, the $\gamma$-coefficients
of $P_{\mathcal{F}_{I, m}}(t)$ and $P_{\overline{\mathcal{G}_I}}(t)$ coincide:
$$\lim_m P_{\cF_{I,m}}(t) = P_{\overline{\cG_I}}(t).$$ -/
theorem poincareSeriesF_eventually_eq_on [DecidableEq I] [Nonempty I] (K : Type*) [Field K]
    [Algebra K (X.presheaf.stalk o)]
    (S : Finset (I →₀ ℕ)) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ γ ∈ S,
      MvPowerSeries.coeff γ (T.poincareSeriesF K m) =
        MvPowerSeries.coeff γ (T.poincareSeriesGBar K) := by
  let bound : (I →₀ ℕ) → ℕ := fun γ ↦ Finset.univ.sup γ + 1
  refine ⟨S.sup bound, fun m hm γ hγ ↦ ?_⟩
  exact T.poincareSeriesF_coeff_eventually_eq K γ
    (le_trans (Finset.le_sup (f := bound) hγ) hm)

end EmbeddedResolutionTower

end Corollary32

/-! ### 3.3 Specialization to Reduced Plane Curve Germs -/

section PlaneCurveSpecialization

private lemma length_quotient_span_pair_eq_quotient_span_singleton {R : Type*} [CommRing R]
    (g f : R) :
    let B := R ⧸ Ideal.span {g}
    let q : R →+* B := Ideal.Quotient.mk (Ideal.span {g})
    Module.length R (R ⧸ Ideal.span {g, f}) = Module.length B (B ⧸ Ideal.span {q f}) := by
  intro B q
  let ψ : R →ₗ[R] (B ⧸ Ideal.span {q f}) :=
    { toFun := fun r ↦ Ideal.Quotient.mk (Ideal.span {q f}) (q r)
      map_add' := fun r₁ r₂ ↦ by simp [map_add]
      map_smul' := fun r₁ r₂ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        change Ideal.Quotient.mk (Ideal.span {q f}) (q (r₁ * r₂)) =
          q r₁ • Ideal.Quotient.mk (Ideal.span {q f}) (q r₂)
        rw [map_mul]
        exact (Submodule.Quotient.mk_smul (Ideal.span {q f}) (q r₁) (q r₂)).symm }
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨r, rfl⟩
  have hker : LinearMap.ker ψ = Ideal.span {g, f} := by
    ext r
    simp only [LinearMap.mem_ker, ψ, LinearMap.coe_mk, AddHom.coe_mk,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Submodule.mem_span_pair]
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective c
      have hsub : r - r' * f ∈ Ideal.span {g} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
        exact sub_eq_zero.mpr (hc.trans (mul_comm _ _))
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hsub
      refine ⟨a, r', ?_⟩
      change r - r' * f = g * a at ha
      simp only [smul_eq_mul]
      linear_combination -ha
    · rintro ⟨a, b, rfl⟩
      refine ⟨q b, ?_⟩
      simp only [smul_eq_mul, map_add, map_mul]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self g),
        mul_zero, zero_add, mul_comm]
  have e : (R ⧸ Ideal.span {g, f}) ≃ₗ[R] (B ⧸ Ideal.span {q f}) :=
    (Submodule.quotEquivOfEq (Ideal.span {g, f}) (LinearMap.ker ψ) hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective ψ hsurj)
  have hq_surj : Function.Surjective (algebraMap R B) := Ideal.Quotient.mk_surjective
  have : IsScalarTower R B (B ⧸ Ideal.span {q f}) :=
    ⟨fun r b x ↦ by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk (Ideal.span {q f}) ((q r * b) * y) =
        Ideal.Quotient.mk (Ideal.span {q f}) (q r * (b * y))
      rw [mul_assoc]⟩
  rw [e.length_eq]
  exact Module.length_eq_of_surjective hq_surj

private lemma length_quotient_span_singleton_eq_of_birational
    {B D : Type*} [CommRing B] [IsDomain B] [IsLocalRing B]
    [CommRing D] [IsDomain D] [IsLocalRing D]
    (φ : B →+* D) [IsLocalHom φ] (hinj : Function.Injective φ)
    (hfin : let _ := φ.toAlgebra; Module.Finite B D)
    (hbirat : ∀ d : D, ∃ b₁ b₂ : B, b₂ ≠ 0 ∧ φ b₂ * d = φ b₁)
    (hres : ∀ d : D, ∃ b : B, d - φ b ∈ maximalIdeal D)
    (hB_fl : ∀ r : B, r ≠ 0 → IsFiniteLength B (B ⧸ Ideal.span {r}))
    {b : B} (hb0 : b ≠ 0) :
    Module.length B (B ⧸ Ideal.span {b}) = Module.length D (D ⧸ Ideal.span {φ b}) := by
  let _ : Algebra B D := φ.toAlgebra
  classical
  have hres_surj : Function.Surjective (IsLocalRing.ResidueField.map φ) := by
    intro x
    obtain ⟨d, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨c, hc⟩ := hres d
    refine ⟨IsLocalRing.residue B c, ?_⟩
    rw [IsLocalRing.ResidueField.map_residue, ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff]
    simpa [neg_sub] using neg_mem hc
  have hres_len : Module.length (ResidueField B) (ResidueField D) = 1 := by
    have halg_surj : Function.Surjective (algebraMap (ResidueField B) (ResidueField D)) :=
      hres_surj
    rw [Module.length_eq_of_surjective halg_surj, Module.length_eq_finrank, Module.finrank_self,
      Nat.cast_one]
  have hBD_eq : Module.length B (D ⧸ Ideal.span {φ b}) =
      Module.length D (D ⧸ Ideal.span {φ b}) := by
    rw [IsLocalRing.length_restrictScalars B D (D ⧸ Ideal.span {φ b}), hres_len, mul_one]
  let B' : Submodule B D := LinearMap.range (Algebra.linearMap B D)
  have hfin_DB : Module.length B (D ⧸ B') ≠ ⊤ := by
    obtain ⟨s, hs⟩ := hfin.fg_top
    have hden : ∀ d : D, ∃ b₂ : B, b₂ ≠ 0 ∧ b₂ • d ∈ B' := by
      intro d
      obtain ⟨b₁, b₂, hb₂, hmul⟩ := hbirat d
      refine ⟨b₂, hb₂, b₁, ?_⟩
      change φ b₁ = b₂ • d
      rw [Algebra.smul_def]
      exact hmul.symm
    choose den hden_ne hden_mem using hden
    let r : B := ∏ d ∈ s, den d
    have hr0 : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d _ ↦ hden_ne d
    have hr_ann : ∀ x : D, r • x ∈ B' := by
      intro x
      have hx : x ∈ Submodule.span B (s : Set D) := hs.symm ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem d hd =>
        have hr_fac : ∃ q : B, r = q * den d := by
          refine ⟨∏ d' ∈ s.erase d, den d', ?_⟩
          rw [mul_comm]
          exact (Finset.mul_prod_erase s den hd).symm
        obtain ⟨q, hq⟩ := hr_fac
        rw [hq, mul_smul]
        exact B'.smul_mem q (hden_mem d)
      | zero => simp
      | add x y _ _ ihx ihy => rw [smul_add]; exact B'.add_mem ihx ihy
      | smul c x _ ihx => rw [smul_comm]; exact B'.smul_mem c ihx
    let _ : Fintype s := inferInstance
    let ψ : (s → (B ⧸ Ideal.span {r})) →ₗ[B] (D ⧸ B') :=
      ∑ d : s, ((Ideal.span {r}).liftQ
        (B'.mkQ.comp (LinearMap.toSpanSingleton B D d.1))
        (fun c hc ↦ by
          obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hc
          change B'.mkQ (c • d.1) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hq, mul_comm, mul_smul]
          exact B'.smul_mem q (hr_ann d.1))).comp (LinearMap.proj d)
    have hψ_surj : Function.Surjective ψ := by
      intro y
      induction y using Submodule.Quotient.induction_on with
      | H x =>
        have hx : x ∈ Submodule.span B (s : Set D) := hs.symm ▸ Submodule.mem_top
        induction hx using Submodule.span_induction with
        | mem d hd =>
          refine ⟨fun d' ↦ if hd' : d'.1 = d then Ideal.Quotient.mk _ 1 else 0, ?_⟩
          simp only [ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
          rw [Finset.sum_eq_single ⟨d, hd⟩]
          · simp only [↓reduceDIte]
            change (Submodule.liftQ _ _ _) (Submodule.Quotient.mk 1) = _
            rw [Submodule.liftQ_apply]
            simp [one_smul]
          · intro d' _ hne
            have hne' : d'.1 ≠ d := fun h ↦ hne (Subtype.ext h)
            simp [hne']
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        | zero => exact ⟨0, map_zero ψ⟩
        | add x y _ _ ihx ihy =>
          obtain ⟨fx, hfx⟩ := ihx
          obtain ⟨fy, hfy⟩ := ihy
          exact ⟨fx + fy, by rw [map_add, hfx, hfy]; rfl⟩
        | smul c x _ ihx =>
          obtain ⟨fx, hfx⟩ := ihx
          exact ⟨c • fx, by rw [map_smul, hfx]; rfl⟩
    have hfin_dom : Module.length B (s → (B ⧸ Ideal.span {r})) ≠ ⊤ := by
      rw [Module.length_pi_of_fintype]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hlen_r : Module.length B (B ⧸ Ideal.span {r}) ≠ ⊤ :=
        Module.length_ne_top_iff.mpr (hB_fl r hr0)
      exact WithTop.mul_ne_top (ENat.natCast_ne_top _) hlen_r
    exact ne_top_of_le_ne_top hfin_dom (Module.length_le_of_surjective ψ hψ_surj)
  let mulB : D →ₗ[B] D := LinearMap.lsmul B D b
  let bD : Submodule B D := LinearMap.range mulB
  let bB' : Submodule B D := B'.map mulB
  have hbB'_le_B' : bB' ≤ B' := by
    rintro _ ⟨x, ⟨c, rfl⟩, rfl⟩
    refine ⟨b * c, ?_⟩
    change φ (b * c) = b • φ c
    rw [Algebra.smul_def, map_mul]
    rfl
  have hbB'_le_bD : bB' ≤ bD := LinearMap.map_le_range
  have hlen1 : Module.length B (D ⧸ bB') =
      Module.length B (B ⧸ Ideal.span {b}) + Module.length B (D ⧸ B') := by
    let f₁ : (B' ⧸ bB'.comap B'.subtype) →ₗ[B] (D ⧸ bB') :=
      Submodule.mapQ _ _ B'.subtype fun x hx ↦ hx
    let f₂ : (D ⧸ bB') →ₗ[B] (D ⧸ B') :=
      Submodule.mapQ _ _ LinearMap.id fun x hx ↦ hbB'_le_B' hx
    have hf₁_inj : Function.Injective f₁ := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ]
      ext ⟨x, hx⟩
      simp
    have hf₂_surj : Function.Surjective f₂ := fun z ↦ by
      induction z using Submodule.Quotient.induction_on with
      | H x => exact ⟨Submodule.Quotient.mk x, rfl⟩
    have hexact : Function.Exact f₁ f₂ := by
      rw [LinearMap.exact_iff]
      ext z
      induction z using Submodule.Quotient.induction_on with
      | H x =>
        simp only [LinearMap.mem_ker, LinearMap.mem_range, f₁, f₂]
        constructor
        · intro hx
          rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
          refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
          rfl
        · rintro ⟨w, hw⟩
          induction w using Submodule.Quotient.induction_on with
          | H y =>
            rw [← hw, Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
            exact y.2
    have hadd := Module.length_eq_add_of_exact f₁ f₂ hf₁_inj hf₂_surj hexact
    have eB : (B ⧸ Ideal.span {b}) ≃ₗ[B] (B' ⧸ bB'.comap B'.subtype) := by
      let e0 : B ≃ₗ[B] B' :=
        LinearEquiv.ofBijective
          ({ toFun := fun c ↦ ⟨φ c, c, rfl⟩
             map_add' := fun c₁ c₂ ↦ Subtype.ext (map_add φ c₁ c₂)
             map_smul' := fun c₁ c₂ ↦ Subtype.ext (by
               change φ (c₁ * c₂) = c₁ • φ c₂
               rw [Algebra.smul_def, map_mul]
               rfl) } : B →ₗ[B] B')
          ⟨fun c₁ c₂ h ↦ hinj (congrArg Subtype.val h),
           fun ⟨_, c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩⟩
      refine Submodule.Quotient.equiv _ _ e0 ?_
      ext ⟨_, ⟨c, rfl⟩⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
        Ideal.mem_span_singleton, bB', LinearEquiv.coe_coe]
      constructor
      · rintro ⟨c', ⟨q, rfl⟩, hc'⟩
        have hcc : b * q = c := hinj (congrArg Subtype.val hc')
        refine ⟨φ q, ⟨q, rfl⟩, ?_⟩
        change b • φ q = φ c
        rw [← hcc, map_mul, Algebra.smul_def]
        rfl
      · rintro ⟨_, ⟨q, rfl⟩, hq⟩
        refine ⟨b * q, ⟨q, rfl⟩, Subtype.ext ?_⟩
        change φ (b * q) = φ c
        rw [map_mul]
        exact hq
    rw [hadd, eB.length_eq]
  have hlen2 : Module.length B (D ⧸ bB') =
      Module.length B (D ⧸ B') + Module.length B (D ⧸ bD) := by
    let g₁ : (bD ⧸ bB'.comap bD.subtype) →ₗ[B] (D ⧸ bB') :=
      Submodule.mapQ _ _ bD.subtype fun x hx ↦ hx
    let g₂ : (D ⧸ bB') →ₗ[B] (D ⧸ bD) :=
      Submodule.mapQ _ _ LinearMap.id fun x hx ↦ hbB'_le_bD hx
    have hg₁_inj : Function.Injective g₁ := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ]
      ext ⟨x, hx⟩
      simp
    have hg₂_surj : Function.Surjective g₂ := fun z ↦ by
      induction z using Submodule.Quotient.induction_on with
      | H x => exact ⟨Submodule.Quotient.mk x, rfl⟩
    have hexact : Function.Exact g₁ g₂ := by
      rw [LinearMap.exact_iff]
      ext z
      induction z using Submodule.Quotient.induction_on with
      | H x =>
        simp only [LinearMap.mem_ker, LinearMap.mem_range, g₁, g₂]
        constructor
        · intro hx
          rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
          exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩
        · rintro ⟨w, hw⟩
          induction w using Submodule.Quotient.induction_on with
          | H y =>
            rw [← hw, Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
            exact y.2
    have hadd := Module.length_eq_add_of_exact g₁ g₂ hg₁_inj hg₂_surj hexact
    have hmulB_inj : Function.Injective mulB := by
      intro x₁ x₂ h
      have hφb : φ b ≠ 0 := (map_ne_zero_iff φ hinj).mpr hb0
      have hmul : φ b * x₁ = φ b * x₂ := by
        change b • x₁ = b • x₂ at h
        rwa [Algebra.smul_def] at h
      exact mul_left_cancel₀ hφb hmul
    have eD : (D ⧸ B') ≃ₗ[B] (bD ⧸ bB'.comap bD.subtype) := by
      let e0 : D ≃ₗ[B] bD := LinearEquiv.ofInjective mulB hmulB_inj
      refine Submodule.Quotient.equiv _ _ e0 ?_
      ext ⟨_, ⟨x, rfl⟩⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, bB',
        LinearEquiv.coe_coe]
      constructor
      · rintro ⟨y, hy, hxy⟩
        exact ⟨y, hy, congrArg Subtype.val hxy⟩
      · rintro ⟨y, hy, hxy⟩
        exact ⟨y, hy, Subtype.ext hxy⟩
    rw [hadd, eD.length_eq]
  have hbD_eq : bD = (Ideal.span {φ b}).restrictScalars B := by
    ext d
    simp only [bD, LinearMap.mem_range, mulB, LinearMap.lsmul_apply, Algebra.smul_def,
      Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩⟩
  have hlen_bD : Module.length B (D ⧸ bD) = Module.length B (D ⧸ Ideal.span {φ b}) := by
    let eQ : (D ⧸ bD) ≃ₗ[B] (D ⧸ (Ideal.span {φ b}).restrictScalars B) :=
      Submodule.quotEquivOfEq bD _ hbD_eq
    exact eQ.length_eq
  have hsum_eq : Module.length B (B ⧸ Ideal.span {b}) + Module.length B (D ⧸ B') =
      Module.length B (D ⧸ B') + Module.length D (D ⧸ Ideal.span {φ b}) :=
    hlen1.symm.trans (hlen2.trans (congrArg (Module.length B (D ⧸ B') + ·)
      (hlen_bD.trans hBD_eq)))
  rw [add_comm (Module.length B (D ⧸ B'))] at hsum_eq
  exact WithTop.add_right_cancel hfin_DB hsum_eq

namespace EmbeddedResolutionTower

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {o : X} {I_S : Ideal (X.presheaf.stalk o)} {I : Type*} [Fintype I]
  (T : EmbeddedResolutionTower o I_S I)

/-- Induced local ring homomorphism
$\mathcal{O}_{X, o} / (g_i) \to \mathcal{O}_{X_m, \eta_{C_i}(m)} / (y_{m, i})$ along the strict
transform $\widetilde{S_i} \to S_i$. -/
@[expose]
noncomputable def quotientBranchHom (m : ℕ) (i : I) {g_i : X.presheaf.stalk o}
    (hmap : T.pullbackHom m i g_i ∈ Ideal.span {T.strictParam m i}) :
    (X.presheaf.stalk o ⧸ Ideal.span {g_i}) →+*
      ((T.model m).presheaf.stalk (T.centerPoint m i) ⧸ Ideal.span {T.strictParam m i}) :=
  Ideal.quotientMap (Ideal.span {T.strictParam m i}) (T.pullbackHom m i)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmap))

/-- **Invariance of curve intersection multiplicities under embedded resolution**
(`arXiv:2405.10898`, Section 3, lines 836–838): for a smooth surface $(X, o)$ (2-dimensional
regular local ring $\mathcal{O}_{X, o}$), an irreducible curve branch $S_i = \{g_i = 0\}$ whose
strict transform at $C_i$ is $\widetilde{S_i} = \{y_{m, i} = 0\}$, and where
$\widetilde{S_i} \to S_i$ is a finite birational normalization map preserving the residue field at
$C_i$, we have $\mathrm{mult}_o(\mathrm{div}(f), S_i) = \mathrm{mult}_{C_i}(\mathrm{div}(\pi_m^* f),
\widetilde{S_i})$ for all $f \in \mathcal{O}_{X, o}$. -/
theorem curveVal_eq_pullback_intersectionMult
    (hd : ringKrullDim (X.presheaf.stalk o) = 2)
    (m : ℕ) (i : I) (hproj : T.proj m (T.centerPoint m i) = o) {g_i : X.presheaf.stalk o}
    (hg0 : g_i ≠ 0) (hgp : (Ideal.span {g_i}).IsPrime)
    (hmap : T.pullbackHom m i g_i ∈ Ideal.span {T.strictParam m i})
    (hinj : Function.Injective (T.quotientBranchHom m i hmap))
    (hfin : let _ := (T.quotientBranchHom m i hmap).toAlgebra;
      Module.Finite (X.presheaf.stalk o ⧸ Ideal.span {g_i})
        ((T.model m).presheaf.stalk (T.centerPoint m i) ⧸ Ideal.span {T.strictParam m i}))
    (hbirat : ∀ d, ∃ b₁ b₂, b₂ ≠ 0 ∧
      T.quotientBranchHom m i hmap b₂ * d = T.quotientBranchHom m i hmap b₁)
    (hres : ∀ d, ∃ b,
      ∃ x ∈ maximalIdeal ((T.model m).presheaf.stalk (T.centerPoint m i)),
      d - T.quotientBranchHom m i hmap b = Ideal.Quotient.mk _ x)
    (f : X.presheaf.stalk o) :
    intersectionMult g_i f = intersectionMult (T.strictParam m i) (T.pullbackHom m i f) := by
  let R := X.presheaf.stalk o
  let A := (T.model m).presheaf.stalk (T.centerPoint m i)
  let y := T.strictParam m i
  have hym : y ∈ maximalIdeal A := T.strictParam_mem_maximalIdeal m i
  have hy2 : y ∉ maximalIdeal A ^ 2 := T.strictParam_notMem_sq m i
  have hy0 : y ≠ 0 := T.strictParam_ne_zero m i
  have hyp : (Ideal.span {y}).IsPrime :=
    TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq hym hy2
  have hdA : ringKrullDim A = 2 := T.dim_centerStalk_eq_two m i
  by_cases hdvd : g_i ∣ f
  · have hlhs : intersectionMult g_i f = ⊤ :=
      (intersectionMult_eq_top_iff_of_prime hd hg0 hgp f).mpr hdvd
    obtain ⟨c, rfl⟩ := hdvd
    have hydvd : y ∣ T.pullbackHom m i (g_i * c) := by
      rw [map_mul]
      exact dvd_mul_of_dvd_left (Ideal.mem_span_singleton.mp hmap) _
    have hrhs : intersectionMult y (T.pullbackHom m i (g_i * c)) = ⊤ :=
      (intersectionMult_eq_top_iff_of_prime hdA hy0 hyp _).mpr hydvd
    exact hlhs.trans hrhs.symm
  · let B := R ⧸ Ideal.span {g_i}
    let D := A ⧸ Ideal.span {y}
    have : (Ideal.span {g_i}).IsPrime := hgp
    have : (Ideal.span {y}).IsPrime := hyp
    let _ : IsDomain B := Ideal.Quotient.isDomain (Ideal.span {g_i})
    let _ : IsDomain D := Ideal.Quotient.isDomain (Ideal.span {y})
    let _ : IsLocalRing B :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {g_i})) Ideal.Quotient.mk_surjective
    let _ : IsLocalRing D :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {y})) Ideal.Quotient.mk_surjective
    let φ : B →+* D := T.quotientBranchHom m i hmap
    have hlocal_pull : IsLocalHom (T.pullbackHom m i) := by
      change IsLocalHom (X.presheaf.stalkSpecializes (T.proj_centerPoint m i) ≫
        (T.proj m).stalkMap (T.centerPoint m i)).hom
      have heq : X.presheaf.stalkSpecializes (T.proj_centerPoint m i) =
          (X.presheaf.stalkCongr (Inseparable.of_eq hproj.symm)).hom := rfl
      rw [heq]
      infer_instance
    have hmk_unit : ∀ r : A, IsUnit (Ideal.Quotient.mk (Ideal.span {y}) r) → IsUnit r := by
      intro r hu
      by_contra hnu
      have hmemA : r ∈ maximalIdeal A :=
        (IsLocalRing.mem_maximalIdeal r).mpr (mem_nonunits_iff.mpr hnu)
      obtain ⟨u, hu_eq⟩ := hu
      obtain ⟨u', hu'⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : Dˣ) : D)
      have h1 : Ideal.Quotient.mk (Ideal.span {y}) (r * u') = 1 := by
        rw [map_mul, ← hu_eq, hu', Units.mul_inv]
      have hsub : 1 - r * u' ∈ Ideal.span {y} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h1, sub_self]
      have hle : Ideal.span {y} ≤ maximalIdeal A :=
        (Ideal.span_singleton_le_iff_mem _).mpr hym
      have h1m : (1 : A) ∈ maximalIdeal A := by
        have hsum := add_mem (hle hsub) (Ideal.mul_mem_right u' _ hmemA)
        rwa [sub_add_cancel] at hsum
      exact Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
    have hlocal_φ : IsLocalHom φ := by
      refine ⟨fun b hb ↦ ?_⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hφr : φ (Ideal.Quotient.mk (Ideal.span {g_i}) r) =
          Ideal.Quotient.mk (Ideal.span {y}) (T.pullbackHom m i r) := rfl
      rw [hφr] at hb
      have hu_pull : IsUnit (T.pullbackHom m i r) := hmk_unit _ hb
      exact (IsLocalHom.map_nonunit r hu_pull).map (Ideal.Quotient.mk (Ideal.span {g_i}))
    have hresD : ∀ d : D, ∃ b : B, d - φ b ∈ maximalIdeal D := by
      intro d
      obtain ⟨b, x, hx, hsub⟩ := hres d
      refine ⟨b, ?_⟩
      rw [hsub, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact (IsLocalRing.mem_maximalIdeal x).mp hx (hmk_unit x hu)
    have hB_fl : ∀ r : B, r ≠ 0 → IsFiniteLength B (B ⧸ Ideal.span {r}) := by
      intro r hr0
      obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective r
      have hndvd : ¬ g_i ∣ r' := by
        intro h
        exact hr0 (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h))
      have hne : intersectionMult g_i r' ≠ ⊤ :=
        (intersectionMult_eq_top_iff_of_prime hd hg0 hgp r').not.mpr hndvd
      rw [intersectionMult_def, length_quotient_span_pair_eq_quotient_span_singleton] at hne
      exact Module.length_ne_top_iff.mp hne
    let b : B := Ideal.Quotient.mk (Ideal.span {g_i}) f
    have hb0 : b ≠ 0 := by
      intro h
      exact hdvd (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
    rw [intersectionMult_def, intersectionMult_def,
      length_quotient_span_pair_eq_quotient_span_singleton g_i f,
      length_quotient_span_pair_eq_quotient_span_singleton y (T.pullbackHom m i f)]
    exact length_quotient_span_singleton_eq_of_birational φ hinj hfin hbirat hresD hB_fl hb0

/-- **Specialization to reduced plane curve germs** (`arXiv:2405.10898`, Section 3, recovering
Delgado–Galindo–Núñez, Corollary 2): for a reduced curve germ $(S, o) \subset (X, o)$ on a
smooth surface with branches $S_i$ cut out by $g_i \in \mathcal{O}_{X, o}$ whose strict transform
$\widetilde{S_i} \to S_i$ is a finite birational normalization preserving the residue field at
$C_i$ (a closed point mapping to $o$), the curve valuation
$v_{S_i}(f) := \mathrm{mult}_o(\mathrm{div}(f), S_i)$ coincides with
$\mathrm{val}_{C_i}(\bar{f})$ via `curveVal_eq_pullback_intersectionMult` and Lemma 3.2
(`T.centerVal_eq_intersectionMult`). -/
theorem curveVal_eq_centerVal
    (hd : ringKrullDim (X.presheaf.stalk o) = 2)
    (m : ℕ) (i : I) (hproj : T.proj m (T.centerPoint m i) = o) {g_i : X.presheaf.stalk o}
    (hg0 : g_i ≠ 0) (hgp : (Ideal.span {g_i}).IsPrime)
    (hmap : T.pullbackHom m i g_i ∈ Ideal.span {T.strictParam m i})
    (hinj : Function.Injective (T.quotientBranchHom m i hmap))
    (hfin : let _ := (T.quotientBranchHom m i hmap).toAlgebra;
      Module.Finite (X.presheaf.stalk o ⧸ Ideal.span {g_i})
        ((T.model m).presheaf.stalk (T.centerPoint m i) ⧸ Ideal.span {T.strictParam m i}))
    (hbirat : ∀ d, ∃ b₁ b₂, b₂ ≠ 0 ∧
      T.quotientBranchHom m i hmap b₂ * d = T.quotientBranchHom m i hmap b₁)
    (hres : ∀ d, ∃ b,
      ∃ x ∈ maximalIdeal ((T.model m).presheaf.stalk (T.centerPoint m i)),
      d - T.quotientBranchHom m i hmap b = Ideal.Quotient.mk _ x)
    (f : X.presheaf.stalk o) :
    intersectionMult g_i f = T.centerVal i (Ideal.Quotient.mk I_S f) := by
  rw [T.curveVal_eq_pullback_intersectionMult hd m i hproj hg0 hgp hmap hinj hfin hbirat hres f,
    intersectionMult_comm]
  exact (T.centerVal_eq_intersectionMult m i f).symm

end EmbeddedResolutionTower

end PlaneCurveSpecialization

end Papers.arxiv_2405_10898
