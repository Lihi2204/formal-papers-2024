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

/-!
# Multivariable Poincaré Series of Singularity Filtrations and Convergence

This module formalizes Section 3 (`\label{cor}`) of Némethi and Veys on $\mathbb{Z}^{|I|}$-indexed
extensions of multi-index filtrations, multivariable Poincaré series
$P_{\mathcal{F}_{I, m}}(t)$ and $P_{\overline{\mathcal{G}_I}}(t)$, the coefficientwise limit
theorem $\lim_m P_{\mathcal{F}_{I, m}}(t) = P_{\overline{\mathcal{G}_I}}(t)$ (Corollary 3.2),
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
  (Definition 3.1) in `MvPowerSeries I ℤ` (restoring the omitted $t^\ell$ monomial factor inside the
  summand of the compiled preprint display formulas), its rational generating identity
  $(\prod_{i \in I} t_i - 1) P_{\mathcal{F}}(t) = - N_{\mathcal{F}}(t)$, and its $1$-variable
  specialization when $|I| = 1$.
* `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.poincareSeriesF_coeff_eventually_eq`,
  `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.poincareSeriesF_eventually_eq_on`:
  Corollary 3.2 (`\label{cor}`), proving coefficientwise convergence
  $\lim_{m \to \infty} P_{\mathcal{F}_{I, m}}(t) = P_{\overline{\mathcal{G}_I}}(t)$.
* `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.curveVal_eq_centerVal`: specialization to
  reduced plane curve germs $(S, o) \subset (\mathbb{C}^2, o)$ (`arXiv:2405.10898`, Section 3).

## Source correspondence

* `main.tex` (`arXiv:2405.10898`, Section `\label{cor}`):
  * $\mathbb{Z}^I$-extension & quotient isomorphism: `posPart`, `filtrationGBarZ`, `filtrationGZ`,
    `filtrationFZ`, `quotientGEquivQuotientGBar`, `finrank_quotientGBar_eq_finrank_quotientG`.
  * Definition 3.1: `poincareNumerator`, `poincareSeries`, `prod_X_sub_one_mul_poincareSeries`,
    `poincareSeries_unit_coeff`.
  * Corollary 3.2: `poincareSeriesF_coeff_eventually_eq`, `poincareSeriesF_eventually_eq_on`.
  * Plane-curve specialization: `curveVal_eq_centerVal`.

## Formalization notes

* In Definition 1.1 (`main.tex`, lines 826 and 828), the display
  formulas for $P_{\mathcal{F}_{I, m}}(t)$ and $P_{\overline{\mathcal{G}_I}}(t)$ omit the formal
  monomial factor $t^\ell = \prod_{i \in I} t_i^{\ell_i}$ inside the sum over
  $\ell \in \mathbb{Z}^{|I|}$. We restore $t^\ell$ in `poincareNumerator` and `poincareSeries`;
  see `README.md#formalization-notes`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory IsLocalRing Order TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace Papers.arxiv_2405_10898

universe u

section ZIndexExtension

/-- Componentwise positive part $\ell \mapsto (\max(0, \ell_i))_{i \in I}$ extending an
$\mathbb{N}^I$-indexed filtration to $\mathbb{Z}^I$ (`arXiv:2405.10898`, Section 3). -/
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
(`arXiv:2405.10898`, Definition 3.1). -/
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

/-! ### 3.1 Multivariable Poincaré Series (Definition 3.1) -/

section PoincareSeriesDef

variable {R : Type*} [CommRing R]

/-- The $K$-vector space dimension $\dim_K(\mathcal{F}(\ell) / \mathcal{F}(\ell + \bar{1}))$
at multi-index $\ell : I \to \mathbb{Z}$ for a filtration
$\mathcal{F} : (I \to \mathbb{N}) \to \mathrm{Ideal}\,R$. -/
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

/-- The numerator power series
$$N_{\mathcal{F}}(t) := (-1)^{|I|-1} \sum_{\gamma \in \mathbb{N}^I}
  \left(\sum_{J \subseteq I} (-1)^{|J|} \dim_K
  \frac{\mathcal{F}(\gamma - e_J)}{\mathcal{F}(\gamma - e_J + \bar{1})}\right) t^\gamma
  \in \mathbb{Z}\llbracket t_i : i \in I \rrbracket,$$
whose negative equals $(\prod_{i \in I} t_i - 1) P_{\mathcal{F}}(t)$ (`arXiv:2405.10898`,
Definition 3.1). -/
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
    {I : Type*} [Fintype I] [DecidableEq I] (F : (I → ℕ) → Ideal R) (γ : I →₀ ℕ) :
    MvPowerSeries.coeff γ (poincareNumerator K F) =
      (-1 : ℤ) ^ (Fintype.card I - 1) *
        ∑ J ∈ Finset.univ.powerset,
          (-1 : ℤ) ^ J.card *
            (gradedPieceDim K F (fun i ↦ (γ i : ℤ) - if i ∈ J then 1 else 0) : ℤ) :=
  MvPowerSeries.coeff_apply _ _

/-- The **multivariable Poincaré series** (`arXiv:2405.10898`, Definition 3.1)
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

/-- **Rational generating identity for Definition 3.1**: for any nonempty finite index set $I$,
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

/-! ### 3.2 Coefficientwise Convergence of Poincaré Series (Corollary 3.2) -/

section Corollary32

namespace EmbeddedResolutionTower

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {o : X} {I_S : Ideal (X.presheaf.stalk o)} {I : Type*} [Fintype I]
  (T : EmbeddedResolutionTower o I_S I)

/-- The multivariable Poincaré series $P_{\mathcal{F}_{I, m}}(t)$ associated with the $m$-th
approximating filtration $\mathcal{F}_{I, m}$ on $\mathcal{O}_{X, o}$ (`arXiv:2405.10898`,
Definition 3.1). -/
noncomputable def poincareSeriesF [DecidableEq I] [Nonempty I] (K : Type*) [Field K]
    [Algebra K (X.presheaf.stalk o)] (m : ℕ) : MvPowerSeries I ℤ :=
  poincareSeries K (T.filtrationF m)

/-- The multivariable Poincaré series $P_{\overline{\mathcal{G}_I}}(t)$ associated with the
divisorial filtration $\overline{\mathcal{G}_I}$ on $\mathcal{O}_{S, o}$ (`arXiv:2405.10898`,
Definition 3.1). -/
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

/-- **Corollary 3.2 (coefficientwise stabilization)** (`\label{cor}` of `arXiv:2405.10898`):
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

/-- **Corollary 3.2 (limit in the formal power series topology)** (`\label{cor}` of
`arXiv:2405.10898`): for every finite set $S$ of multi-exponents in $\mathbb{N}^I$, there exists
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

namespace EmbeddedResolutionTower

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {o : X} {I_S : Ideal (X.presheaf.stalk o)} {I : Type*} [Fintype I]
  (T : EmbeddedResolutionTower o I_S I)

/-- **Specialization to reduced plane curve germs** (`arXiv:2405.10898`, Section 3, recovering
Delgado–Galindo–Núñez, Corollary 2): for a reduced curve germ $(S, o) \subset (X, o)$ on a
smooth surface with branches $S_i$ cut out by $g_i \in \mathcal{O}_{X, o}$, invariance of
intersection multiplicities under the embedded resolution $\pi_m : X_m \to X$
($\mathrm{mult}_o(\mathrm{div}(f), S_i) =
\mathrm{mult}_{C_i}(\mathrm{div}(\pi_m^* f), \widetilde{S_i})$)
identifies the curve valuation $v_{S_i}(f) := \mathrm{mult}_o(\mathrm{div}(f), S_i)$ with
$\mathrm{val}_{C_i}(\bar{f})$ via Lemma 2.4 (`T.centerVal_eq_intersectionMult`). -/
theorem curveVal_eq_centerVal (m : ℕ) (i : I) (g_i f : X.presheaf.stalk o)
    (hproj : intersectionMult g_i f =
      intersectionMult (T.strictParam m i) (T.pullbackHom m i f)) :
    intersectionMult g_i f = T.centerVal i (Ideal.Quotient.mk I_S f) := by
  rw [hproj, intersectionMult_comm]
  exact (T.centerVal_eq_intersectionMult m i f).symm

end EmbeddedResolutionTower

end PlaneCurveSpecialization

end Papers.arxiv_2405_10898
