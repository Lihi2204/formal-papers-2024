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

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2405_10898.CyclicQuotientSemigroup
public import Papers.arxiv_2405_10898.PoincareSeries

import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic Quotient Singularity $X_{5, 2}$: Toric Filtration and Topological Poincaré Series

This module formalizes Section 4, Example 1.1 of Némethi and Veys on the
$2$-dimensional cyclic quotient singularity $X_{5, 2} = \mathrm{Spec}(\mathbb{C}[\mathcal{S}])$
with reduced Weil divisor $(S, o)$ defined by $y = z = w = 0$ (building on the semigroup, Weil
divisor ideal, and toric weight setup in `CyclicQuotientSemigroup.lean`).

## Main declarations

* `Papers.«arxiv-2405.10898».cyclicQuotientFiltration`,
  `Papers.«arxiv-2405.10898».cyclicQuotientGradedPieceEquiv`,
  `Papers.«arxiv-2405.10898».gradedPieceDim_cyclicQuotientFiltration`,
  `Papers.«arxiv-2405.10898».poincareSeriesCyclicQuotient`,
  `Papers.«arxiv-2405.10898».mul_poincareSeriesCyclicQuotient`,
  `Papers.«arxiv-2405.10898».poincareSeriesCyclicQuotient_coeff_eq_inv_one_sub_X`: the filtration
  $\mathcal{F}_{I, m}(\ell)$ spanned by monomials of weight $\ge \ell$, the explicit
  $\mathbb{C}$-linear isomorphism identifying graded pieces with `weightFiber m ℓ → ℂ`,
  `poincareSeriesCyclicQuotient` defined from `gradedPieceDim ℂ (cyclicQuotientFiltrationUnit m)`,
  its horizontal-slice generating function identity
  $$(1 - t)(1 - t^{2 + 5m}) P_{\mathcal{F}_{I, m}}(t) =
    1 + t^{1 + m} + t^{1 + 2m} + t^{2 + 3m} + t^{2 + 4m},$$
  and coefficientwise stabilization to $(1 - t)^{-1}$.
* `Papers.«arxiv-2405.10898».cyclicQuotientFiltrationGBar`,
  `Papers.«arxiv-2405.10898».cyclicQuotientFiltrationG`,
  `Papers.«arxiv-2405.10898».poincareSeriesCyclicQuotientLimit`,
  `Papers.«arxiv-2405.10898».poincareSeriesCyclicQuotientLimit_eq_inv_one_sub_X`,
  `Papers.«arxiv-2405.10898».poincareSeriesCyclicQuotient_coeff_eq_limit`: the intrinsic and
  lifted limit filtrations on $\mathbb{C}[\mathcal{S}]/(y, z, w) \simeq_{\mathbb{C}} \mathbb{C}[x]$
  and equality $P_{\overline{\mathcal{G}_I}}(t) = (1 - t)^{-1}$.
* `Papers.«arxiv-2405.10898».topologicalSeriesFractional`,
  `Papers.«arxiv-2405.10898».mul_topologicalSeriesFractional`,
  `Papers.«arxiv-2405.10898».integralExponentSubseries`,
  `Papers.«arxiv-2405.10898».specializeSEqOne`,
  `Papers.«arxiv-2405.10898».specializeSEqOne_topologicalSeriesIntegral`: the two-variable
  topological Poincaré series $Z_o(t, s)$ in fractional variables $u = t^{1/5}, v = s^{1/5}$, its
  rational expansion $(1 - u^{2 + 5m} v)(1 - u v^3) Z_o = 1$, and recovery of
  $P_{\mathcal{F}_{I, m}}(t)$ by extracting integral exponents ($5 \mid A \wedge 5 \mid B$) and
  specializing $s = 1$.

## Source correspondence

* `main.tex` (`arXiv:2405.10898`, Section 4, Example 1.1):
  * Filtration $\mathcal{F}_{I, m}$, graded pieces, and $1$-variable Poincaré series:
    `cyclicQuotientFiltration`, `cyclicQuotientGradedPieceEquiv`,
    `poincareSeriesCyclicQuotient`, `mul_poincareSeriesCyclicQuotient`,
    `poincareSeriesCyclicQuotient_coeff_eq_inv_one_sub_X`.
  * Limit filtration $\overline{\mathcal{G}_I}$ and $(1 - t)^{-1}$:
    `cyclicQuotientFiltrationGBar`, `cyclicQuotientFiltrationG`,
    `poincareSeriesCyclicQuotientLimit_eq_inv_one_sub_X`,
    `poincareSeriesCyclicQuotient_coeff_eq_limit`.
  * Two-variable topological Poincaré series $Z_o(t, s)$: `topologicalSeriesFractional`,
    `mul_topologicalSeriesFractional`, `integralExponentSubseries`, `specializeSEqOne`,
    `specializeSEqOne_topologicalSeriesIntegral`.
-/

public section

namespace Papers.arxiv_2405_10898

/-! ### 4.1.3 Filtration $\mathcal{F}_{I, m}(\ell)$, Horizontal Slices, and Poincaré Series -/

/-- The filtration ideal $\mathcal{F}_{I, m}(\ell) \subset \mathbb{C}[\mathcal{S}]$ spanned by
monomials $t^s$ ($s \in \mathcal{S}$) of divisorial weight $\mathrm{val}_{E_{1, m}}(t^s) \ge \ell$
(`arXiv:2405.10898`, Example 1.1). -/
noncomputable def cyclicQuotientFiltration (m ℓ : ℕ) :
    Ideal (AddMonoidAlgebra ℂ cyclicQuotientSemigroup) where
  carrier := {f | ∀ s : cyclicQuotientSemigroup, f.coeff s ≠ 0 → ℓ ≤ toricWeight m s.1}
  add_mem' {f g} hf hg s hs := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hs
    by_cases hfs : f.coeff s = 0
    · rw [hfs, zero_add] at hs
      exact hg s hs
    · exact hf s hfs
  zero_mem' s hs := by
    simp at hs
  smul_mem' c {f} hf s hs := by
    rw [smul_eq_mul, AddMonoidAlgebra.coeff_mul] at hs
    have hex : ∃ a ∈ c.coeff.support, ∃ b ∈ f.coeff.support, a + b = s := by
      by_contra hall
      push Not at hall
      have hzero : (c.coeff.sum fun a x ↦ f.coeff.sum fun b y ↦
          if a + b = s then x * y else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
        dsimp only
        rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq (hall a ha b hb)]
      exact hs hzero
    obtain ⟨a, _, b, hb, rfl⟩ := hex
    have hfb : ℓ ≤ toricWeight m b.1 := hf b (Finsupp.mem_support_iff.mp hb)
    change ℓ ≤ toricWeight m (a.1 + b.1)
    rw [toricWeight_add]
    omega

theorem mem_cyclicQuotientFiltration_iff (m ℓ : ℕ)
    (f : AddMonoidAlgebra ℂ cyclicQuotientSemigroup) :
    f ∈ cyclicQuotientFiltration m ℓ ↔
      ∀ s : cyclicQuotientSemigroup, f.coeff s ≠ 0 → ℓ ≤ toricWeight m s.1 :=
  Iff.rfl

theorem single_mem_cyclicQuotientFiltration_iff (m ℓ : ℕ) (s : cyclicQuotientSemigroup)
    {c : ℂ} (hc : c ≠ 0) :
    AddMonoidAlgebra.single s c ∈ cyclicQuotientFiltration m ℓ ↔ ℓ ≤ toricWeight m s.1 := by
  rw [mem_cyclicQuotientFiltration_iff]
  constructor
  · intro h
    refine h s ?_
    simp [hc]
  · intro h s' hs'
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hs'
    split_ifs at hs' with heq
    · subst heq
      exact h
    · exact absurd rfl hs'

/-- $\mathcal{F}_{I, m}(\ell)$ is spanned over $\mathbb{C}$ by the monomials $t^s$ with
$s \in \mathcal{S}$ and $\mathrm{val}_{E_{1, m}}(t^s) \ge \ell$. -/
theorem cyclicQuotientFiltration_eq_span (m ℓ : ℕ) :
    Submodule.restrictScalars ℂ (cyclicQuotientFiltration m ℓ) =
      Submodule.span ℂ {f : AddMonoidAlgebra ℂ cyclicQuotientSemigroup |
        ∃ s : cyclicQuotientSemigroup,
          ℓ ≤ toricWeight m s.1 ∧ f = AddMonoidAlgebra.single s 1} := by
  apply le_antisymm
  · intro f hf
    rw [← AddMonoidAlgebra.sum_coeff_single f]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    have hsmul : AddMonoidAlgebra.single s (f.coeff s) =
        f.coeff s • AddMonoidAlgebra.single s 1 := by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsmul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, ?_, rfl⟩)
    exact hf s (Finsupp.mem_support_iff.mp hs)
  · refine Submodule.span_le.mpr ?_
    rintro f ⟨s, hs, rfl⟩
    exact (single_mem_cyclicQuotientFiltration_iff m ℓ s one_ne_zero).mpr hs

theorem cyclicQuotientFiltration_antitone (m : ℕ) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    cyclicQuotientFiltration m ℓ₂ ≤ cyclicQuotientFiltration m ℓ₁ := by
  intro f hf s hs
  exact le_trans h (hf s hs)

theorem cyclicQuotientFiltration_mono_step {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (ℓ : ℕ) :
    cyclicQuotientFiltration m₁ ℓ ≤ cyclicQuotientFiltration m₂ ℓ := by
  intro f hf s hs
  have h1 := hf s hs
  have h2 : toricWeight m₁ s.1 ≤ toricWeight m₂ s.1 := by
    rw [toricWeight_def, toricWeight_def]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right s.1.2 hm) s.1.1
  exact le_trans h1 h2

theorem toricWeight_normalForm (m k : ℕ) (r : Fin 5) (q : ℕ) :
    toricWeight m (cyclicQuotientNormalFormEquiv.symm (k, r, q)).1 =
      k + sliceWeight m r + (2 + 5 * m) * q := by
  change toricWeight m (k • genX.1 + (sliceBasePoint r).1 + q • genW.1) = _
  rw [toricWeight_add, toricWeight_add, toricWeight_nsmul, toricWeight_nsmul,
    toricWeight_genX, toricWeight_sliceBasePoint, toricWeight_genW]
  ring

/-- Bounding box in $\mathbb{N} \times \mathbb{N}$ containing all semigroup elements of
`toricWeight m` equal to `ℓ`. -/
def weightBox (ℓ : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (ℓ + 1)) ×ˢ (Finset.range (5 * ℓ / 2 + 1))

private lemma mem_weightBox_of_toricWeight_eq {m ℓ : ℕ} {s : cyclicQuotientSemigroup}
    (hw : toricWeight m s.1 = ℓ) : s.1 ∈ weightBox ℓ := by
  have ha : s.1.1 ≤ ℓ := by
    rw [toricWeight_def] at hw
    omega
  have hb2 : 2 * s.1.2 ≤ 5 * ℓ := by
    have hcone : 2 * s.1.2 ≤ 5 * s.1.1 := s.2
    omega
  rw [weightBox, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  omega

/-- The finite set of semigroup elements $s \in \mathcal{S}$ with
$\mathrm{val}_{E_{1, m}}(t^s) = \ell$. -/
def weightFiber (m ℓ : ℕ) : Finset cyclicQuotientSemigroup :=
  ((weightBox ℓ).subtype (· ∈ cyclicQuotientSemigroup)).filter fun s ↦ toricWeight m s.1 = ℓ

theorem mem_weightFiber_iff (m ℓ : ℕ) (s : cyclicQuotientSemigroup) :
    s ∈ weightFiber m ℓ ↔ toricWeight m s.1 = ℓ := by
  rw [weightFiber, Finset.mem_filter, Finset.mem_subtype]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_weightBox_of_toricWeight_eq h, h⟩⟩

/-- Dimension $\dim_{\mathbb{C}} \mathcal{F}_{I, m}(\ell) / \mathcal{F}_{I, m}(\ell + 1)$,
counting monomials in $\mathcal{S}$ of weight $\ell$. -/
def weightCount (m ℓ : ℕ) : ℕ :=
  (weightFiber m ℓ).card

/-- `Unit`-indexed view of `cyclicQuotientFiltration m` for `gradedPieceDim` and
`poincareSeries`. -/
noncomputable abbrev cyclicQuotientFiltrationUnit (m : ℕ) :
    (Unit → ℕ) → Ideal (AddMonoidAlgebra ℂ cyclicQuotientSemigroup) :=
  fun γ ↦ cyclicQuotientFiltration m (γ ())

/-- $\mathbb{C}$-submodule view of $\mathcal{F}_{I, m}(\ell)$. -/
noncomputable abbrev cyclicQuotientFiltrationSubmodule (m ℓ : ℕ) :
    Submodule ℂ (AddMonoidAlgebra ℂ cyclicQuotientSemigroup) :=
  (cyclicQuotientFiltration m ℓ).restrictScalars ℂ

/-- Graded quotient $\mathcal{F}_{I, m}(\ell) / \mathcal{F}_{I, m}(\ell + 1)$ over $\mathbb{C}$. -/
abbrev CyclicQuotientGradedPiece (m ℓ : ℕ) : Type :=
  (cyclicQuotientFiltrationSubmodule m ℓ) ⧸
    ((cyclicQuotientFiltrationSubmodule m (ℓ + 1)).comap
      (cyclicQuotientFiltrationSubmodule m ℓ).subtype)

/-- $\mathbb{C}$-linear isomorphism $\mathcal{F}_{I, m}(\ell) / \mathcal{F}_{I, m}(\ell + 1)
\simeq_{\mathbb{C}} (\mathrm{weightFiber}\,m\,\ell \to \mathbb{C})$. -/
noncomputable def cyclicQuotientGradedPieceEquiv (m ℓ : ℕ) :
    CyclicQuotientGradedPiece m ℓ ≃ₗ[ℂ] (weightFiber m ℓ → ℂ) :=
  let ψ : cyclicQuotientFiltrationSubmodule m ℓ →ₗ[ℂ] (weightFiber m ℓ → ℂ) :=
    { toFun := fun f s ↦ f.1.coeff s.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : LinearMap.ker ψ =
      (cyclicQuotientFiltrationSubmodule m (ℓ + 1)).comap
        (cyclicQuotientFiltrationSubmodule m ℓ).subtype := by
    ext ⟨f, hf⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, funext_iff, ψ,
      Pi.zero_apply]
    refine ⟨fun h s hs ↦ ?_, fun h s ↦ ?_⟩
    · have hge := hf s hs
      have hne : toricWeight m s.1 ≠ ℓ := fun heq ↦
        hs (h ⟨s, (mem_weightFiber_iff m ℓ s).mpr heq⟩)
      omega
    · by_contra hc
      have hw := h s hc
      have heq := (mem_weightFiber_iff m ℓ s.1).mp s.2
      omega
  have hsurj : Function.Surjective ψ := fun c ↦ by
    let g := ∑ s : weightFiber m ℓ, c s • AddMonoidAlgebra.single s.1 (1 : ℂ)
    have hg : g ∈ cyclicQuotientFiltrationSubmodule m ℓ := Submodule.sum_mem _ fun s _ ↦
      Submodule.smul_mem _ _ ((single_mem_cyclicQuotientFiltration_iff m ℓ s.1 one_ne_zero).mpr
        (le_of_eq ((mem_weightFiber_iff m ℓ s.1).mp s.2).symm))
    refine ⟨⟨g, hg⟩, funext fun s₀ ↦ ?_⟩
    have hsum : ∀ (t : Finset (weightFiber m ℓ))
        (h : weightFiber m ℓ → AddMonoidAlgebra ℂ cyclicQuotientSemigroup),
        (∑ s ∈ t, h s).coeff s₀.1 = ∑ s ∈ t, (h s).coeff s₀.1 := by
      intro t h
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, Finset.sum_cons]
    have hval : ψ ⟨g, hg⟩ s₀ = g.coeff s₀.1 := rfl
    rw [hval, hsum, Finset.sum_eq_single s₀]
    · simp [AddMonoidAlgebra.coeff_single]
    · intro s _ hne
      have hne' : s.1 ≠ s₀.1 := fun h ↦ hne (Subtype.ext h)
      simp [AddMonoidAlgebra.coeff_single, hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  (Submodule.quotEquivOfEq _ _ hker).symm.trans (LinearMap.quotKerEquivOfSurjective ψ hsurj)

theorem finrank_cyclicQuotientGradedPiece (m ℓ : ℕ) :
    Module.finrank ℂ (CyclicQuotientGradedPiece m ℓ) = weightCount m ℓ := by
  rw [(cyclicQuotientGradedPieceEquiv m ℓ).finrank_eq, Module.finrank_pi, Fintype.card_coe,
    weightCount]

theorem gradedPieceDim_cyclicQuotientFiltration_of_neg (m : ℕ) {ℓ : ℤ} (hℓ : ℓ < 0) :
    gradedPieceDim ℂ (cyclicQuotientFiltrationUnit m) (fun _ ↦ ℓ) = 0 := by
  refine gradedPieceDim_eq_zero_of_posPart_eq ℂ (cyclicQuotientFiltrationUnit m) ?_
  ext _
  rw [posPart_apply, posPart_apply]
  omega

theorem gradedPieceDim_cyclicQuotientFiltration (m ℓ : ℕ) :
    gradedPieceDim ℂ (cyclicQuotientFiltrationUnit m) (fun _ ↦ (ℓ : ℤ)) = weightCount m ℓ := by
  change Module.finrank ℂ ((cyclicQuotientFiltrationSubmodule m ((ℓ : ℤ).toNat)) ⧸
    ((cyclicQuotientFiltrationSubmodule m (((ℓ : ℤ) + 1).toNat)).comap
      (cyclicQuotientFiltrationSubmodule m ((ℓ : ℤ).toNat)).subtype)) = weightCount m ℓ
  rw [Int.toNat_natCast, show ((ℓ : ℤ) + 1).toNat = ℓ + 1 by omega]
  exact finrank_cyclicQuotientGradedPiece m ℓ

/-- The Poincaré series $P_{\mathcal{F}_{I, m}}(t) = \sum_{\ell \ge 0}
\dim_{\mathbb{C}}(\mathcal{F}_{I, m}(\ell) / \mathcal{F}_{I, m}(\ell + 1)) t^\ell$ in
`PowerSeries ℚ` (`arXiv:2405.10898`, Example 1.1). -/
noncomputable def poincareSeriesCyclicQuotient (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun ℓ ↦
    (gradedPieceDim ℂ (cyclicQuotientFiltrationUnit m) (fun _ ↦ (ℓ : ℤ)) : ℚ)

@[simp]
theorem coeff_poincareSeriesCyclicQuotient (m ℓ : ℕ) :
    PowerSeries.coeff ℓ (poincareSeriesCyclicQuotient m) = (weightCount m ℓ : ℚ) := by
  rw [poincareSeriesCyclicQuotient, PowerSeries.coeff_mk, gradedPieceDim_cyclicQuotientFiltration]

/-- Compatibility with the general `poincareSeries` from `PoincareSeries.lean` ($|I| = 1$). -/
theorem coeff_poincareSeries_cyclicQuotientFiltration (m ℓ : ℕ) :
    ((MvPowerSeries.coeff (Finsupp.single () ℓ)
      (poincareSeries ℂ (cyclicQuotientFiltrationUnit m)) : ℤ) : ℚ) =
      PowerSeries.coeff ℓ (poincareSeriesCyclicQuotient m) := by
  rw [poincareSeries_unit_coeff, gradedPieceDim_cyclicQuotientFiltration,
    coeff_poincareSeriesCyclicQuotient]
  norm_cast

/-- Intrinsic filtration $\overline{\mathcal{G}_I}(\ell) = (x^\ell)$ on
$\mathcal{O}_{S, o} = \mathbb{C}[\mathcal{S}] / (y, z, w)$ (`arXiv:2405.10898`, Example 1.1). -/
noncomputable def cyclicQuotientFiltrationGBar (ℓ : ℕ) :
    Ideal (AddMonoidAlgebra ℂ cyclicQuotientSemigroup ⧸ weilDivisorSIdeal) :=
  Ideal.span {(Ideal.Quotient.mk weilDivisorSIdeal monX) ^ ℓ}

/-- Lifted filtration $\mathcal{G}_I(\ell)$ on $\mathbb{C}[\mathcal{S}]$. -/
noncomputable def cyclicQuotientFiltrationG (ℓ : ℕ) :
    Ideal (AddMonoidAlgebra ℂ cyclicQuotientSemigroup) :=
  (cyclicQuotientFiltrationGBar ℓ).comap (Ideal.Quotient.mk weilDivisorSIdeal)

theorem mem_cyclicQuotientFiltrationG_iff (ℓ : ℕ)
    (f : AddMonoidAlgebra ℂ cyclicQuotientSemigroup) :
    f ∈ cyclicQuotientFiltrationG ℓ ↔ ∀ k < ℓ, f.coeff (k • genX) = 0 := by
  rw [cyclicQuotientFiltrationG, Ideal.mem_comap, cyclicQuotientFiltrationGBar,
    Ideal.mem_span_singleton]
  have hdvd : (Ideal.Quotient.mk weilDivisorSIdeal monX) ^ ℓ ∣
      Ideal.Quotient.mk weilDivisorSIdeal f ↔
      Polynomial.X ^ ℓ ∣ cyclicQuotientProjPoly f := by
    rw [← cyclicQuotientQuotientEquivPoly_mk, ← cyclicQuotientQuotientEquivPoly_mk_monX]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨cyclicQuotientQuotientEquivPoly q, ?_⟩
      rw [← map_pow, ← map_mul, hq]
    · rintro ⟨q, hq⟩
      refine ⟨cyclicQuotientQuotientEquivPoly.symm q, ?_⟩
      apply cyclicQuotientQuotientEquivPoly.injective
      rw [map_mul, map_pow, cyclicQuotientQuotientEquivPoly.apply_symm_apply, hq]
  rw [hdvd, Polynomial.X_pow_dvd_iff]
  simp only [coeff_cyclicQuotientProjPoly]

theorem cyclicQuotientFiltration_le_G (m ℓ : ℕ) :
    cyclicQuotientFiltration m ℓ ≤ cyclicQuotientFiltrationG ℓ := by
  intro f hf
  rw [mem_cyclicQuotientFiltrationG_iff]
  intro k hk
  by_contra hc
  have h := hf (k • genX) hc
  change ℓ ≤ toricWeight m (k • genX.1) at h
  rw [toricWeight_nsmul, toricWeight_genX, mul_one] at h
  omega

theorem cyclicQuotientFiltration_eq_G {m ℓ : ℕ} (hm : ℓ ≤ m) :
    cyclicQuotientFiltration m ℓ = cyclicQuotientFiltrationG ℓ := by
  refine le_antisymm (cyclicQuotientFiltration_le_G m ℓ) fun f hf s hs ↦ ?_
  rw [mem_cyclicQuotientFiltrationG_iff] at hf
  by_cases hs2 : s.1.2 = 0
  · have hseq : s = s.1.1 • genX := by ext <;> simp [genX_fst, genX_snd, hs2]
    have hge : ℓ ≤ s.1.1 := by by_contra hlt; exact hs (hseq ▸ hf s.1.1 (by omega))
    rw [toricWeight_def, hs2, mul_zero, add_zero]
    exact hge
  · have h1 : 1 ≤ s.1.2 := Nat.pos_of_ne_zero hs2
    calc ℓ ≤ m := hm
      _ ≤ m * s.1.2 := Nat.le_mul_of_pos_right m h1
      _ ≤ s.1.1 + m * s.1.2 := Nat.le_add_left _ _

theorem gradedPieceDim_cyclicQuotientFiltrationGBar (ℓ : ℕ) :
    gradedPieceDim ℂ (fun γ : Unit → ℕ ↦ cyclicQuotientFiltrationGBar (γ ()))
      (fun _ ↦ (ℓ : ℤ)) = 1 := by
  change Module.finrank ℂ
    (((cyclicQuotientFiltrationGBar ℓ).restrictScalars ℂ) ⧸
      (((cyclicQuotientFiltrationGBar (ℓ + 1)).restrictScalars ℂ).comap
        ((cyclicQuotientFiltrationGBar ℓ).restrictScalars ℂ).subtype)) = 1
  let e : (((cyclicQuotientFiltrationGBar ℓ).restrictScalars ℂ) ⧸
      (((cyclicQuotientFiltrationGBar (ℓ + 1)).restrictScalars ℂ).comap
        ((cyclicQuotientFiltrationGBar ℓ).restrictScalars ℂ).subtype)) ≃ₗ[ℂ] ℂ :=
    let φ : ((cyclicQuotientFiltrationGBar ℓ).restrictScalars ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun x ↦ (cyclicQuotientQuotientEquivPoly x.1).coeff ℓ
        map_add' := fun x y ↦ by simp [map_add]
        map_smul' := fun c x ↦ by simp [map_smul] }
    have hker : LinearMap.ker φ =
        ((cyclicQuotientFiltrationGBar (ℓ + 1)).restrictScalars ℂ).comap
          ((cyclicQuotientFiltrationGBar ℓ).restrictScalars ℂ).subtype := by
      ext ⟨x, hx⟩
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hfG : f ∈ cyclicQuotientFiltrationG ℓ := hx
      rw [mem_cyclicQuotientFiltrationG_iff] at hfG
      simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
        Submodule.restrictScalars_mem, φ, LinearMap.coe_mk, AddHom.coe_mk,
        cyclicQuotientQuotientEquivPoly_mk, coeff_cyclicQuotientProjPoly]
      change f.coeff (ℓ • genX) = 0 ↔ f ∈ cyclicQuotientFiltrationG (ℓ + 1)
      rw [mem_cyclicQuotientFiltrationG_iff]
      refine ⟨fun h0 k hk ↦ ?_, fun h ↦ h ℓ (Nat.lt_succ_self ℓ)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
      · exact hfG k h
      · exact h0
    have hsurj : Function.Surjective φ := fun c ↦ by
      refine ⟨⟨Ideal.Quotient.mk weilDivisorSIdeal (AddMonoidAlgebra.single (ℓ • genX) c), ?_⟩,
        ?_⟩
      · change AddMonoidAlgebra.single (ℓ • genX) c ∈ cyclicQuotientFiltrationG ℓ
        rw [mem_cyclicQuotientFiltrationG_iff]
        intro k hk
        simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        exact ite_eq_right_iff.mpr fun h ↦ by
          have := congrArg (fun s : cyclicQuotientSemigroup ↦ s.1.1) h
          simp [genX_fst] at this; omega
      · simp [φ, coeff_cyclicQuotientProjPoly]
    (Submodule.quotEquivOfEq _ _ hker).symm.trans (LinearMap.quotKerEquivOfSurjective φ hsurj)
  rw [e.finrank_eq, Module.finrank_self]

/-- Limit Poincaré series $P_{\overline{\mathcal{G}_I}}(t) = (1 - t)^{-1}$ of $(S, o)$
(`arXiv:2405.10898`, Example 1.1, line 879). -/
noncomputable def poincareSeriesCyclicQuotientLimit : PowerSeries ℚ :=
  PowerSeries.mk fun ℓ ↦
    (gradedPieceDim ℂ (fun γ : Unit → ℕ ↦ cyclicQuotientFiltrationGBar (γ ()))
      (fun _ ↦ (ℓ : ℤ)) : ℚ)

theorem poincareSeriesCyclicQuotientLimit_eq_inv_one_sub_X :
    poincareSeriesCyclicQuotientLimit = (1 - PowerSeries.X)⁻¹ := by
  symm
  rw [PowerSeries.inv_eq_iff_mul_eq_one]
  · ext n
    have hpow1 : (PowerSeries.X : PowerSeries ℚ) = PowerSeries.X ^ 1 := (pow_one _).symm
    rw [mul_comm, sub_mul, one_mul, map_sub, hpow1, PowerSeries.coeff_X_pow_mul',
      poincareSeriesCyclicQuotientLimit, PowerSeries.coeff_mk,
      gradedPieceDim_cyclicQuotientFiltrationGBar, PowerSeries.coeff_one]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hge1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      simp [hn0, hge1, PowerSeries.coeff_mk, gradedPieceDim_cyclicQuotientFiltrationGBar]
  · simp


/-- Helper geometric series $\sum_{q \ge 0} t^{d q}$ in `PowerSeries ℚ` for $d \ge 1$. -/
private noncomputable def strideGeomSeries (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun ℓ ↦ if d ∣ ℓ then 1 else 0

private lemma one_sub_X_pow_mul_strideGeomSeries {d : ℕ} (hd : 0 < d) :
    (1 - PowerSeries.X ^ d) * strideGeomSeries d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  simp only [strideGeomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn0 : n = 0
  · subst hn0
    have hlt : ¬ d ≤ 0 := Nat.not_le_of_gt hd
    simp [hlt]
  · simp only [hn0, ↓reduceIte]
    by_cases hle : d ≤ n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, sub_eq_zero]
      have hdvd : d ∣ n ↔ d ∣ n - d := by
        constructor
        · rintro ⟨c, rfl⟩
          cases c with
          | zero => simp at hn0
          | succ c =>
            refine ⟨c, ?_⟩
            rw [mul_add, mul_one, Nat.add_sub_cancel]
        · rintro ⟨c, hc⟩
          refine ⟨c + 1, ?_⟩
          rw [mul_add, mul_one, add_comm]
          omega
      by_cases h : d ∣ n
      · simp [h, hdvd.mp h]
      · simp [h, mt hdvd.mpr h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, sub_zero, ite_eq_right_iff]
      intro hdvd
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd) hle

private lemma weightCount_eq_sum_slices (m ℓ : ℕ) :
    (weightCount m ℓ : ℚ) =
      ∑ r : Fin 5, ∑ a ∈ Finset.range (ℓ + 1),
        if sliceWeight m r + a ≤ ℓ ∧ (2 + 5 * m) ∣ a then (1 : ℚ) else 0 := by
  have hcard : weightCount m ℓ =
      ∑ r : Fin 5, ((Finset.range (ℓ + 1)).filter fun a ↦
        sliceWeight m r + a ≤ ℓ ∧ (2 + 5 * m) ∣ a).card := by
    rw [weightCount]
    set S_rhs := Finset.univ.sigma fun r : Fin 5 ↦
      (Finset.range (ℓ + 1)).filter fun a ↦ sliceWeight m r + a ≤ ℓ ∧ (2 + 5 * m) ∣ a
    have hcard_rhs : S_rhs.card =
        ∑ r : Fin 5, ((Finset.range (ℓ + 1)).filter fun a ↦
          sliceWeight m r + a ≤ ℓ ∧ (2 + 5 * m) ∣ a).card :=
      Finset.card_sigma _ _
    rw [← hcard_rhs]
    refine Finset.card_bij (fun s _ ↦
        (⟨(cyclicQuotientNormalFormEquiv s).2.1,
          (2 + 5 * m) * (cyclicQuotientNormalFormEquiv s).2.2⟩ : (_ : Fin 5) × ℕ)) ?_ ?_ ?_
    · intro s hs
      rw [mem_weightFiber_iff] at hs
      have hw : (cyclicQuotientNormalFormEquiv s).1 +
          sliceWeight m (cyclicQuotientNormalFormEquiv s).2.1 +
          (2 + 5 * m) * (cyclicQuotientNormalFormEquiv s).2.2 = ℓ := by
        rw [← toricWeight_normalForm, cyclicQuotientNormalFormEquiv.symm_apply_apply, hs]
      rw [Finset.mem_sigma]
      dsimp only
      refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩⟩
      · omega
      · exact ⟨(cyclicQuotientNormalFormEquiv s).2.2, rfl⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [mem_weightFiber_iff] at hs₁ hs₂
      have h1 : (cyclicQuotientNormalFormEquiv s₁).2.1 =
          (cyclicQuotientNormalFormEquiv s₂).2.1 :=
        congrArg Sigma.fst heq
      have h2 : (2 + 5 * m) * (cyclicQuotientNormalFormEquiv s₁).2.2 =
          (2 + 5 * m) * (cyclicQuotientNormalFormEquiv s₂).2.2 :=
        eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have hw1 : (cyclicQuotientNormalFormEquiv s₁).1 +
          sliceWeight m (cyclicQuotientNormalFormEquiv s₁).2.1 +
          (2 + 5 * m) * (cyclicQuotientNormalFormEquiv s₁).2.2 = ℓ := by
        rw [← toricWeight_normalForm, cyclicQuotientNormalFormEquiv.symm_apply_apply, hs₁]
      have hw2 : (cyclicQuotientNormalFormEquiv s₂).1 +
          sliceWeight m (cyclicQuotientNormalFormEquiv s₂).2.1 +
          (2 + 5 * m) * (cyclicQuotientNormalFormEquiv s₂).2.2 = ℓ := by
        rw [← toricWeight_normalForm, cyclicQuotientNormalFormEquiv.symm_apply_apply, hs₂]
      have hsw : sliceWeight m (cyclicQuotientNormalFormEquiv s₁).2.1 =
          sliceWeight m (cyclicQuotientNormalFormEquiv s₂).2.1 :=
        congrArg (sliceWeight m) h1
      have hq : (cyclicQuotientNormalFormEquiv s₁).2.2 =
          (cyclicQuotientNormalFormEquiv s₂).2.2 :=
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 + 5 * m) h2
      have hk : (cyclicQuotientNormalFormEquiv s₁).1 =
          (cyclicQuotientNormalFormEquiv s₂).1 := by
        omega
      apply cyclicQuotientNormalFormEquiv.injective
      ext
      · exact hk
      · exact Fin.ext_iff.mp h1
      · exact hq
    · rintro ⟨r, a⟩ ha
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at ha
      obtain ⟨_, _, hsum, q, rfl⟩ := ha
      refine ⟨cyclicQuotientNormalFormEquiv.symm
        (ℓ - sliceWeight m r - (2 + 5 * m) * q, r, q), ?_, ?_⟩
      · rw [mem_weightFiber_iff, toricWeight_normalForm]
        dsimp only at hsum
        omega
      · ext
        · dsimp only
          rw [cyclicQuotientNormalFormEquiv.apply_symm_apply]
        · refine heq_of_eq ?_
          dsimp only
          rw [cyclicQuotientNormalFormEquiv.apply_symm_apply]
  rw [hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp

/-- **Exact rational generating-function identity for $P_{\mathcal{F}_{I, m}}(t)$**
(`arXiv:2405.10898`, Example 1.1):
$$(1 - t)(1 - t^{2 + 5m}) P_{\mathcal{F}_{I, m}}(t) =
  1 + t^{1 + m} + t^{1 + 2m} + t^{2 + 3m} + t^{2 + 4m}.$$ -/
theorem mul_poincareSeriesCyclicQuotient (m : ℕ) :
    (1 - PowerSeries.X) * (1 - PowerSeries.X ^ (2 + 5 * m)) * poincareSeriesCyclicQuotient m =
      1 + PowerSeries.X ^ (1 + m) + PowerSeries.X ^ (1 + 2 * m) +
        PowerSeries.X ^ (2 + 3 * m) + PowerSeries.X ^ (2 + 4 * m) := by
  set G₁ : PowerSeries ℚ := strideGeomSeries 1
  set G₂ : PowerSeries ℚ := strideGeomSeries (2 + 5 * m)
  set N : PowerSeries ℚ :=
    1 + PowerSeries.X ^ (1 + m) + PowerSeries.X ^ (1 + 2 * m) +
      PowerSeries.X ^ (2 + 3 * m) + PowerSeries.X ^ (2 + 4 * m)
  have hP : poincareSeriesCyclicQuotient m = G₂ * (N * G₁) := by
    ext ℓ
    rw [coeff_poincareSeriesCyclicQuotient, weightCount_eq_sum_slices,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hG₁_coeff : ∀ j, PowerSeries.coeff j G₁ = 1 := fun j ↦ by
      simp [G₁, strideGeomSeries]
    have hN_coeff : ∀ j, PowerSeries.coeff j N =
        ∑ r : Fin 5, if j = sliceWeight m r then (1 : ℚ) else 0 := by
      intro j
      simp only [N, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
      rw [Fin.sum_univ_five]
      simp only [sliceWeight_zero, sliceWeight_one, sliceWeight_two, sliceWeight_three,
        sliceWeight_four]
    calc
      ∑ r : Fin 5, ∑ a ∈ Finset.range (ℓ + 1),
          (if sliceWeight m r + a ≤ ℓ ∧ 2 + 5 * m ∣ a then (1 : ℚ) else 0)
        = ∑ a ∈ Finset.range (ℓ + 1), ∑ r : Fin 5,
            (if sliceWeight m r + a ≤ ℓ ∧ 2 + 5 * m ∣ a then (1 : ℚ) else 0) :=
          Finset.sum_comm
      _ = ∑ a ∈ Finset.range (ℓ + 1),
            (if 2 + 5 * m ∣ a then (1 : ℚ) else 0) *
              (∑ r : Fin 5, if sliceWeight m r ≤ ℓ - a then (1 : ℚ) else 0) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ha_le : a ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hdvd : 2 + 5 * m ∣ a
          · by_cases hsw : sliceWeight m r ≤ ℓ - a
            · have hsum : sliceWeight m r + a ≤ ℓ := by omega
              simp [hdvd, hsw, hsum]
            · have hsum : ¬ (sliceWeight m r + a ≤ ℓ) := by omega
              simp [hdvd, hsw, hsum]
          · simp [hdvd]
      _ = ∑ a ∈ Finset.range (ℓ + 1),
            PowerSeries.coeff a G₂ * PowerSeries.coeff (ℓ - a) (N * G₁) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hG₂a : PowerSeries.coeff a G₂ = if 2 + 5 * m ∣ a then (1 : ℚ) else 0 := by
            simp [G₂, strideGeomSeries]
          rw [hG₂a]
          congr 1
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          simp only [hG₁_coeff, mul_one]
          have hsum_N : ∑ j ∈ Finset.range (ℓ - a + 1), PowerSeries.coeff j N =
              ∑ r : Fin 5, if sliceWeight m r ≤ ℓ - a then (1 : ℚ) else 0 := by
            simp only [hN_coeff]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            by_cases hle : sliceWeight m r ≤ ℓ - a
            · rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦
                absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) h,
                ite_eq_left_iff.mpr fun h ↦ absurd hle h]
            · rw [Finset.sum_ite_eq', ite_eq_right_iff.mpr fun h ↦
                absurd (Finset.mem_range.mp h) (Nat.not_lt_of_ge (by omega)),
                ite_eq_right_iff.mpr fun h ↦ absurd h hle]
          exact hsum_N.symm
  have h1 : (1 - PowerSeries.X) * G₁ = 1 := by
    simpa [G₁] using one_sub_X_pow_mul_strideGeomSeries (d := 1) Nat.one_pos
  have h2 : (1 - PowerSeries.X ^ (2 + 5 * m)) * G₂ = 1 :=
    one_sub_X_pow_mul_strideGeomSeries (d := 2 + 5 * m) (by omega)
  calc
    (1 - PowerSeries.X) * (1 - PowerSeries.X ^ (2 + 5 * m)) * poincareSeriesCyclicQuotient m
      = ((1 - PowerSeries.X) * G₁) * ((1 - PowerSeries.X ^ (2 + 5 * m)) * G₂) * N := by
          rw [hP]
          ring
    _ = N := by rw [h1, h2, one_mul, one_mul]

/-- **Coefficientwise stabilization of $P_{\mathcal{F}_{I, m}}(t)$**: for every
$\ell \in \mathbb{N}$ and every $m \ge \ell + 1$, the $\ell$-th coefficient of
$P_{\mathcal{F}_{I, m}}(t)$ equals $1$ (`arXiv:2405.10898`, Example 1.1). -/
theorem poincareSeriesCyclicQuotient_coeff_eventually_one (ℓ m : ℕ) (hm : ℓ + 1 ≤ m) :
    PowerSeries.coeff ℓ (poincareSeriesCyclicQuotient m) = 1 := by
  rw [coeff_poincareSeriesCyclicQuotient]
  have hcard1 : weightCount m ℓ = 1 := by
    rw [weightCount, Finset.card_eq_one]
    refine ⟨ℓ • genX, ?_⟩
    ext s
    rw [mem_weightFiber_iff, Finset.mem_singleton]
    constructor
    · intro hw
      have hb0 : s.1.2 = 0 := by
        by_contra hb
        have hb1 : 1 ≤ s.1.2 := Nat.one_le_iff_ne_zero.mpr hb
        rw [toricWeight_def] at hw
        have hmul : m ≤ m * s.1.2 := Nat.le_mul_of_pos_right m hb1
        omega
      have ha : s.1.1 = ℓ := by
        rw [toricWeight_def, hb0, mul_zero, add_zero] at hw
        exact hw
      ext
      · change s.1.1 = ℓ * 1
        omega
      · change s.1.2 = ℓ * 0
        omega
    · rintro rfl
      change toricWeight m (ℓ • genX.1) = ℓ
      rw [toricWeight_nsmul, toricWeight_genX, mul_one]
  rw [hcard1, Nat.cast_one]

/-- In `PowerSeries ℚ`, every coefficient $\ell$ of $P_{\mathcal{F}_{I, m}}(t)$ agrees with
$(1 - t)^{-1}$ for all $m \ge \ell + 1$. -/
theorem poincareSeriesCyclicQuotient_coeff_eq_inv_one_sub_X (ℓ m : ℕ) (hm : ℓ + 1 ≤ m) :
    PowerSeries.coeff ℓ (poincareSeriesCyclicQuotient m) =
      PowerSeries.coeff ℓ ((1 - PowerSeries.X)⁻¹ : PowerSeries ℚ) := by
  rw [poincareSeriesCyclicQuotient_coeff_eventually_one ℓ m hm]
  have hinv : ((1 - PowerSeries.X)⁻¹ : PowerSeries ℚ) = PowerSeries.mk fun _ ↦ 1 := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one]
    · ext n
      have hpow1 : (PowerSeries.X : PowerSeries ℚ) = PowerSeries.X ^ 1 := (pow_one _).symm
      rw [mul_comm, sub_mul, one_mul, map_sub, hpow1, PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_mk, PowerSeries.coeff_one]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hge1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        simp [hn0, hge1, PowerSeries.coeff_mk]
    · simp
  rw [hinv, PowerSeries.coeff_mk]

theorem poincareSeriesCyclicQuotient_coeff_eq_limit (ℓ m : ℕ) (hm : ℓ + 1 ≤ m) :
    PowerSeries.coeff ℓ (poincareSeriesCyclicQuotient m) =
      PowerSeries.coeff ℓ poincareSeriesCyclicQuotientLimit := by
  rw [poincareSeriesCyclicQuotientLimit_eq_inv_one_sub_X]
  exact poincareSeriesCyclicQuotient_coeff_eq_inv_one_sub_X ℓ m hm

/-! ### 4.1.4 Two-Variable Topological Poincaré Series $Z_o(t, s)$ -/

/-- Support predicate for the fractional-exponent expansion
$$Z_o(t, s) = \frac{1}{(1 - t^{(2 + 5m)/5} s^{1/5})(1 - t^{1/5} s^{3/5})}
  = \sum_{p, q \ge 0} u^{(2 + 5m)p + q} v^{p + 3q}$$
in $u = t^{1/5}$ (`MvPowerSeries.X 0`) and $v = s^{1/5}$ (`MvPowerSeries.X 1`). -/
def isTopologicalExponent (m : ℕ) (e : Fin 2 →₀ ℕ) : Prop :=
  ∃ p q : ℕ, (2 + 5 * m) * p + q = e 0 ∧ p + 3 * q = e 1

theorem isTopologicalExponent_unique {m : ℕ} {e : Fin 2 →₀ ℕ} {p₁ q₁ p₂ q₂ : ℕ}
    (h1a : (2 + 5 * m) * p₁ + q₁ = e 0) (h1b : p₁ + 3 * q₁ = e 1)
    (h2a : (2 + 5 * m) * p₂ + q₂ = e 0) (h2b : p₂ + 3 * q₂ = e 1) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have h1aZ : ((2 + 5 * (m : ℤ)) * p₁ + q₁) = e 0 := by exact_mod_cast h1a
  have h1bZ : ((p₁ : ℤ) + 3 * q₁) = e 1 := by exact_mod_cast h1b
  have h2aZ : ((2 + 5 * (m : ℤ)) * p₂ + q₂) = e 0 := by exact_mod_cast h2a
  have h2bZ : ((p₂ : ℤ) + 3 * q₂) = e 1 := by exact_mod_cast h2b
  have hpZ : (5 + 15 * (m : ℤ)) * (p₁ - p₂) = 0 := by linarith
  have hpos : (5 + 15 * (m : ℤ)) ≠ 0 := by positivity
  have hp_eq : p₁ = p₂ := by
    have : (p₁ : ℤ) - p₂ = 0 := (mul_eq_zero.mp hpZ).resolve_left hpos
    omega
  exact ⟨hp_eq, by subst hp_eq; omega⟩

/-- The two-variable topological Poincaré series $Z_o(t, s)$ in fractional variables
$u = t^{1/5}$ (`MvPowerSeries.X 0`) and $v = s^{1/5}$ (`MvPowerSeries.X 1`)
(`arXiv:2405.10898`, Example 1.1). -/
noncomputable def topologicalSeriesFractional (m : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun e ↦ by classical exact if isTopologicalExponent m e then 1 else 0

theorem coeff_topologicalSeriesFractional (m : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (topologicalSeriesFractional m) =
      by classical exact if isTopologicalExponent m e then 1 else 0 :=
  MvPowerSeries.coeff_apply (topologicalSeriesFractional m) e

private noncomputable def expFactor1 (m : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (2 + 5 * m) + Finsupp.single 1 1

private noncomputable def expFactor2 : Fin 2 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 3

private lemma monomial_expFactor1 (m : ℕ) :
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ (2 + 5 * m) * MvPowerSeries.X 1 =
      MvPowerSeries.monomial (expFactor1 m) 1 := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial,
    one_mul, expFactor1]

private lemma monomial_expFactor2 :
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) * (MvPowerSeries.X 1) ^ 3 =
      MvPowerSeries.monomial expFactor2 1 := by
  rw [MvPowerSeries.X_def, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
    one_mul, expFactor2]

private lemma expFactor1_zero (m : ℕ) : expFactor1 m 0 = 2 + 5 * m := by
  simp [expFactor1]

private lemma expFactor1_one (m : ℕ) : expFactor1 m 1 = 1 := by
  simp [expFactor1]

private lemma expFactor2_zero : expFactor2 0 = 1 := by
  simp [expFactor2]

private lemma expFactor2_one : expFactor2 1 = 3 := by
  simp [expFactor2]

/-- **Rational expansion of the two-variable topological Poincaré series $Z_o(t, s)$**
in $u = t^{1/5}, v = s^{1/5}$ (`arXiv:2405.10898`, Example 1.1):
$$(1 - u^{2 + 5m} v)(1 - u v^3) Z_o = 1.$$ -/
theorem mul_topologicalSeriesFractional (m : ℕ) :
    (1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ (2 + 5 * m) * MvPowerSeries.X 1) *
      (1 - MvPowerSeries.X 0 * (MvPowerSeries.X 1) ^ 3) * topologicalSeriesFractional m = 1 := by
  classical
  rw [monomial_expFactor1, monomial_expFactor2]
  let target1 : MvPowerSeries (Fin 2) ℚ :=
    fun e ↦ if 3 * e 0 = e 1 then 1 else 0
  have hstep1 : (1 - MvPowerSeries.monomial (expFactor1 m) 1) * topologicalSeriesFractional m =
      target1 := by
    apply MvPowerSeries.ext
    intro e
    rw [sub_mul, one_mul, map_sub, MvPowerSeries.coeff_monomial_mul,
      coeff_topologicalSeriesFractional, coeff_topologicalSeriesFractional, one_mul]
    change (if isTopologicalExponent m e then 1 else 0) -
      (if expFactor1 m ≤ e then if isTopologicalExponent m (e - expFactor1 m) then 1 else 0
        else 0) = target1 e
    have hsplit : isTopologicalExponent m e ↔
        (expFactor1 m ≤ e ∧ isTopologicalExponent m (e - expFactor1 m)) ∨
          (3 * e 0 = e 1) := by
      constructor
      · rintro ⟨p, q, h0, h1⟩
        cases p with
        | zero =>
          right
          simp only [mul_zero, zero_add] at h0 h1
          omega
        | succ p' =>
          left
          rw [mul_add, mul_one] at h0
          have hle : expFactor1 m ≤ e := by
            intro i
            fin_cases i
            · change expFactor1 m 0 ≤ e 0
              rw [expFactor1_zero]
              omega
            · change expFactor1 m 1 ≤ e 1
              rw [expFactor1_one]
              omega
          refine ⟨hle, p', q, ?_, ?_⟩
          · rw [Finsupp.tsub_apply, expFactor1_zero]
            omega
          · rw [Finsupp.tsub_apply, expFactor1_one]
            omega
      · rintro (⟨hle, p', q, h0, h1⟩ | hq)
        · refine ⟨p' + 1, q, ?_, ?_⟩
          · have hle0 : expFactor1 m 0 ≤ e 0 := hle 0
            rw [Finsupp.tsub_apply, expFactor1_zero] at h0
            rw [expFactor1_zero] at hle0
            rw [mul_add, mul_one]
            omega
          · have hle1 : expFactor1 m 1 ≤ e 1 := hle 1
            rw [Finsupp.tsub_apply, expFactor1_one] at h1
            rw [expFactor1_one] at hle1
            omega
        · exact ⟨0, e 0, by ring, by omega⟩
    have hdisj : ¬ ((expFactor1 m ≤ e ∧ isTopologicalExponent m (e - expFactor1 m)) ∧
        (3 * e 0 = e 1)) := by
      rintro ⟨⟨hle, p', q', h0', h1'⟩, hq⟩
      have heq := isTopologicalExponent_unique (m := m) (e := e)
        (p₁ := p' + 1) (q₁ := q') (p₂ := 0) (q₂ := e 0)
        (by
          have hle0 : expFactor1 m 0 ≤ e 0 := hle 0
          rw [Finsupp.tsub_apply, expFactor1_zero] at h0'
          rw [expFactor1_zero] at hle0
          rw [← Nat.sub_add_cancel hle0, ← h0']
          ring)
        (by
          have hle1 : expFactor1 m 1 ≤ e 1 := hle 1
          rw [Finsupp.tsub_apply, expFactor1_one] at h1'
          rw [expFactor1_one] at hle1
          omega)
        (by ring)
        (by omega)
      exact Nat.succ_ne_zero p' heq.1
    dsimp only [target1]
    by_cases hA : expFactor1 m ≤ e ∧ isTopologicalExponent m (e - expFactor1 m)
    · have hE : isTopologicalExponent m e := hsplit.mpr (Or.inl hA)
      have hQ : ¬ (3 * e 0 = e 1) := fun hQ ↦ hdisj ⟨hA, hQ⟩
      simp [hE, hA.1, hA.2, hQ]
    · by_cases hQ : 3 * e 0 = e 1
      · have hE : isTopologicalExponent m e := hsplit.mpr (Or.inr hQ)
        by_cases hle : expFactor1 m ≤ e
        · have hnot : ¬ isTopologicalExponent m (e - expFactor1 m) := fun h ↦ hA ⟨hle, h⟩
          simp [hE, hle, hnot, hQ]
        · simp [hE, hle, hQ]
      · have hE : ¬ isTopologicalExponent m e := fun hE ↦
          (hsplit.mp hE).elim hA hQ
        by_cases hle : expFactor1 m ≤ e
        · have hnot : ¬ isTopologicalExponent m (e - expFactor1 m) := fun h ↦ hA ⟨hle, h⟩
          simp [hE, hle, hnot, hQ]
        · simp [hE, hle, hQ]
  have hcomm : (1 - MvPowerSeries.monomial (expFactor1 m) 1) *
      (1 - MvPowerSeries.monomial expFactor2 1) * topologicalSeriesFractional m =
      (1 - MvPowerSeries.monomial expFactor2 1) *
        ((1 - MvPowerSeries.monomial (expFactor1 m) 1) * topologicalSeriesFractional m) := by
    ring
  rw [hcomm, hstep1]
  apply MvPowerSeries.ext
  intro e
  rw [sub_mul, one_mul, map_sub, MvPowerSeries.coeff_monomial_mul,
    MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_one, one_mul]
  dsimp only [target1]
  by_cases he0 : e = 0
  · subst he0
    have hnot : ¬ expFactor2 ≤ (0 : Fin 2 →₀ ℕ) := by
      intro hle
      have h0 : expFactor2 0 ≤ (0 : Fin 2 →₀ ℕ) 0 := hle 0
      rw [expFactor2_zero] at h0
      simp at h0
    simp [hnot]
  · simp only [he0, ↓reduceIte]
    by_cases hQ : 3 * e 0 = e 1
    · have h0_pos : 0 < e 0 := by
        by_contra h0
        apply he0
        ext i
        fin_cases i <;> simp <;> omega
      have hle : expFactor2 ≤ e := by
        intro i
        fin_cases i
        · change expFactor2 0 ≤ e 0
          rw [expFactor2_zero]
          omega
        · change expFactor2 1 ≤ e 1
          rw [expFactor2_one]
          omega
      have hsub : 3 * (e 0 - expFactor2 0) = e 1 - expFactor2 1 := by
        rw [expFactor2_zero, expFactor2_one]
        omega
      simp [hQ, hle, hsub]
    · by_cases hle : expFactor2 ≤ e
      · have hsub : ¬ (3 * (e 0 - expFactor2 0) = e 1 - expFactor2 1) := by
          have hle0 : expFactor2 0 ≤ e 0 := hle 0
          have hle1 : expFactor2 1 ≤ e 1 := hle 1
          rw [expFactor2_zero] at hle0
          rw [expFactor2_one] at hle1
          rw [expFactor2_zero, expFactor2_one]
          omega
        simp [hQ, hle, hsub]
      · simp [hQ, hle]

/-- Cleared-denominator polynomial identity corresponding to the second line of the displayed
formula for $Z_o(t, s)$ (`arXiv:2405.10898`, Example 1.1):
$$(1 - (u^{2+5m} v)^5)(1 - (u v^3)^5) Z_o =
  \Big(\sum_{i=0}^4 (u^{2+5m} v)^i\Big)\Big(\sum_{j=0}^4 (u v^3)^j\Big).$$ -/
theorem mul_topologicalSeriesFractional_cleared (m : ℕ) :
    (1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ (5 * (2 + 5 * m)) *
        (MvPowerSeries.X 1) ^ 5) *
      (1 - (MvPowerSeries.X 0) ^ 5 * (MvPowerSeries.X 1) ^ 15) *
      topologicalSeriesFractional m =
    (∑ i ∈ Finset.range 5,
        ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ (2 + 5 * m) * MvPowerSeries.X 1) ^ i) *
      (∑ j ∈ Finset.range 5, (MvPowerSeries.X 0 * (MvPowerSeries.X 1) ^ 3) ^ j) := by
  set α : MvPowerSeries (Fin 2) ℚ :=
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ (2 + 5 * m) * MvPowerSeries.X 1
  set β : MvPowerSeries (Fin 2) ℚ :=
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) * (MvPowerSeries.X 1) ^ 3
  have hα5 : α ^ 5 =
      (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ (5 * (2 + 5 * m)) *
        (MvPowerSeries.X 1) ^ 5 := by
    simp only [α, mul_pow, ← pow_mul, mul_comm (2 + 5 * m) 5]
  have hβ5 : β ^ 5 =
      (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ 5 * (MvPowerSeries.X 1) ^ 15 := by
    simp only [β, mul_pow, ← pow_mul]
  have hg1 : (1 - α) * (∑ i ∈ Finset.range 5, α ^ i) = 1 - α ^ 5 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  have hg2 : (1 - β) * (∑ j ∈ Finset.range 5, β ^ j) = 1 - β ^ 5 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  rw [← hα5, ← hβ5, ← hg1, ← hg2]
  calc
    (1 - α) * (∑ i ∈ Finset.range 5, α ^ i) * ((1 - β) * (∑ j ∈ Finset.range 5, β ^ j)) *
        topologicalSeriesFractional m
      = ((1 - α) * (1 - β) * topologicalSeriesFractional m) *
          ((∑ i ∈ Finset.range 5, α ^ i) * (∑ j ∈ Finset.range 5, β ^ j)) := by ring
    _ = 1 * ((∑ i ∈ Finset.range 5, α ^ i) * (∑ j ∈ Finset.range 5, β ^ j)) := by
          rw [mul_topologicalSeriesFractional]
    _ = (∑ i ∈ Finset.range 5, α ^ i) * (∑ j ∈ Finset.range 5, β ^ j) := one_mul _

/-- Step 1 of the topological-to-analytic specialization (`arXiv:2405.10898`, Example 1.1):
extracting the subseries $Z(t, s)$ of monomials $t^{A/5} s^{B/5}$ with integral exponents
($5 \mid A$ and $5 \mid B$), written in integral variables $t = u^5$ and $s = v^5$. -/
noncomputable def integralExponentSubseries (Z : MvPowerSeries (Fin 2) ℚ) :
    MvPowerSeries (Fin 2) ℚ :=
  fun e ↦ MvPowerSeries.coeff (Finsupp.single 0 (5 * e 0) + Finsupp.single 1 (5 * e 1)) Z

/-- The integral-exponent subseries $Z(t, s)$ of $Z_o(t, s)$. -/
noncomputable def topologicalSeriesIntegral (m : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  integralExponentSubseries (topologicalSeriesFractional m)

/-- Characterization of the integral-exponent condition `isTopologicalExponent m (5 * ℓ, 5 * j)`
in terms of lattice points in `cyclicQuotientSemigroup`: a pair `(p, q)` satisfies
`(2 + 5 * m) * p + q = 5 * ℓ` and `p + 3 * q = 5 * j` if and only if
`s = ⟨(a, p), ...⟩ ∈ cyclicQuotientSemigroup` has `toricWeight m s.1 = ℓ` and
`j = 3 * a - p`. -/
theorem isTopologicalExponent_five_mul_iff (m ℓ j : ℕ) :
    isTopologicalExponent m (Finsupp.single 0 (5 * ℓ) + Finsupp.single 1 (5 * j)) ↔
      ∃ s : cyclicQuotientSemigroup, toricWeight m s.1 = ℓ ∧ 3 * s.1.1 - s.1.2 = j := by
  have he0 : (Finsupp.single 0 (5 * ℓ) + Finsupp.single 1 (5 * j) : Fin 2 →₀ ℕ) 0 = 5 * ℓ := by
    simp
  have he1 : (Finsupp.single 0 (5 * ℓ) + Finsupp.single 1 (5 * j) : Fin 2 →₀ ℕ) 1 = 5 * j := by
    simp
  rw [isTopologicalExponent, he0, he1]
  constructor
  · rintro ⟨p, q, h0, h1⟩
    have h0Z : (2 + 5 * (m : ℤ)) * p + q = 5 * ℓ := by exact_mod_cast h0
    have h1Z : (p : ℤ) + 3 * q = 5 * j := by exact_mod_cast h1
    have hdiv5 : 5 ∣ 2 * p + q := by
      have h5Z : (2 * (p : ℤ) + q) = 5 * ((ℓ : ℤ) - m * p) := by linarith
      have hge : 0 ≤ (ℓ : ℤ) - m * p := by linarith
      refine ⟨((ℓ : ℤ) - m * p).toNat, ?_⟩
      have hnat : ((ℓ : ℤ) - m * p).toNat = (ℓ : ℤ) - m * p := Int.toNat_of_nonneg hge
      omega
    set a := (2 * p + q) / 5
    have ha5 : 5 * a = 2 * p + q := Nat.mul_div_cancel' hdiv5
    have hcone : 2 * p ≤ 5 * a := by omega
    refine ⟨⟨(a, p), hcone⟩, ?_, ?_⟩
    · rw [toricWeight_def]
      have ha5Z : 5 * (a : ℤ) = 2 * p + q := by exact_mod_cast ha5
      have hwZ : (a : ℤ) + m * p = ℓ := by linarith
      exact_mod_cast hwZ
    · dsimp only
      omega
  · rintro ⟨⟨⟨a, b⟩, hcone⟩, hw, hj⟩
    change 2 * b ≤ 5 * a at hcone
    rw [toricWeight_def] at hw
    dsimp only at hj
    have hwZ : (a : ℤ) + m * b = ℓ := by exact_mod_cast hw
    refine ⟨b, 5 * a - 2 * b, ?_, ?_⟩
    · have hsubZ : ((5 * a - 2 * b : ℕ) : ℤ) = 5 * a - 2 * b := by
        rw [Nat.cast_sub hcone]; push_cast; ring
      have h0Z : (2 + 5 * (m : ℤ)) * b + ((5 * a - 2 * b : ℕ) : ℤ) = 5 * ℓ := by linarith
      exact_mod_cast h0Z
    · omega

/-- Every nonzero coefficient of $Z(t, s)$ at $t^\ell s^j$ satisfies $j \le 3\ell$. -/
theorem topologicalSeriesIntegral_coeff_eq_zero_of_lt (m ℓ j : ℕ) (hj : 3 * ℓ < j) :
    MvPowerSeries.coeff (Finsupp.single 0 ℓ + Finsupp.single 1 j)
      (topologicalSeriesIntegral m) = 0 := by
  classical
  have h5_0 : 5 * (Finsupp.single 0 ℓ + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0 = 5 * ℓ := by simp
  have h5_1 : 5 * (Finsupp.single 0 ℓ + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 = 5 * j := by simp
  change MvPowerSeries.coeff
    (Finsupp.single 0 (5 * (Finsupp.single 0 ℓ + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0) +
      Finsupp.single 1 (5 * (Finsupp.single 0 ℓ + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1))
    (topologicalSeriesFractional m) = 0
  rw [h5_0, h5_1, coeff_topologicalSeriesFractional, ite_eq_right_iff]
  intro hex
  obtain ⟨⟨⟨a, b⟩, hcone⟩, hw, hj_eq⟩ := (isTopologicalExponent_five_mul_iff m ℓ j).mp hex
  change 2 * b ≤ 5 * a at hcone
  rw [toricWeight_def] at hw
  dsimp only at hw hj_eq
  omega

/-- Step 2 of the topological-to-analytic specialization (`arXiv:2405.10898`, Example 1.1):
substituting $s = 1$ into a two-variable series supported on $j \le 3\ell$. -/
noncomputable def specializeSEqOne (Z : MvPowerSeries (Fin 2) ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun ℓ ↦
    ∑ j ∈ Finset.range (3 * ℓ + 1),
      MvPowerSeries.coeff (Finsupp.single 0 ℓ + Finsupp.single 1 j) Z

/-- **Recovery of $P_{\mathcal{F}_{I, m}}(t)$ from $Z_o(t, s)$** (`arXiv:2405.10898`, Example 1.1):
extracting the integral-exponent subseries $Z(t, s)$ of $Z_o(t, s)$ and specializing $s = 1$
yields $P_{\mathcal{F}_{I, m}}(t)$. -/
theorem specializeSEqOne_topologicalSeriesIntegral (m : ℕ) :
    specializeSEqOne (topologicalSeriesIntegral m) = poincareSeriesCyclicQuotient m := by
  classical
  ext ℓ
  rw [specializeSEqOne, PowerSeries.coeff_mk, coeff_poincareSeriesCyclicQuotient, weightCount]
  have hsum_card :
      (∑ j ∈ Finset.range (3 * ℓ + 1),
        MvPowerSeries.coeff (Finsupp.single 0 ℓ + Finsupp.single 1 j)
          (topologicalSeriesIntegral m)) =
      (((Finset.range (3 * ℓ + 1)).filter fun j ↦
        isTopologicalExponent m
          (Finsupp.single 0 (5 * ℓ) + Finsupp.single 1 (5 * j))).card : ℚ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h5_0 : 5 * (Finsupp.single 0 ℓ + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0 = 5 * ℓ := by simp
    have h5_1 : 5 * (Finsupp.single 0 ℓ + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 = 5 * j := by simp
    change MvPowerSeries.coeff
      (Finsupp.single 0 (5 * (Finsupp.single 0 ℓ + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0) +
        Finsupp.single 1 (5 * (Finsupp.single 0 ℓ + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1))
      (topologicalSeriesFractional m) = _
    rw [h5_0, h5_1, coeff_topologicalSeriesFractional]
    split_ifs <;> simp
  rw [hsum_card]
  congr 1
  refine Finset.card_bij (fun j _ ↦
      have hex : ∃ s : cyclicQuotientSemigroup,
          toricWeight m s.1 = ℓ ∧ 3 * s.1.1 - s.1.2 = j :=
        (isTopologicalExponent_five_mul_iff m ℓ j).mp
          (by
            rename_i hj
            exact (Finset.mem_filter.mp hj).2)
      Classical.choose hex) ?_ ?_ ?_
  · intro j hj
    have hex : ∃ s : cyclicQuotientSemigroup,
        toricWeight m s.1 = ℓ ∧ 3 * s.1.1 - s.1.2 = j :=
      (isTopologicalExponent_five_mul_iff m ℓ j).mp (Finset.mem_filter.mp hj).2
    rw [mem_weightFiber_iff]
    exact (Classical.choose_spec hex).1
  · intro j₁ hj₁ j₂ hj₂ heq
    have hex₁ : ∃ s : cyclicQuotientSemigroup,
        toricWeight m s.1 = ℓ ∧ 3 * s.1.1 - s.1.2 = j₁ :=
      (isTopologicalExponent_five_mul_iff m ℓ j₁).mp (Finset.mem_filter.mp hj₁).2
    have hex₂ : ∃ s : cyclicQuotientSemigroup,
        toricWeight m s.1 = ℓ ∧ 3 * s.1.1 - s.1.2 = j₂ :=
      (isTopologicalExponent_five_mul_iff m ℓ j₂).mp (Finset.mem_filter.mp hj₂).2
    have h1 := (Classical.choose_spec hex₁).2
    have h2 := (Classical.choose_spec hex₂).2
    rw [heq] at h1
    exact h1.symm.trans h2
  · intro s hs
    rw [mem_weightFiber_iff] at hs
    have hj_bound : 3 * s.1.1 - s.1.2 < 3 * ℓ + 1 := by
      rw [toricWeight_def] at hs
      omega
    refine ⟨3 * s.1.1 - s.1.2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_bound, ?_⟩, ?_⟩
    · exact (isTopologicalExponent_five_mul_iff m ℓ (3 * s.1.1 - s.1.2)).mpr ⟨s, hs, rfl⟩
    · set j := 3 * s.1.1 - s.1.2
      have hex : ∃ s' : cyclicQuotientSemigroup,
          toricWeight m s'.1 = ℓ ∧ 3 * s'.1.1 - s'.1.2 = j :=
        (isTopologicalExponent_five_mul_iff m ℓ j).mp
          ((isTopologicalExponent_five_mul_iff m ℓ j).mpr ⟨s, hs, rfl⟩)
      set s' := Classical.choose hex
      have hs'w : toricWeight m s'.1 = ℓ := (Classical.choose_spec hex).1
      have hs'j : 3 * s'.1.1 - s'.1.2 = j := (Classical.choose_spec hex).2
      have hcone : 2 * s.1.2 ≤ 5 * s.1.1 := s.2
      have hcone' : 2 * s'.1.2 ≤ 5 * s'.1.1 := s'.2
      rw [toricWeight_def] at hs hs'w
      have hwZ : (s.1.1 : ℤ) + m * s.1.2 = (s'.1.1 : ℤ) + m * s'.1.2 := by
        exact_mod_cast hs.trans hs'w.symm
      have hjZ : 3 * (s.1.1 : ℤ) - s.1.2 = 3 * (s'.1.1 : ℤ) - s'.1.2 := by omega
      have hb_eq : s.1.2 = s'.1.2 := by
        have hmul : (1 + 3 * (m : ℤ)) * (s.1.2 - s'.1.2) = 0 := by linarith
        have hpos : (1 + 3 * (m : ℤ)) ≠ 0 := by positivity
        have : (s.1.2 : ℤ) - s'.1.2 = 0 := (mul_eq_zero.mp hmul).resolve_left hpos
        omega
      ext
      · omega
      · exact hb_eq.symm

private lemma one_le_weightCount (m n : ℕ) : 1 ≤ weightCount m n := by
  have hmem : n • genX ∈ weightFiber m n := by
    rw [mem_weightFiber_iff]
    change toricWeight m (n • genX.1) = n
    rw [toricWeight_nsmul, toricWeight_genX, mul_one]
  exact Finset.one_le_card.mpr ⟨n • genX, hmem⟩

/-- **Counterexample to omitting $t^\ell$ in Definition 1.1** (`arXiv:2405.10898`,
`main.tex`, lines 826 and 828): on the cyclic quotient singularity
$X_{5, 2} = \mathrm{Spec}(\mathbb{C}[\mathcal{S}])$ of Example 1.1, for every blowup stage
$m \in \mathbb{N}$ and every degree $\ell \in \mathbb{N}$,
$\dim_{\mathbb{C}}(\mathcal{F}_{I, m}(\ell) / \mathcal{F}_{I, m}(\ell + 1)) \ge 1$ (and $0$ for
$\ell < 0$), so the unweighted sum
$\sum_{\ell \in \mathbb{Z}} \dim_{\mathbb{C}}(\mathcal{F}_{I, m}(\ell) /
\mathcal{F}_{I, m}(\ell + 1))$ without the monomial factor $t^\ell$ fails to be summable. -/
theorem unweighted_poincare_sum_not_summable_cyclicQuotient (m : ℕ) :
    ¬ Summable (fun ℓ : ℤ ↦
      (gradedPieceDim ℂ (cyclicQuotientFiltrationUnit m) (fun _ ↦ ℓ) : ℝ)) := by
  intro hsum
  have hnat : Summable (fun n : ℕ ↦
      (gradedPieceDim ℂ (cyclicQuotientFiltrationUnit m) (fun _ ↦ (n : ℤ)) : ℝ)) :=
    hsum.comp_injective Nat.cast_injective
  have htend := hnat.tendsto_atTop_zero
  have hge1 : ∀ n : ℕ, (1 : ℝ) ≤
      (gradedPieceDim ℂ (cyclicQuotientFiltrationUnit m) (fun _ ↦ (n : ℤ)) : ℝ) := by
    intro n
    rw [gradedPieceDim_cyclicQuotientFiltration]
    exact Nat.one_le_cast.mpr (one_le_weightCount m n)
  have hlim_ge : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hge1)
  norm_num at hlim_ge

end Papers.arxiv_2405_10898
