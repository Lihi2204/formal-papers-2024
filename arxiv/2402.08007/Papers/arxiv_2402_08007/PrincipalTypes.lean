module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malors Espinosa, "Zeta functions of certain
   quadratic orders", arXiv:2402.08007, https://arxiv.org/abs/2402.08007, DOI:
   https://doi.org/10.1016/j.jnt.2023.06.002. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08007.Representatives
public import Papers.arxiv_2402_08007.UnitIndex
public import TauCeti.NumberTheory.LocalField.Padic

import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Principal Ideal Types and Index Contributions

This module formalizes the first part of Section 4 (*Study of the Principal Part*) of Malors
Espinosa, *Zeta Functions of Certain Quadratic Orders* (`arXiv:2402.08007v1`):

1. **Principal generator sets $R(I)$**: `principalGenerators`, nonemptiness, representative and
   non-zero-divisor properties, and unique $\mathcal{O}_n^\times$-unit transitions.
2. **Ideal valuation types $\varepsilon(I)$ and $\eta(I)$**: generator independence of
   $\varepsilon(\alpha)$ (`nonsplitElemType_eq_of_mem_principalGenerators`,
   `splitElemType_eq_of_mem_principalGenerators`), ideal types `nonsplitIdealType` and
   `splitIdealType`, and minimum-coordinate valuations `nonsplitEta`, `splitEta`,
   `nonsplitIdealEta`, and `splitIdealEta`.
3. **Low and high thresholds, types, and ideals**: `nonsplitThreshold` ($n e$), `splitThreshold`
   ($n$), `IsNonsplitLowType`, `IsNonsplitHighType`, `IsSplitLowType`, `IsSplitHighType`,
   `IsNonsplitLowIdeal`, `IsNonsplitHighIdeal`, `IsSplitLowIdeal`, and `IsSplitHighIdeal`.
4. **Type contribution $c(\omega)$ and quotient cardinality formula**: `nonsplitTypeContribution`
   ($f \omega$), `splitTypeContribution` ($\omega_1 + \omega_2$), sharp index identities
   $[\mathcal{O}_n : I] = q^{c(\varepsilon(I))}$, Dirichlet summand corollaries
   $[\mathcal{O}_n : I]^{-s} = q^{-c(\varepsilon(I)) s}$, finite-index span criteria, and the
   counterexample `contribution_sign_typo_counterexample_padic_three` on $\mathbb{Q}_3^2$.

## Main declarations

- `Papers.«arxiv-2402.08007».principalGenerators`,
  `Papers.«arxiv-2402.08007».nonsplitIdealType`, `Papers.«arxiv-2402.08007».splitIdealType`,
  `Papers.«arxiv-2402.08007».nonsplitIdealEta`, `Papers.«arxiv-2402.08007».splitIdealEta`.
- `Papers.«arxiv-2402.08007».nonsplitThreshold`, `Papers.«arxiv-2402.08007».splitThreshold`,
  `Papers.«arxiv-2402.08007».IsNonsplitLowType`, `Papers.«arxiv-2402.08007».IsNonsplitHighType`,
  `Papers.«arxiv-2402.08007».IsSplitLowType`, `Papers.«arxiv-2402.08007».IsSplitHighType`.
- `Papers.«arxiv-2402.08007».nonsplitTypeContribution`,
  `Papers.«arxiv-2402.08007».splitTypeContribution`,
  `Papers.«arxiv-2402.08007».nonsplit_natCard_quotient_eq_pow_typeContribution`,
  `Papers.«arxiv-2402.08007».split_natCard_quotient_eq_pow_typeContribution`,
  `Papers.«arxiv-2402.08007».contribution_sign_typo_counterexample_padic_three`.

## Source correspondence

- Section 4 (`studyoftheprincipalpart`, $R(I)$, `typeindeprep`, low/high types, `contribution`):
  `principalGenerators`, `nonsplitIdealType`, `splitIdealType`, `nonsplitThreshold`,
  `splitThreshold`, `nonsplitTypeContribution`, `splitTypeContribution`,
  `nonsplit_natCard_quotient_eq_pow_typeContribution`,
  `split_natCard_quotient_eq_pow_typeContribution`, `nonsplit_cpow_quotient_inv_eq`,
  `split_cpow_quotient_inv_eq`.

## Formalization notes

- Section 4, Proposition 9 (`contribution`, `arXiv:2402.08007v1`, `main.tex:730-735`): the displayed
  equation writes $[\mathcal{O}_n : I] = q^{-c(\varepsilon(I))}$ with a negative exponent, whereas
  $|\mathcal{O}_n / I| = q^{c(\varepsilon(I))}$ (so $[\mathcal{O}_n : I]^{-s} =
  q^{-c(\varepsilon(I)) s}$, as used in `main.tex:743, 892-915`). Both the sharp index formula and
  the Dirichlet summand identity are proved here, together with
  `contribution_sign_typo_counterexample_padic_three` on $K = \mathbb{Q}_3$, $n = 0$,
  $\mathcal{O}_0 = \mathcal{O}_{\mathbb{Q}_3} \times \mathcal{O}_{\mathbb{Q}_3}$, and
  $I = (3, 1)\mathcal{O}_0$, where $[\mathcal{O}_0 : I] = 3 \ne 3^{-1}$.
-/

public section

open ValuativeRel IsLocalRing

namespace Papers.arxiv_2402_08007

/-! ### Part 1: Principal generator set $R(I)$ -/

section PrincipalGenerators

/-- The set $R(I) = \{\alpha \in O \mid \alpha O = I\}$ of principal generators of an ideal $I$ in
a commutative ring $O$. -/
def principalGenerators {O : Type*} [CommRing O] (I : Ideal O) : Set O :=
  {α : O | Ideal.span {α} = I}

lemma principalGenerators_def {O : Type*} [CommRing O] (I : Ideal O) :
    principalGenerators I = {α : O | Ideal.span {α} = I} := by rfl

@[simp, grind =]
lemma mem_principalGenerators_iff {O : Type*} [CommRing O] {I : Ideal O} {α : O} :
    α ∈ principalGenerators I ↔ Ideal.span {α} = I := by rfl

/-- Every principal ideal has a nonempty set of principal generators. -/
theorem principalGenerators_nonempty_of_isPrincipal {O : Type*} [CommRing O] {I : Ideal O}
    (hI : I.IsPrincipal) : (principalGenerators I).Nonempty := by
  obtain ⟨⟨α, hα⟩⟩ := hI
  rw [Ideal.submodule_span_eq] at hα
  exact ⟨α, hα.symm⟩

/-- Every finite-index principal ideal has a nonempty set of principal generators. -/
theorem principalGenerators_nonempty {O : Type*} [CommRing O]
    (I : finiteIndexPrincipalIdeals O) :
    (principalGenerators I.1).Nonempty :=
  principalGenerators_nonempty_of_isPrincipal I.2.2

/-- Left multiplication by a unit preserves membership in `principalGenerators I`. -/
theorem unit_mul_mem_principalGenerators_iff {O : Type*} [CommRing O] {I : Ideal O}
    (u : Oˣ) (α : O) :
    (u : O) * α ∈ principalGenerators I ↔ α ∈ principalGenerators I := by
  rw [mem_principalGenerators_iff, mem_principalGenerators_iff]
  have hspan : Ideal.span {(u : O) * α} = Ideal.span {α} := by
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
      exact ⟨(u : O), mul_comm _ _⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
      exact ⟨(↑u⁻¹ : O), by calc
        α = ((↑u⁻¹ : O) * (u : O)) * α := by rw [Units.inv_mul, one_mul]
        _ = ((u : O) * α) * (↑u⁻¹ : O) := by ring⟩
  rw [hspan]

/-- If $\alpha \in R(I)$ is a non-zero-divisor in the ambient algebra $\mathcal{O}_0$, any
$\beta \in R(I)$ is uniquely of the form $u \alpha$ for $u \in \mathcal{O}_n^\times$. -/
theorem existsUnique_unit_mul_eq_of_mem_principalGenerators {K O₀ : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing O₀]
    [Algebra 𝒪[K] O₀] {n : ℕ} {I : Ideal (mainOrder K O₀ n)} {α β : mainOrder K O₀ n}
    (hα : α ∈ principalGenerators I) (hβ : β ∈ principalGenerators I)
    (hα_nzd : (α : O₀) ∈ nonZeroDivisors O₀) :
    ∃! u : (mainOrder K O₀ n)ˣ, (u : mainOrder K O₀ n) * α = β := by
  rw [mem_principalGenerators_iff] at hα hβ
  have hβα : β ∈ Ideal.span {α} := by rw [hα, ← hβ]; exact Ideal.mem_span_singleton_self β
  have hαβ : α ∈ Ideal.span {β} := by rw [hβ, ← hα]; exact Ideal.mem_span_singleton_self α
  rcases Ideal.mem_span_singleton.mp hβα with ⟨r, hr⟩
  rcases Ideal.mem_span_singleton.mp hαβ with ⟨s, hs⟩
  have hzero : (((r * s - 1 : mainOrder K O₀ n) : O₀)) * (α : O₀) = 0 := by
    calc
      (((r * s - 1 : mainOrder K O₀ n) : O₀)) * (α : O₀)
          = ((α : O₀) * (r : O₀)) * (s : O₀) - (α : O₀) := by
            simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one]; ring
      _ = (β : O₀) * (s : O₀) - (α : O₀) := by rw [← Subalgebra.coe_mul, ← hr]
      _ = 0 := by rw [← Subalgebra.coe_mul, ← hs, sub_self]
  have hrs1 : r * s = 1 := Subtype.ext <| by
    simpa only [Subalgebra.coe_sub, Subalgebra.coe_one, sub_eq_zero] using
      (mem_nonZeroDivisors_iff.mp hα_nzd).2 _ hzero
  refine ⟨Units.mkOfMulEqOne r s hrs1, ?_, fun v hv ↦ Units.ext <| Subtype.ext ?_⟩
  · change r * α = β; rw [mul_comm, ← hr]
  · refine sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hα_nzd).2 _ ?_)
    calc
      (((v : mainOrder K O₀ n) : O₀) - (r : O₀)) * (α : O₀)
          = ((v : mainOrder K O₀ n) * α : mainOrder K O₀ n) - (α * r : mainOrder K O₀ n) := by
            simp only [Subalgebra.coe_mul]; ring
      _ = 0 := by rw [hv, ← hr, sub_self]

end PrincipalGenerators

/-! ### Part 2: Generator independence of types and ideal types $\varepsilon(I)$, $\eta(I)$ -/

section NonsplitTypes

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- Every principal generator of an ideal of `mainOrder K 𝒪[L] n` is a nonsplit representative. -/
theorem isNonsplitRepresentative_of_mem_principalGenerators {n : ℕ}
    {I : Ideal (mainOrder K 𝒪[L] n)} {α : mainOrder K 𝒪[L] n}
    (hα : α ∈ principalGenerators I) : IsNonsplitRepresentative I α := by
  rw [mem_principalGenerators_iff] at hα
  refine ⟨hα ▸ Ideal.mem_span_singleton_self α, fun y hy ↦ ?_⟩
  rcases Ideal.mem_span_singleton.mp (hα ▸ hy) with ⟨r, rfl⟩
  exact nonsplitElemType_le_iff_dvd.mpr ⟨(r : 𝒪[L]), rfl⟩

/-- Every principal generator of a finite-index principal ideal of `mainOrder K 𝒪[L] n` is nonzero
in `𝒪[L]`. -/
theorem nonsplit_coe_ne_zero_of_mem_principalGenerators {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)) {α : mainOrder K 𝒪[L] n}
    (hα : α ∈ principalGenerators I.1) : (α : 𝒪[L]) ≠ 0 :=
  (isNonsplitRepresentative_of_mem_principalGenerators hα).coe_ne_zero I.2.1

/-- Every principal generator of a finite-index principal ideal of `mainOrder K 𝒪[L] n` is a
non-zero-divisor in `𝒪[L]`. -/
theorem nonsplit_mem_nonZeroDivisors_of_mem_principalGenerators {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)) {α : mainOrder K 𝒪[L] n}
    (hα : α ∈ principalGenerators I.1) : (α : 𝒪[L]) ∈ nonZeroDivisors 𝒪[L] :=
  (isNonsplitRepresentative_of_mem_principalGenerators hα).mem_nonZeroDivisors I.2.1

/-- Any two principal generators of a finite-index principal ideal of `mainOrder K 𝒪[L] n` differ
by a unique unit of `mainOrder K 𝒪[L] n`. -/
theorem nonsplit_existsUnique_unit_mul_eq_of_mem_principalGenerators {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)) {α β : mainOrder K 𝒪[L] n}
    (hα : α ∈ principalGenerators I.1) (hβ : β ∈ principalGenerators I.1) :
    ∃! u : (mainOrder K 𝒪[L] n)ˣ, (u : mainOrder K 𝒪[L] n) * α = β :=
  existsUnique_unit_mul_eq_of_mem_principalGenerators hα hβ
    (nonsplit_mem_nonZeroDivisors_of_mem_principalGenerators I hα)

/-- The valuation type $\varepsilon(\alpha)$ of a principal generator $\alpha \in R(I)$ is
independent of the choice of generator $\alpha$. -/
theorem nonsplitElemType_eq_of_mem_principalGenerators {n : ℕ}
    {I : Ideal (mainOrder K 𝒪[L] n)} {α β : mainOrder K 𝒪[L] n}
    (hα : α ∈ principalGenerators I) (hβ : β ∈ principalGenerators I) :
    nonsplitElemType (α : 𝒪[L]) = nonsplitElemType (β : 𝒪[L]) :=
  le_antisymm
    ((isNonsplitRepresentative_of_mem_principalGenerators hα).2 β
      (isNonsplitRepresentative_of_mem_principalGenerators hβ).1)
    ((isNonsplitRepresentative_of_mem_principalGenerators hβ).2 α
      (isNonsplitRepresentative_of_mem_principalGenerators hα).1)

/-- The valuation type $\varepsilon(I) \in \mathbb{N}$ of a finite-index principal ideal
$I \in \mathfrak{P}_n$ in the nonsplit case, equal to $v_L(\alpha)$ for any $\alpha \in R(I)$. -/
noncomputable def nonsplitIdealType {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)) : ℕ :=
  (nonsplitElemType ((principalGenerators_nonempty I).some : 𝒪[L])).toNat

lemma nonsplitIdealType_def {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)) :
    nonsplitIdealType I =
      (nonsplitElemType ((principalGenerators_nonempty I).some : 𝒪[L])).toNat := by rfl

theorem coe_nonsplitIdealType_eq_of_mem_principalGenerators {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)) {α : mainOrder K 𝒪[L] n}
    (hα : α ∈ principalGenerators I.1) :
    (nonsplitIdealType I : ℕ∞) = nonsplitElemType (α : 𝒪[L]) := by
  rw [nonsplitIdealType_def,
    nonsplitElemType_eq_of_mem_principalGenerators (principalGenerators_nonempty I).some_mem hα,
    ENat.natCast_toNat (nonsplitElemType_ne_top_iff.mpr
      (nonsplit_coe_ne_zero_of_mem_principalGenerators I hα))]

/-- Minimum-coordinate valuation $\eta(x) = \varepsilon(x) \in \mathbb{N}_\infty$ of $x \in
\mathcal{O}_L$ in the nonsplit case. -/
noncomputable def nonsplitEta (x : 𝒪[L]) : ℕ∞ := nonsplitElemType x

lemma nonsplitEta_def (x : 𝒪[L]) : nonsplitEta x = nonsplitElemType x := by rfl

/-- Minimum-coordinate valuation $\eta(I) = \varepsilon(I) \in \mathbb{N}$ of a finite-index
principal ideal $I$ in the nonsplit case. -/
noncomputable def nonsplitIdealEta {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)) : ℕ := nonsplitIdealType I

lemma nonsplitIdealEta_def {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)) :
    nonsplitIdealEta I = nonsplitIdealType I := by rfl

end NonsplitTypes

section SplitTypes

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Every principal generator of an ideal of `mainOrder K (𝒪[K] × 𝒪[K]) n` is a split
representative. -/
theorem isSplitRepresentative_of_mem_principalGenerators {n : ℕ}
    {I : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) n)} {α : mainOrder K (𝒪[K] × 𝒪[K]) n}
    (hα : α ∈ principalGenerators I) : IsSplitRepresentative I α := by
  rw [mem_principalGenerators_iff] at hα
  refine ⟨hα ▸ Ideal.mem_span_singleton_self α, fun y hy ↦ ?_⟩
  rcases Ideal.mem_span_singleton.mp (hα ▸ hy) with ⟨r, rfl⟩
  exact splitElemType_le_iff_dvd.mpr ⟨(r : 𝒪[K] × 𝒪[K]), rfl⟩

/-- Both coordinates of any principal generator of a finite-index principal ideal of
`mainOrder K (𝒪[K] × 𝒪[K]) n` are nonzero in `𝒪[K]`. -/
theorem split_coords_ne_zero_of_mem_principalGenerators {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n))
    {α : mainOrder K (𝒪[K] × 𝒪[K]) n} (hα : α ∈ principalGenerators I.1) :
    (α : 𝒪[K] × 𝒪[K]).1 ≠ 0 ∧ (α : 𝒪[K] × 𝒪[K]).2 ≠ 0 :=
  ⟨(isSplitRepresentative_of_mem_principalGenerators hα).fst_ne_zero I.2.1,
   (isSplitRepresentative_of_mem_principalGenerators hα).snd_ne_zero I.2.1⟩

/-- Every principal generator of a finite-index principal ideal of `mainOrder K (𝒪[K] × 𝒪[K]) n` is
a non-zero-divisor in `𝒪[K] × 𝒪[K]`. -/
theorem split_mem_nonZeroDivisors_of_mem_principalGenerators {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n))
    {α : mainOrder K (𝒪[K] × 𝒪[K]) n} (hα : α ∈ principalGenerators I.1) :
    (α : 𝒪[K] × 𝒪[K]) ∈ nonZeroDivisors (𝒪[K] × 𝒪[K]) :=
  (isSplitRepresentative_of_mem_principalGenerators hα).mem_nonZeroDivisors I.2.1

/-- Any two principal generators of a finite-index principal ideal of
`mainOrder K (𝒪[K] × 𝒪[K]) n` differ by a unique unit of `mainOrder K (𝒪[K] × 𝒪[K]) n`. -/
theorem split_existsUnique_unit_mul_eq_of_mem_principalGenerators {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n))
    {α β : mainOrder K (𝒪[K] × 𝒪[K]) n}
    (hα : α ∈ principalGenerators I.1) (hβ : β ∈ principalGenerators I.1) :
    ∃! u : (mainOrder K (𝒪[K] × 𝒪[K]) n)ˣ, (u : mainOrder K (𝒪[K] × 𝒪[K]) n) * α = β :=
  existsUnique_unit_mul_eq_of_mem_principalGenerators hα hβ
    (split_mem_nonZeroDivisors_of_mem_principalGenerators I hα)

/-- The coordinatewise valuation type $\varepsilon(\alpha)$ of a principal generator
$\alpha \in R(I)$ in the split case is independent of $\alpha$. -/
theorem splitElemType_eq_of_mem_principalGenerators {n : ℕ}
    {I : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) n)} {α β : mainOrder K (𝒪[K] × 𝒪[K]) n}
    (hα : α ∈ principalGenerators I) (hβ : β ∈ principalGenerators I) :
    splitElemType (α : 𝒪[K] × 𝒪[K]) = splitElemType (β : 𝒪[K] × 𝒪[K]) :=
  le_antisymm
    ((isSplitRepresentative_of_mem_principalGenerators hα).2 β
      (isSplitRepresentative_of_mem_principalGenerators hβ).1)
    ((isSplitRepresentative_of_mem_principalGenerators hβ).2 α
      (isSplitRepresentative_of_mem_principalGenerators hα).1)

/-- The valuation type $\varepsilon(I) \in \mathbb{N} \times \mathbb{N}$ of a finite-index
principal ideal $I \in \mathfrak{P}_n$ in the split case. -/
noncomputable def splitIdealType {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) : ℕ × ℕ :=
  let s := splitElemType ((principalGenerators_nonempty I).some : 𝒪[K] × 𝒪[K])
  (s.1.toNat, s.2.toNat)

lemma splitIdealType_def {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) :
    splitIdealType I =
      ((splitElemType ((principalGenerators_nonempty I).some : 𝒪[K] × 𝒪[K])).1.toNat,
       (splitElemType ((principalGenerators_nonempty I).some : 𝒪[K] × 𝒪[K])).2.toNat) := by rfl

theorem coe_splitIdealType_eq_of_mem_principalGenerators {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n))
    {α : mainOrder K (𝒪[K] × 𝒪[K]) n} (hα : α ∈ principalGenerators I.1) :
    (((splitIdealType I).1 : ℕ∞), ((splitIdealType I).2 : ℕ∞)) =
      splitElemType (α : 𝒪[K] × 𝒪[K]) := by
  obtain ⟨h1, h2⟩ := split_coords_ne_zero_of_mem_principalGenerators I hα
  rw [splitIdealType_def,
    splitElemType_eq_of_mem_principalGenerators (principalGenerators_nonempty I).some_mem hα]
  exact Prod.ext
    (ENat.natCast_toNat (by
      rwa [splitElemType_fst, ne_eq, IsDiscreteValuationRing.addVal_eq_top_iff]))
    (ENat.natCast_toNat (by
      rwa [splitElemType_snd, ne_eq, IsDiscreteValuationRing.addVal_eq_top_iff]))

/-- Minimum-coordinate valuation $\eta(x_1, x_2) = \min(v_K(x_1), v_K(x_2)) \in \mathbb{N}_\infty$
of an element of $\mathcal{O}_K \times \mathcal{O}_K$. -/
noncomputable def splitEta (x : 𝒪[K] × 𝒪[K]) : ℕ∞ :=
  min (splitElemType x).1 (splitElemType x).2

lemma splitEta_def (x : 𝒪[K] × 𝒪[K]) :
    splitEta x = min (splitElemType x).1 (splitElemType x).2 := by rfl

/-- Minimum-coordinate valuation $\eta(I) = \min(\varepsilon(I)_1, \varepsilon(I)_2) \in
\mathbb{N}$ of a finite-index principal ideal $I$ in the split case. -/
noncomputable def splitIdealEta {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) : ℕ :=
  min (splitIdealType I).1 (splitIdealType I).2

lemma splitIdealEta_def {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) :
    splitIdealEta I = min (splitIdealType I).1 (splitIdealType I).2 := by rfl

lemma coe_splitIdealEta_eq_of_mem_principalGenerators {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n))
    {α : mainOrder K (𝒪[K] × 𝒪[K]) n} (hα : α ∈ principalGenerators I.1) :
    (splitIdealEta I : ℕ∞) = splitEta (α : 𝒪[K] × 𝒪[K]) := by
  have h := coe_splitIdealType_eq_of_mem_principalGenerators I hα
  rw [splitIdealEta_def, splitEta_def, ← congrArg Prod.fst h, ← congrArg Prod.snd h]
  simp only [min_def, Nat.cast_le]
  split_ifs <;> rfl

end SplitTypes

/-! ### Part 3: Low and high thresholds, types, and ideals -/

section NonsplitThresholds

variable (K L : Type*) [Field K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L]

/-- The ideal threshold $t_n = n e(L/K)$ in the nonsplit case. -/
noncomputable def nonsplitThreshold (n : ℕ) : ℕ :=
  n * TauCeti.ramificationIndex K L

lemma nonsplitThreshold_def (n : ℕ) :
    nonsplitThreshold K L n = n * TauCeti.ramificationIndex K L := by rfl

/-- A nonsplit type $\omega \in \mathbb{N}$ is a low type at level $n$ if $\omega < n e(L/K)$. -/
def IsNonsplitLowType (n ω : ℕ) : Prop :=
  ω < nonsplitThreshold K L n

@[simp, grind =]
lemma isNonsplitLowType_iff (n ω : ℕ) :
    IsNonsplitLowType K L n ω ↔ ω < nonsplitThreshold K L n := by rfl

/-- A nonsplit type $\omega \in \mathbb{N}$ is a high type at level $n$ if $\omega \ge n e(L/K)$. -/
def IsNonsplitHighType (n ω : ℕ) : Prop :=
  nonsplitThreshold K L n ≤ ω

@[simp, grind =]
lemma isNonsplitHighType_iff (n ω : ℕ) :
    IsNonsplitHighType K L n ω ↔ nonsplitThreshold K L n ≤ ω := by rfl

lemma not_isNonsplitLowType_iff (n ω : ℕ) :
    ¬ IsNonsplitLowType K L n ω ↔ IsNonsplitHighType K L n ω := by
  rw [isNonsplitLowType_iff, isNonsplitHighType_iff, not_lt]

variable {K L} [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeExtension K L]

/-- A finite-index principal ideal $I$ in `mainOrder K 𝒪[L] n` is a low ideal if $\varepsilon(I)$
is a low type ($\eta(I) < n e$). -/
def IsNonsplitLowIdeal {n : ℕ} (I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)) : Prop :=
  IsNonsplitLowType K L n (nonsplitIdealType I)

@[simp, grind =]
lemma isNonsplitLowIdeal_iff {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)) :
    IsNonsplitLowIdeal I ↔ nonsplitIdealEta I < nonsplitThreshold K L n := by rfl

/-- A finite-index principal ideal $I$ in `mainOrder K 𝒪[L] n` is a high ideal if $\varepsilon(I)$
is a high type ($\eta(I) \ge n e$). -/
def IsNonsplitHighIdeal {n : ℕ} (I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)) : Prop :=
  IsNonsplitHighType K L n (nonsplitIdealType I)

@[simp, grind =]
lemma isNonsplitHighIdeal_iff {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)) :
    IsNonsplitHighIdeal I ↔ nonsplitThreshold K L n ≤ nonsplitIdealEta I := by rfl

end NonsplitThresholds

section SplitThresholds

/-- The ideal threshold $t_n = n$ in the split case. -/
def splitThreshold (n : ℕ) : ℕ := n

lemma splitThreshold_def (n : ℕ) : splitThreshold n = n := by rfl

/-- A split type $\omega = (\omega_1, \omega_2) \in \mathbb{N} \times \mathbb{N}$ is a low type at
level $n$ if $\omega_1 < n$ or $\omega_2 < n$. -/
def IsSplitLowType (n : ℕ) (ω : ℕ × ℕ) : Prop :=
  ω.1 < n ∨ ω.2 < n

@[simp, grind =]
lemma isSplitLowType_iff (n : ℕ) (ω : ℕ × ℕ) :
    IsSplitLowType n ω ↔ ω.1 < n ∨ ω.2 < n := by rfl

/-- Characterization of split low types via the minimum coordinate: $\omega$ is low iff
$\min(\omega_1, \omega_2) < t_n = n$. -/
theorem isSplitLowType_iff_min_lt (n : ℕ) (ω : ℕ × ℕ) :
    IsSplitLowType n ω ↔ min ω.1 ω.2 < splitThreshold n := by
  rw [isSplitLowType_iff, splitThreshold_def, min_lt_iff]

/-- A split type $\omega = (\omega_1, \omega_2) \in \mathbb{N} \times \mathbb{N}$ is a high type at
level $n$ if it is not a low type, i.e., $n \le \omega_1$ and $n \le \omega_2$. -/
def IsSplitHighType (n : ℕ) (ω : ℕ × ℕ) : Prop :=
  n ≤ ω.1 ∧ n ≤ ω.2

@[simp, grind =]
lemma isSplitHighType_iff (n : ℕ) (ω : ℕ × ℕ) :
    IsSplitHighType n ω ↔ n ≤ ω.1 ∧ n ≤ ω.2 := by rfl

lemma not_isSplitLowType_iff (n : ℕ) (ω : ℕ × ℕ) :
    ¬ IsSplitLowType n ω ↔ IsSplitHighType n ω := by
  rw [isSplitLowType_iff, isSplitHighType_iff, not_or, not_lt, not_lt]

/-- Characterization of split high types via the minimum coordinate: $\omega$ is high iff
$t_n = n \le \min(\omega_1, \omega_2)$. -/
theorem isSplitHighType_iff_le_min (n : ℕ) (ω : ℕ × ℕ) :
    IsSplitHighType n ω ↔ splitThreshold n ≤ min ω.1 ω.2 := by
  rw [isSplitHighType_iff, splitThreshold_def, le_min_iff]

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- A finite-index principal ideal $I$ in `mainOrder K (𝒪[K] × 𝒪[K]) n` is a low ideal if
$\varepsilon(I)$ is a low type ($\eta(I) < n$). -/
def IsSplitLowIdeal {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) : Prop :=
  IsSplitLowType n (splitIdealType I)

@[simp, grind =]
lemma isSplitLowIdeal_iff {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) :
    IsSplitLowIdeal I ↔ IsSplitLowType n (splitIdealType I) := by rfl

theorem isSplitLowIdeal_iff_idealEta_lt {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) :
    IsSplitLowIdeal I ↔ splitIdealEta I < splitThreshold n := by
  rw [isSplitLowIdeal_iff, isSplitLowType_iff_min_lt, splitIdealEta_def]

/-- A finite-index principal ideal $I$ in `mainOrder K (𝒪[K] × 𝒪[K]) n` is a high ideal if
$\varepsilon(I)$ is a high type ($\eta(I) \ge n$). -/
def IsSplitHighIdeal {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) : Prop :=
  IsSplitHighType n (splitIdealType I)

@[simp, grind =]
lemma isSplitHighIdeal_iff {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) :
    IsSplitHighIdeal I ↔ IsSplitHighType n (splitIdealType I) := by rfl

theorem isSplitHighIdeal_iff_threshold_le_idealEta {n : ℕ}
    (I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) :
    IsSplitHighIdeal I ↔ splitThreshold n ≤ splitIdealEta I := by
  rw [isSplitHighIdeal_iff, isSplitHighType_iff_le_min, splitIdealEta_def]

end SplitThresholds

/-! ### Part 4: Type contribution $c(\omega)$, index formula, and $\mathbb{Q}_3$ counterexample -/

section TypeContribution

/-- Type contribution $c(\omega) = f(L/K) \cdot \omega$ in the nonsplit case. -/
noncomputable def nonsplitTypeContribution (K L : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [ValuativeExtension K L] (ω : ℕ) : ℕ :=
  TauCeti.inertiaDegree K L * ω

lemma nonsplitTypeContribution_def (K L : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [ValuativeExtension K L] (ω : ℕ) :
    nonsplitTypeContribution K L ω = TauCeti.inertiaDegree K L * ω := by rfl

/-- Type contribution $c(\omega_1, \omega_2) = \omega_1 + \omega_2$ in the split case. -/
def splitTypeContribution (ω : ℕ × ℕ) : ℕ := ω.1 + ω.2

lemma splitTypeContribution_def (ω : ℕ × ℕ) : splitTypeContribution ω = ω.1 + ω.2 := by rfl

private lemma span_singleton_eq_maximalIdeal_pow {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {x : 𝒪[F]} {k : ℕ}
    (hx : IsDiscreteValuationRing.addVal 𝒪[F] x = (k : ℕ∞)) :
    Ideal.span {x} = 𝓂[F] ^ k := by
  ext y
  rw [Ideal.mem_span_singleton, ← IsDiscreteValuationRing.addVal_le_iff_dvd, hx,
    ← TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal]

private lemma finite_quotient_mainOrder {K O₀ : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing O₀] [Algebra 𝒪[K] O₀]
    (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n : ℕ) :
    Finite (O₀ ⧸ (mainOrder K O₀ n).toSubmodule) := by
  let B : Module.Basis (Fin 2) 𝒪[K] O₀ := pb.basis.reindex (finCongr hdim)
  let I : Ideal O₀ := (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀)
  let f : (𝒪[K] ⧸ 𝓂[K] ^ n) × (𝒪[K] ⧸ 𝓂[K] ^ n) → O₀ ⧸ (mainOrder K O₀ n).toSubmodule :=
    fun xy ↦ Quotient.liftOn₂' xy.1 xy.2
      (fun a b ↦ Submodule.Quotient.mk (a • B 0 + b • B 1))
      (fun a₁ b₁ a₂ b₂ ha hb ↦ by
        rw [Submodule.Quotient.eq, Subalgebra.mem_toSubmodule, mem_mainOrder_iff]
        have ha' : a₁ - a₂ ∈ 𝓂[K] ^ n := (Submodule.quotientRel_def _).mp ha
        have hb' : b₁ - b₂ ∈ 𝓂[K] ^ n := (Submodule.quotientRel_def _).mp hb
        refine ⟨0, (a₁ • B 0 + b₁ • B 1) - (a₂ • B 0 + b₂ • B 1), ?_, by simp⟩
        rw [show (a₁ • B 0 + b₁ • B 1) - (a₂ • B 0 + b₂ • B 1) =
          algebraMap 𝒪[K] O₀ (a₁ - a₂) * B 0 + algebraMap 𝒪[K] O₀ (b₁ - b₂) * B 1 by
          simp only [Algebra.smul_def, map_sub]; ring]
        exact I.add_mem (I.mul_mem_right _ (Ideal.mem_map_of_mem _ ha'))
          (I.mul_mem_right _ (Ideal.mem_map_of_mem _ hb')))
  refine Finite.of_surjective f fun q ↦ ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine ⟨(Ideal.Quotient.mk _ (B.repr z 0), Ideal.Quotient.mk _ (B.repr z 1)), ?_⟩
  change Submodule.Quotient.mk (B.repr z 0 • B 0 + B.repr z 1 • B 1) = Submodule.Quotient.mk z
  have hsum := B.sum_repr z
  rw [Fin.sum_univ_two] at hsum
  rw [hsum]

private theorem natCard_mainOrder_quotient_span_eq_ambient {K O₀ : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing O₀]
    [Algebra 𝒪[K] O₀] (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n : ℕ)
    (α : mainOrder K O₀ n) (hα_nzd : (α : O₀) ∈ nonZeroDivisors O₀) :
    Nat.card (mainOrder K O₀ n ⧸ Ideal.span {α}) =
      Nat.card (O₀ ⧸ Ideal.span {(α : O₀)}) := by
  let S := mainOrder K O₀ n
  let M_S : Submodule 𝒪[K] O₀ := S.toSubmodule
  let M_α0 : Submodule 𝒪[K] O₀ := (Ideal.span {(α : O₀)}).restrictScalars 𝒪[K]
  let M_αS : Submodule 𝒪[K] O₀ :=
    ((Ideal.span {α} : Ideal S).restrictScalars 𝒪[K]).map S.toSubmodule.subtype
  have hle_S : M_αS ≤ M_S := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hle_α0 : M_αS ≤ M_α0 := by
    rintro _ ⟨x, hx, rfl⟩
    rcases Ideal.mem_span_singleton.mp hx with ⟨r, rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨(r : O₀), rfl⟩
  have hmul_S := Submodule.card_quotient_mul_card_quotient M_S M_αS hle_S
  have hmul_α0 := Submodule.card_quotient_mul_card_quotient M_α0 M_αS hle_α0
  have hcard_mapS : Nat.card (M_S.map (Submodule.mkQ M_αS)) = Nat.card (S ⧸ Ideal.span {α}) := by
    let f₁ : S →+ M_S.map (Submodule.mkQ M_αS) :=
      { toFun := fun s ↦ ⟨Submodule.mkQ M_αS (s : O₀), ⟨(s : O₀), s.2, rfl⟩⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b ↦ Subtype.ext (map_add (Submodule.mkQ M_αS) (a : O₀) (b : O₀)) }
    have hf₁_surj : Function.Surjective f₁ := fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext rfl⟩
    have hf₁_ker : f₁.ker = (Ideal.span {α}).toAddSubgroup := by
      ext s; rw [AddMonoidHom.mem_ker]
      change (⟨Submodule.mkQ M_αS (s : O₀), _⟩ : M_S.map _) = 0 ↔ s ∈ Ideal.span {α}
      rw [Subtype.ext_iff, show (0 : M_S.map (Submodule.mkQ M_αS)).1 = 0 from rfl]
      change Submodule.Quotient.mk (p := M_αS) (s : O₀) = 0 ↔ s ∈ Ideal.span {α}
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨fun ⟨x, hx, hspan⟩ ↦ Subtype.ext hspan ▸ hx, fun hs ↦ ⟨s, hs, rfl⟩⟩
    exact Nat.card_congr ((QuotientAddGroup.quotientKerEquivOfSurjective f₁ hf₁_surj).symm.trans
      (QuotientAddGroup.quotientAddEquivOfEq hf₁_ker)).toEquiv
  have hcard_mapα0 : Nat.card (M_α0.map (Submodule.mkQ M_αS)) = Nat.card (O₀ ⧸ M_S) := by
    let f₂ : O₀ →+ M_α0.map (Submodule.mkQ M_αS) :=
      { toFun := fun w ↦ ⟨Submodule.mkQ M_αS ((α : O₀) * w), ⟨(α : O₀) * w,
          Submodule.restrictScalars_mem _ _ _ |>.mpr (Ideal.mem_span_singleton.mpr ⟨w, rfl⟩), rfl⟩⟩
        map_zero' := Subtype.ext (by simp)
        map_add' := fun a b ↦ Subtype.ext (by simp [mul_add]) }
    have hf₂_surj : Function.Surjective f₂ := fun ⟨_, z, hz, rfl⟩ ↦ by
      rcases Ideal.mem_span_singleton.mp hz with ⟨w, rfl⟩; exact ⟨w, Subtype.ext rfl⟩
    have hf₂_ker : f₂.ker = M_S.toAddSubgroup := by
      ext w; rw [AddMonoidHom.mem_ker]
      change (⟨Submodule.mkQ M_αS ((α : O₀) * w), _⟩ : M_α0.map _) = 0 ↔ w ∈ S
      rw [Subtype.ext_iff]
      change Submodule.Quotient.mk (p := M_αS) ((α : O₀) * w) = 0 ↔ w ∈ S
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨?_, fun hw ↦ ⟨α * ⟨w, hw⟩, Ideal.mem_span_singleton.mpr ⟨⟨w, hw⟩, rfl⟩, rfl⟩⟩
      rintro ⟨s, hs, hsw⟩; rcases Ideal.mem_span_singleton.mp hs with ⟨r, rfl⟩
      have hz : ((r : O₀) - w) * (α : O₀) = (α : O₀) * (r : O₀) - (α : O₀) * w := by ring
      exact (sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hα_nzd).2 _
        (hz.trans (sub_eq_zero.mpr hsw)))) ▸ r.2
    exact Nat.card_congr ((QuotientAddGroup.quotientKerEquivOfSurjective f₂ hf₂_surj).symm.trans
      (QuotientAddGroup.quotientAddEquivOfEq hf₂_ker)).toEquiv
  have hcard_α0 : Nat.card (O₀ ⧸ M_α0) = Nat.card (O₀ ⧸ Ideal.span {(α : O₀)}) :=
    Nat.card_congr (Submodule.Quotient.restrictScalarsEquiv 𝒪[K] (Ideal.span {(α : O₀)})).toEquiv
  have _ : Finite (O₀ ⧸ M_S) := finite_quotient_mainOrder pb hdim n
  apply Nat.mul_right_cancel (Nat.card_pos (α := O₀ ⧸ M_S))
  rw [← hcard_mapS, hmul_S, ← hmul_α0, hcard_mapα0, hcard_α0, mul_comm]

private lemma natCard_splitAmbient_quotient_span {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {x : 𝒪[K] × 𝒪[K]} {ω₁ ω₂ : ℕ}
    (hx₁ : IsDiscreteValuationRing.addVal 𝒪[K] x.1 = (ω₁ : ℕ∞))
    (hx₂ : IsDiscreteValuationRing.addVal 𝒪[K] x.2 = (ω₂ : ℕ∞)) :
    Nat.card ((𝒪[K] × 𝒪[K]) ⧸ Ideal.span {x}) = (Nat.card 𝓀[K]) ^ (ω₁ + ω₂) := by
  let πMap : (𝒪[K] × 𝒪[K]) →+* (𝒪[K] ⧸ 𝓂[K] ^ ω₁) × (𝒪[K] ⧸ 𝓂[K] ^ ω₂) :=
    (Ideal.Quotient.mk (𝓂[K] ^ ω₁)).prodMap (Ideal.Quotient.mk (𝓂[K] ^ ω₂))
  have hsurj : Function.Surjective πMap := fun ⟨y₁, y₂⟩ ↦ by
    obtain ⟨z₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
    obtain ⟨z₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
    exact ⟨(z₁, z₂), rfl⟩
  have hker : RingHom.ker πMap = Ideal.span {x} := by
    ext ⟨y₁, y₂⟩
    rw [RingHom.mem_ker]
    change (Ideal.Quotient.mk (𝓂[K] ^ ω₁) y₁, Ideal.Quotient.mk (𝓂[K] ^ ω₂) y₂) = 0 ↔
      (y₁, y₂) ∈ Ideal.span {x}
    rw [Prod.mk_eq_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
      ← span_singleton_eq_maximalIdeal_pow hx₁, ← span_singleton_eq_maximalIdeal_pow hx₂,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    exact ⟨fun ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ ↦ ⟨(c₁, c₂), Prod.ext hc₁ hc₂⟩,
      fun ⟨⟨c₁, c₂⟩, hc⟩ ↦ ⟨⟨c₁, congrArg Prod.fst hc⟩, ⟨c₂, congrArg Prod.snd hc⟩⟩⟩
  rw [Nat.card_congr ((Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective hsurj)).toEquiv,
    Nat.card_prod, TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow ω₁,
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow ω₂, ← pow_add]

private lemma cpow_natCast_pow_inv_eq {q : ℕ} (hq : 0 < q) (c : ℕ) (s : ℂ) :
    ((((q ^ c : ℕ) : ℂ)) ^ s)⁻¹ = (q : ℂ) ^ (-(c : ℂ) * s) := by
  have hq_real : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqc_real : (0 : ℝ) < (q : ℝ) ^ c := pow_pos hq_real c
  have h1 : ((q ^ c : ℕ) : ℂ) = (((q : ℝ) ^ c : ℝ) : ℂ) := by push_cast; rfl
  have h2 : (q : ℂ) = ((q : ℝ) : ℂ) := by norm_cast
  have hpow : (((q ^ c : ℕ) : ℂ)) ^ s = (q : ℂ) ^ ((c : ℂ) * s) := by
    rw [h1, h2, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hqc_real.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq_real.ne'),
      ← Complex.ofReal_log hqc_real.le, ← Complex.ofReal_log hq_real.le, Real.log_pow]
    push_cast; ring_nf
  rw [hpow, ← Complex.cpow_neg, neg_mul]

section NonsplitContribution

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- Sharp quotient cardinality formula in the nonsplit case: for every finite-index principal
ideal $I \in \mathfrak{P}_n$, $[\mathcal{O}_n : I] = q^{c(\varepsilon(I))}$. -/
theorem nonsplit_natCard_quotient_eq_pow_typeContribution (hdeg : Module.finrank K L = 2) (n : ℕ)
    (I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)) :
    Nat.card (mainOrder K 𝒪[L] n ⧸ I.1) =
      (Nat.card 𝓀[K]) ^ nonsplitTypeContribution K L (nonsplitIdealType I) := by
  obtain ⟨pb, hdim⟩ := nonsplitExistsPowerBasis K L hdeg
  let α := (principalGenerators_nonempty I).some
  have hα : α ∈ principalGenerators I.1 := (principalGenerators_nonempty I).some_mem
  have hval : IsDiscreteValuationRing.addVal 𝒪[L] (α : 𝒪[L]) = (nonsplitIdealType I : ℕ∞) :=
    (coe_nonsplitIdealType_eq_of_mem_principalGenerators I hα).symm
  rw [← (hα : Ideal.span {α} = I.1), natCard_mainOrder_quotient_span_eq_ambient pb hdim n α
      (nonsplit_mem_nonZeroDivisors_of_mem_principalGenerators I hα),
    span_singleton_eq_maximalIdeal_pow hval,
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow,
    TauCeti.natCard_residueField K L, ← pow_mul, nonsplitTypeContribution_def]

/-- Complex Dirichlet summand formula in the nonsplit case:
$[\mathcal{O}_n : I]^{-s} = q^{-c(\varepsilon(I)) s}$. -/
theorem nonsplit_cpow_quotient_inv_eq (hdeg : Module.finrank K L = 2) (n : ℕ)
    (I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)) (s : ℂ) :
    ((Nat.card (mainOrder K 𝒪[L] n ⧸ I.1) : ℂ) ^ s)⁻¹ =
      (Nat.card 𝓀[K] : ℂ) ^ (-(nonsplitTypeContribution K L (nonsplitIdealType I) : ℂ) * s) := by
  rw [nonsplit_natCard_quotient_eq_pow_typeContribution hdeg n I]
  exact cpow_natCast_pow_inv_eq Nat.card_pos _ s

/-- In a quadratic extension $L/K$, the principal ideal generated by any nonzero element of
$\mathcal{O}_n$ has finite index in $\mathcal{O}_n$. -/
theorem nonsplit_span_mem_finiteIndexPrincipalIdeals (hdeg : Module.finrank K L = 2) {n : ℕ}
    {α : mainOrder K 𝒪[L] n} (hα : (α : 𝒪[L]) ≠ 0) :
    Ideal.span {α} ∈ finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n) := by
  obtain ⟨pb, hdim⟩ := nonsplitExistsPowerBasis K L hdeg
  let k : ℕ := (IsDiscreteValuationRing.addVal 𝒪[L] (α : 𝒪[L])).toNat
  have hk : IsDiscreteValuationRing.addVal 𝒪[L] (α : 𝒪[L]) = (k : ℕ∞) :=
    (ENat.natCast_toNat (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hα)).symm
  refine ⟨Nat.finite_of_card_ne_zero ?_, ⟨⟨α, rfl⟩⟩⟩
  rw [natCard_mainOrder_quotient_span_eq_ambient pb hdim n α (mem_nonZeroDivisors_of_ne_zero hα),
    span_singleton_eq_maximalIdeal_pow hk,
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow k]
  exact (pow_pos (Nat.card_pos (α := 𝓀[L])) k).ne'

end NonsplitContribution

section SplitContribution

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Sharp quotient cardinality formula in the split case: for every finite-index principal ideal
$I \in \mathfrak{P}_n$, $[\mathcal{O}_n : I] = q^{c(\varepsilon(I))}$. -/
theorem split_natCard_quotient_eq_pow_typeContribution (n : ℕ)
    (I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) :
    Nat.card (mainOrder K (𝒪[K] × 𝒪[K]) n ⧸ I.1) =
      (Nat.card 𝓀[K]) ^ splitTypeContribution (splitIdealType I) := by
  let α := (principalGenerators_nonempty I).some
  have hα : α ∈ principalGenerators I.1 := (principalGenerators_nonempty I).some_mem
  have htype := coe_splitIdealType_eq_of_mem_principalGenerators I hα
  rw [← (hα : Ideal.span {α} = I.1), natCard_mainOrder_quotient_span_eq_ambient (splitPowerBasis K)
      (splitPowerBasis_dim K) n α (split_mem_nonZeroDivisors_of_mem_principalGenerators I hα),
    natCard_splitAmbient_quotient_span (congrArg Prod.fst htype).symm
      (congrArg Prod.snd htype).symm, splitTypeContribution_def]

/-- Complex Dirichlet summand formula in the split case:
$[\mathcal{O}_n : I]^{-s} = q^{-c(\varepsilon(I)) s}$. -/
theorem split_cpow_quotient_inv_eq (n : ℕ)
    (I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) (s : ℂ) :
    ((Nat.card (mainOrder K (𝒪[K] × 𝒪[K]) n ⧸ I.1) : ℂ) ^ s)⁻¹ =
      (Nat.card 𝓀[K] : ℂ) ^ (-(splitTypeContribution (splitIdealType I) : ℂ) * s) := by
  rw [split_natCard_quotient_eq_pow_typeContribution K n I]
  exact cpow_natCast_pow_inv_eq Nat.card_pos _ s

variable {K} in
/-- In the split quadratic algebra $\mathcal{O}_K \times \mathcal{O}_K$, the principal ideal
generated by any element of $\mathcal{O}_n$ with both coordinates nonzero has finite index. -/
theorem split_span_mem_finiteIndexPrincipalIdeals {n : ℕ}
    {α : mainOrder K (𝒪[K] × 𝒪[K]) n}
    (hα₁ : (α : 𝒪[K] × 𝒪[K]).1 ≠ 0) (hα₂ : (α : 𝒪[K] × 𝒪[K]).2 ≠ 0) :
    Ideal.span {α} ∈ finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n) := by
  have hα_nzd : (α : 𝒪[K] × 𝒪[K]) ∈ nonZeroDivisors (𝒪[K] × 𝒪[K]) := by
    rw [mem_nonZeroDivisors_iff]
    have hr : ∀ z : 𝒪[K] × 𝒪[K], z * (α : 𝒪[K] × 𝒪[K]) = 0 → z = 0 :=
      fun ⟨z₁, z₂⟩ hz ↦ Prod.ext
        ((mul_eq_zero.mp (congrArg Prod.fst hz)).resolve_right hα₁)
        ((mul_eq_zero.mp (congrArg Prod.snd hz)).resolve_right hα₂)
    exact ⟨fun z hz ↦ hr z (mul_comm _ z ▸ hz), hr⟩
  let ω₁ : ℕ := (IsDiscreteValuationRing.addVal 𝒪[K] (α : 𝒪[K] × 𝒪[K]).1).toNat
  let ω₂ : ℕ := (IsDiscreteValuationRing.addVal 𝒪[K] (α : 𝒪[K] × 𝒪[K]).2).toNat
  have h₁ : IsDiscreteValuationRing.addVal 𝒪[K] (α : 𝒪[K] × 𝒪[K]).1 = (ω₁ : ℕ∞) :=
    (ENat.natCast_toNat (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hα₁)).symm
  have h₂ : IsDiscreteValuationRing.addVal 𝒪[K] (α : 𝒪[K] × 𝒪[K]).2 = (ω₂ : ℕ∞) :=
    (ENat.natCast_toNat (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hα₂)).symm
  refine ⟨Nat.finite_of_card_ne_zero ?_, ⟨⟨α, rfl⟩⟩⟩
  rw [natCard_mainOrder_quotient_span_eq_ambient (splitPowerBasis K) (splitPowerBasis_dim K) n α
      hα_nzd, natCard_splitAmbient_quotient_span h₁ h₂]
  exact (pow_pos (Nat.card_pos (α := 𝓀[K])) (ω₁ + ω₂)).ne'

end SplitContribution

local instance instFactPrimeThreePT : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The finite-index principal ideal $I = (3, 1)\mathcal{O}_0$ of
$\mathcal{O}_0 = \mathcal{O}_{\mathbb{Q}_3} \times \mathcal{O}_{\mathbb{Q}_3}$ over
$K = \mathbb{Q}_3$. -/
noncomputable def padicThreeSplitCounterexampleIdeal :
    finiteIndexPrincipalIdeals (mainOrder ℚ_[3] (𝒪[ℚ_[3]] × 𝒪[ℚ_[3]]) 0) :=
  let α₀ : mainOrder ℚ_[3] (𝒪[ℚ_[3]] × 𝒪[ℚ_[3]]) 0 :=
    ⟨((3 : 𝒪[ℚ_[3]]), (1 : 𝒪[ℚ_[3]])), by simp⟩
  ⟨Ideal.span {α₀}, split_span_mem_finiteIndexPrincipalIdeals
    (TauCeti.Padic.irreducible_natCast_self 3).ne_zero one_ne_zero⟩

/-- Concrete triadic counterexample to the literal negative-exponent typo
$[\mathcal{O}_n : I] = q^{-c(\varepsilon(I))}$ on $K = \mathbb{Q}_3$, $n = 0$,
$\mathcal{O}_0 = \mathcal{O}_{\mathbb{Q}_3} \times \mathcal{O}_{\mathbb{Q}_3}$, and
$I = (3, 1)\mathcal{O}_0$: here $[\mathcal{O}_0 : I] = 3$, whereas $q^{-c(\varepsilon(I))} =
3^{-1} = 1/3$. -/
theorem contribution_sign_typo_counterexample_padic_three :
    (Nat.card (mainOrder ℚ_[3] (𝒪[ℚ_[3]] × 𝒪[ℚ_[3]]) 0 ⧸
        padicThreeSplitCounterexampleIdeal.1) : ℚ) ≠
      (Nat.card 𝓀[ℚ_[3]] : ℚ) ^
        (-(splitTypeContribution (splitIdealType padicThreeSplitCounterexampleIdeal) : ℤ)) := by
  let α₀ : mainOrder ℚ_[3] (𝒪[ℚ_[3]] × 𝒪[ℚ_[3]]) 0 :=
    ⟨((3 : 𝒪[ℚ_[3]]), (1 : 𝒪[ℚ_[3]])), by simp⟩
  have hα₀ : α₀ ∈ principalGenerators padicThreeSplitCounterexampleIdeal.1 := rfl
  have hv3 : IsDiscreteValuationRing.addVal 𝒪[ℚ_[3]] (3 : 𝒪[ℚ_[3]]) = (1 : ℕ∞) :=
    TauCeti.IsDiscreteValuationRing.addVal_eq_one_iff_irreducible.mpr
      (TauCeti.Padic.irreducible_natCast_self 3)
  have htype : splitIdealType padicThreeSplitCounterexampleIdeal = (1, 0) := by
    have h := coe_splitIdealType_eq_of_mem_principalGenerators
      padicThreeSplitCounterexampleIdeal hα₀
    have h1 : ((splitIdealType padicThreeSplitCounterexampleIdeal).1 : ℕ∞) = (1 : ℕ∞) := by
      simpa [α₀, splitElemType_def, hv3] using congrArg Prod.fst h
    have h2 : ((splitIdealType padicThreeSplitCounterexampleIdeal).2 : ℕ∞) = ((0 : ℕ) : ℕ∞) := by
      simpa [α₀, splitElemType_def] using congrArg Prod.snd h
    exact Prod.ext (Nat.cast_injective h1) (Nat.cast_injective h2)
  rw [split_natCard_quotient_eq_pow_typeContribution ℚ_[3] 0 padicThreeSplitCounterexampleIdeal,
    htype, splitTypeContribution_def, Padic.natCard_residueField 3]
  norm_num

end TypeContribution

end Papers.arxiv_2402_08007
