module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Orbits of the hyperoctahedral
   group as Euclidean designs", arXiv:2406.04023, https://arxiv.org/abs/2406.04023. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04023.Defs
public import Papers.arxiv_2406_04023.HarmonicCriteria

/-!
# Explicit Bases for $\mathrm{FEvenHarm}_2(\mathbb{R}^n)$ and $\mathrm{FEvenHarm}_4(\mathbb{R}^n)$

Formalizes monotone variable embeddings `embedMonotone` ($f \mapsto f^g$ for $g \in S_{n, j}$),
cardinality $|S_{n, j}| = \binom{n}{j}$ (`card_strictMonoEmb`), harmonicity and full evenness of
the explicit generators $f_{4,2}, f_{6,2}, f_{6,3}, f_{8,2}, f_{8,3,1}, f_{8,3,2}, f_{8,4}$,
skew-symmetry of $f_{6,2}, f_{8,3,1}, f_{8,3,2}$, and explicit bases $F_2, F_4$ of
$\mathrm{FEvenHarm}_s(\mathbb{R}^n)$ for $s = 2, 4$ (`basisFEvenHarm2`, `basisFEvenHarm4`) from
Section 2 (`main.tex` lines 542–575) of Béla Bajnok, *Orbits of the hyperoctahedral group as
Euclidean designs* (`arXiv:2406.04023v1`).

## Main declarations

* `Papers.«arxiv-2406.04023».pderiv_embedMonotone_apply`,
  `Papers.«arxiv-2406.04023».pderiv_embedMonotone_of_not_mem_range`,
  `Papers.«arxiv-2406.04023».laplacian_embedMonotone`,
  `Papers.«arxiv-2406.04023».isHomogeneous_embedMonotone`,
  `Papers.«arxiv-2406.04023».embedMonotone_mem_harmonicSubmodule`,
  `Papers.«arxiv-2406.04023».polyCoordRefl_embedMonotone_apply`,
  `Papers.«arxiv-2406.04023».polyCoordRefl_embedMonotone_of_not_mem_range`,
  `Papers.«arxiv-2406.04023».embedMonotone_isFullyEvenPoly`,
  `Papers.«arxiv-2406.04023».polyCoordTransp_embedMonotone_apply`,
  `Papers.«arxiv-2406.04023».card_strictMonoEmb`
* `Papers.«arxiv-2406.04023».polyF42_mem_harmonicSubmodule`,
  `Papers.«arxiv-2406.04023».polyF62_mem_harmonicSubmodule`,
  `Papers.«arxiv-2406.04023».polyF63_mem_harmonicSubmodule`,
  `Papers.«arxiv-2406.04023».polyF82_mem_harmonicSubmodule`,
  `Papers.«arxiv-2406.04023».polyF831_mem_harmonicSubmodule`,
  `Papers.«arxiv-2406.04023».polyF832_mem_harmonicSubmodule`,
  `Papers.«arxiv-2406.04023».polyF84_mem_harmonicSubmodule`
* `Papers.«arxiv-2406.04023».polyF42_isFullyEvenPoly`,
  `Papers.«arxiv-2406.04023».polyF62_isFullyEvenPoly`,
  `Papers.«arxiv-2406.04023».polyF63_isFullyEvenPoly`,
  `Papers.«arxiv-2406.04023».polyF82_isFullyEvenPoly`,
  `Papers.«arxiv-2406.04023».polyF831_isFullyEvenPoly`,
  `Papers.«arxiv-2406.04023».polyF832_isFullyEvenPoly`,
  `Papers.«arxiv-2406.04023».polyF84_isFullyEvenPoly`
* `Papers.«arxiv-2406.04023».polyCoordTransp_polyF62`,
  `Papers.«arxiv-2406.04023».polyCoordTransp_polyF831`,
  `Papers.«arxiv-2406.04023».polyCoordTransp_polyF832`
* `Papers.«arxiv-2406.04023».basisFEvenHarm2`,
  `Papers.«arxiv-2406.04023».coe_basisFEvenHarm2_apply`,
  `Papers.«arxiv-2406.04023».basisFEvenHarm4`,
  `Papers.«arxiv-2406.04023».coe_basisFEvenHarm4_apply`

## Source correspondence

* `main.tex`:
  * Section 2 (lines 542–575): `card_strictMonoEmb`, `basisFEvenHarm2`, `basisFEvenHarm4`,
    and harmonicity / full-evenness / transposition skew-symmetry of $f_{4,2}, f_{6,2}, f_{6,3},
    f_{8,2}, f_{8,3,1}, f_{8,3,2}, f_{8,4}$.

## Formalization notes

None.
-/


public section

namespace Papers.arxiv_2406_04023

open MvPolynomial Finset
open scoped BigOperators Matrix


/-! ### 1. Monotone Variable Embeddings and Preservation Properties -/

private lemma mapDomain_apply_of_injective {α β M : Type*} [AddCommMonoid M]
    {f : α → β} (hf : Function.Injective f) (v : α →₀ M) (a : α) :
    v.mapDomain f (f a) = v a := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [hf.ne hba]
  · intro ha
    simp

private lemma mapDomain_apply_of_notMem_range {α β M : Type*} [AddCommMonoid M]
    {f : α → β} (v : α →₀ M) {b : β} (hb : b ∉ Set.range f) :
    v.mapDomain f b = 0 := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hne : f a ≠ b := fun h ↦ hb ⟨a, h⟩
  simp [hne]

private lemma mapDomain_sub_single_of_injective {j n : ℕ} {g : Fin j → Fin n}
    (hg : Function.Injective g) (m : Fin j →₀ ℕ) (a : Fin j) :
    (m - Finsupp.single a 1).mapDomain g = m.mapDomain g - Finsupp.single (g a) 1 := by
  ext i
  simp only [Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases hi : ∃ b : Fin j, g b = i
  · rcases hi with ⟨b, rfl⟩
    rw [mapDomain_apply_of_injective hg, mapDomain_apply_of_injective hg]
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, hg.eq_iff]
  · have hnot : ∀ b : Fin j, g b ≠ i := fun b hb ↦ hi ⟨b, hb⟩
    have hnot_range : i ∉ Set.range g := by simpa [Set.mem_range] using hnot
    rw [mapDomain_apply_of_notMem_range _ hnot_range, mapDomain_apply_of_notMem_range _ hnot_range]
    simp [hnot a]

private lemma embedMonotone_eq_rename {n j : ℕ} (f : MvPolynomial (Fin j) ℝ)
    (g : StrictMonoEmb n j) :
    embedMonotone f g = MvPolynomial.rename g.1 f := rfl

private lemma polyCoordRefl_eq_linearSubst {n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    polyCoordRefl i f =
      MvPolynomial.linearSubst (coordRefl i : Matrix (Fin n) (Fin n) ℝ)ᵀ f := rfl

private lemma polyCoordRefl_add {n : ℕ} (i : Fin n) (p q : MvPolynomial (Fin n) ℝ) :
    polyCoordRefl i (p + q) = polyCoordRefl i p + polyCoordRefl i q := by
  rw [polyCoordRefl_eq_linearSubst, polyCoordRefl_eq_linearSubst, polyCoordRefl_eq_linearSubst,
    map_add]

private lemma polyCoordRefl_sub {n : ℕ} (i : Fin n) (p q : MvPolynomial (Fin n) ℝ) :
    polyCoordRefl i (p - q) = polyCoordRefl i p - polyCoordRefl i q := by
  rw [polyCoordRefl_eq_linearSubst, polyCoordRefl_eq_linearSubst, polyCoordRefl_eq_linearSubst,
    map_sub]

private lemma polyCoordRefl_mul {n : ℕ} (i : Fin n) (p q : MvPolynomial (Fin n) ℝ) :
    polyCoordRefl i (p * q) = polyCoordRefl i p * polyCoordRefl i q := by
  rw [polyCoordRefl_eq_linearSubst, polyCoordRefl_eq_linearSubst, polyCoordRefl_eq_linearSubst,
    map_mul]

private lemma polyCoordRefl_ofNat {n : ℕ} (i : Fin n) (d : ℕ) [d.AtLeastTwo] :
    polyCoordRefl i (no_index (OfNat.ofNat d) : MvPolynomial (Fin n) ℝ) = OfNat.ofNat d := by
  rw [polyCoordRefl_eq_linearSubst, map_ofNat]

private lemma polyF42_eq :
    polyF42 = X 0 ^ 4 - 6 * X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4 := rfl

private lemma polyF62_eq :
    polyF62 = X 0 ^ 6 - 15 * X 0 ^ 4 * X 1 ^ 2 + 15 * X 0 ^ 2 * X 1 ^ 4 - X 1 ^ 6 := rfl

private lemma polyF63_eq :
    polyF63 =
      2 * (X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6) -
        15 * (X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 + X 0 ^ 4 * X 2 ^ 2 +
              X 0 ^ 2 * X 2 ^ 4 + X 1 ^ 4 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 4) +
        180 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 := rfl

private lemma polyF82_eq :
    polyF82 =
      X 0 ^ 8 - 28 * X 0 ^ 6 * X 1 ^ 2 + 70 * X 0 ^ 4 * X 1 ^ 4 -
        28 * X 0 ^ 2 * X 1 ^ 6 + X 1 ^ 8 := rfl

private lemma polyF831_eq :
    polyF831 =
      X 0 ^ 8 - X 1 ^ 8 +
        14 * (X 0 ^ 2 * X 1 ^ 6 + X 1 ^ 6 * X 2 ^ 2) -
        14 * (X 0 ^ 6 * X 1 ^ 2 + X 0 ^ 6 * X 2 ^ 2) +
        210 * X 0 ^ 4 * X 1 ^ 2 * X 2 ^ 2 -
        210 * X 0 ^ 2 * X 1 ^ 4 * X 2 ^ 2 := rfl

private lemma polyF832_eq :
    polyF832 =
      X 0 ^ 8 - X 2 ^ 8 +
        14 * (X 0 ^ 2 * X 2 ^ 6 + X 1 ^ 2 * X 2 ^ 6) -
        14 * (X 0 ^ 6 * X 2 ^ 2 + X 0 ^ 6 * X 1 ^ 2) +
        210 * X 0 ^ 4 * X 1 ^ 2 * X 2 ^ 2 -
        210 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 4 := rfl

private lemma polyF84_eq :
    polyF84 =
      3 * (X 0 ^ 8 + X 1 ^ 8 + X 2 ^ 8 + X 3 ^ 8) -
        28 * (X 0 ^ 6 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 6 + X 0 ^ 6 * X 2 ^ 2 + X 0 ^ 2 * X 2 ^ 6 +
              X 0 ^ 6 * X 3 ^ 2 + X 0 ^ 2 * X 3 ^ 6 + X 1 ^ 6 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 6 +
              X 1 ^ 6 * X 3 ^ 2 + X 1 ^ 2 * X 3 ^ 6 + X 2 ^ 6 * X 3 ^ 2 + X 2 ^ 2 * X 3 ^ 6) +
        210 * (X 0 ^ 4 * X 1 ^ 2 * X 2 ^ 2 + X 0 ^ 2 * X 1 ^ 4 * X 2 ^ 2 +
               X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 4 + X 0 ^ 4 * X 1 ^ 2 * X 3 ^ 2 +
               X 0 ^ 2 * X 1 ^ 4 * X 3 ^ 2 + X 0 ^ 2 * X 1 ^ 2 * X 3 ^ 4 +
               X 0 ^ 4 * X 2 ^ 2 * X 3 ^ 2 + X 0 ^ 2 * X 2 ^ 4 * X 3 ^ 2 +
               X 0 ^ 2 * X 2 ^ 2 * X 3 ^ 4 + X 1 ^ 4 * X 2 ^ 2 * X 3 ^ 2 +
               X 1 ^ 2 * X 2 ^ 4 * X 3 ^ 2 + X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 4) -
        3780 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 2 := rfl

/-- Partial differentiation along $g(a)$ commutes with `embedMonotone _ g`. -/
theorem pderiv_embedMonotone_apply {n j : ℕ} (f : MvPolynomial (Fin j) ℝ) (g : StrictMonoEmb n j)
    (a : Fin j) :
    pderiv (g.1 a) (embedMonotone f g) = embedMonotone (pderiv a f) g := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    change (pderiv (g.1 a)) (rename g.1 (p + q)) = rename g.1 (pderiv a (p + q))
    simp only [map_add]
    exact congrArg₂ (· + ·) hp hq
  | monomial m c =>
    simp only [embedMonotone_eq_rename, rename_monomial, pderiv_monomial]
    rw [mapDomain_apply_of_injective g.2.injective,
      mapDomain_sub_single_of_injective g.2.injective]

/-- Partial differentiation along an index outside `Set.range g.1` annihilates
`embedMonotone f g`. -/
theorem pderiv_embedMonotone_of_not_mem_range {n j : ℕ} (f : MvPolynomial (Fin j) ℝ)
    (g : StrictMonoEmb n j) {i : Fin n} (hi : i ∉ Set.range g.1) :
    pderiv i (embedMonotone f g) = 0 := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    calc
      pderiv i (embedMonotone (p + q) g) =
          pderiv i (embedMonotone p g) + pderiv i (embedMonotone q g) := by
        change pderiv i (rename g.1 (p + q)) = pderiv i (rename g.1 p) + pderiv i (rename g.1 q)
        simp only [map_add]
      _ = 0 + 0 := by rw [hp, hq]
      _ = 0 := add_zero 0
  | monomial m c =>
    simp only [embedMonotone_eq_rename, rename_monomial, pderiv_monomial]
    rw [mapDomain_apply_of_notMem_range m hi, Nat.cast_zero, mul_zero, monomial_zero]

/-- The Laplacian commutes with `embedMonotone _ g`. -/
theorem laplacian_embedMonotone {n j : ℕ} (f : MvPolynomial (Fin j) ℝ) (g : StrictMonoEmb n j) :
    laplacian (embedMonotone f g) = embedMonotone (laplacian f) g := by
  classical
  rw [laplacian_apply, laplacian_apply]
  have hrhs : embedMonotone (∑ a : Fin j, pderiv a (pderiv a f)) g =
      ∑ a : Fin j, rename g.1 (pderiv a (pderiv a f)) :=
    map_sum (rename g.1) _ _
  rw [hrhs]
  have hsplit : (Finset.univ : Finset (Fin n)) =
      (Finset.univ.image g.1) ∪ ((Finset.univ : Finset (Fin n)) \ Finset.univ.image g.1) := by
    ext i
    simp
  rw [hsplit, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_image
    (fun _ _ _ _ h ↦ g.2.injective h)]
  have hzero : ∑ i ∈ (Finset.univ : Finset (Fin n)) \ Finset.univ.image g.1,
      pderiv i (pderiv i (embedMonotone f g)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hnot : i ∉ Set.range g.1 := by
      simpa using (Finset.mem_sdiff.mp hi).2
    rw [pderiv_embedMonotone_of_not_mem_range f g hnot, map_zero]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [pderiv_embedMonotone_apply, pderiv_embedMonotone_apply]
  rfl

/-- `embedMonotone` preserves homogeneity. -/
theorem isHomogeneous_embedMonotone {n j s : ℕ} {f : MvPolynomial (Fin j) ℝ}
    (hf : f.IsHomogeneous s) (g : StrictMonoEmb n j) :
    (embedMonotone f g).IsHomogeneous s :=
  hf.rename_isHomogeneous

/-- `embedMonotone` maps `harmonicSubmodule (Fin j) ℝ s` into `harmonicSubmodule (Fin n) ℝ s`. -/
theorem embedMonotone_mem_harmonicSubmodule {n j s : ℕ} {f : MvPolynomial (Fin j) ℝ}
    (hf : f ∈ harmonicSubmodule (Fin j) ℝ s) (g : StrictMonoEmb n j) :
    embedMonotone f g ∈ harmonicSubmodule (Fin n) ℝ s := by
  rw [mem_harmonicSubmodule_iff] at hf ⊢
  exact ⟨isHomogeneous_embedMonotone hf.1 g,
    by rw [laplacian_embedMonotone, hf.2, embedMonotone_eq_rename, map_zero]⟩

/-- Coordinate reflection $\rho_{g(a)}$ commutes with `embedMonotone _ g`. -/
theorem polyCoordRefl_embedMonotone_apply {n j : ℕ} (f : MvPolynomial (Fin j) ℝ)
    (g : StrictMonoEmb n j) (a : Fin j) :
    polyCoordRefl (g.1 a) (embedMonotone f g) = embedMonotone (polyCoordRefl a f) g := by
  have heq : (MvPolynomial.linearSubst (coordRefl (g.1 a)).1ᵀ).comp (MvPolynomial.rename g.1) =
      (MvPolynomial.rename g.1).comp (MvPolynomial.linearSubst (coordRefl a).1ᵀ) := by
    refine MvPolynomial.algHom_ext fun b ↦ ?_
    simp only [AlgHom.comp_apply, rename_X]
    change polyCoordRefl (g.1 a) (X (g.1 b)) = rename g.1 (polyCoordRefl a (X b))
    rw [polyCoordRefl_X, polyCoordRefl_X]
    by_cases hba : b = a
    · subst hba; simp
    · have hne : g.1 b ≠ g.1 a := fun h ↦ hba (g.2.injective h)
      simp [hba, hne]
  exact AlgHom.congr_fun heq f

/-- Coordinate reflection $\rho_i$ fixes `embedMonotone f g` when $i \notin \mathrm{range}(g)$. -/
theorem polyCoordRefl_embedMonotone_of_not_mem_range {n j : ℕ} (f : MvPolynomial (Fin j) ℝ)
    (g : StrictMonoEmb n j) {i : Fin n} (hi : i ∉ Set.range g.1) :
    polyCoordRefl i (embedMonotone f g) = embedMonotone f g := by
  have heq : (MvPolynomial.linearSubst (coordRefl i).1ᵀ).comp (MvPolynomial.rename g.1) =
      MvPolynomial.rename g.1 := by
    refine MvPolynomial.algHom_ext fun b ↦ ?_
    simp only [AlgHom.comp_apply, rename_X]
    change polyCoordRefl i (X (g.1 b)) = X (g.1 b)
    rw [polyCoordRefl_X, ite_eq_right_iff]
    intro h
    exact absurd ⟨b, h⟩ hi
  exact AlgHom.congr_fun heq f

/-- `embedMonotone` preserves `IsFullyEvenPoly`. -/
theorem embedMonotone_isFullyEvenPoly {n j : ℕ} {f : MvPolynomial (Fin j) ℝ}
    (hf : IsFullyEvenPoly f) (g : StrictMonoEmb n j) :
    IsFullyEvenPoly (embedMonotone f g) := by
  intro i
  by_cases hi : i ∈ Set.range g.1
  · rcases hi with ⟨a, rfl⟩
    rw [polyCoordRefl_embedMonotone_apply, hf a]
  · exact polyCoordRefl_embedMonotone_of_not_mem_range f g hi

/-- Coordinate transposition $\sigma_{g(a), g(b)}$ commutes with `embedMonotone _ g`. -/
theorem polyCoordTransp_embedMonotone_apply {n j : ℕ} (f : MvPolynomial (Fin j) ℝ)
    (g : StrictMonoEmb n j) (a b : Fin j) :
    polyCoordTransp (g.1 a) (g.1 b) (embedMonotone f g) =
      embedMonotone (polyCoordTransp a b f) g := by
  rw [polyCoordTransp_eq_rename, polyCoordTransp_eq_rename, embedMonotone_eq_rename,
    embedMonotone_eq_rename, ← AlgHom.comp_apply, ← AlgHom.comp_apply, rename_comp_rename,
    rename_comp_rename]
  refine AlgHom.congr_fun (congrArg MvPolynomial.rename ?_) f
  funext c
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  by_cases hca : c = a
  · subst hca
    simp
  · by_cases hcb : c = b
    · subst hcb
      simp [hca, g.2.injective.eq_iff]
    · have h1 : g.1 c ≠ g.1 a := fun h ↦ hca (g.2.injective h)
      have h2 : g.1 c ≠ g.1 b := fun h ↦ hcb (g.2.injective h)
      simp [hca, hcb, h1, h2]

/-- Cardinality of $S_{n, j}$: $|S_{n, j}| = \binom{n}{j}$. -/
theorem card_strictMonoEmb (n j : ℕ) :
    Nat.card (StrictMonoEmb n j) = Nat.choose n j := by
  classical
  let e : StrictMonoEmb n j ≃ { s : Finset (Fin n) // s.card = j } :=
    { toFun := fun g ↦ ⟨Finset.univ.image g.1, by
        rw [Finset.card_image_of_injective _ g.2.injective, Finset.card_fin]⟩
      invFun := fun s ↦ ⟨s.1.orderEmbOfFin s.2, (s.1.orderEmbOfFin s.2).strictMono⟩
      left_inv := fun g ↦ by
        apply Subtype.ext
        funext a
        have himg : (Finset.univ.image g.1).orderEmbOfFin
            (by rw [Finset.card_image_of_injective _ g.2.injective, Finset.card_fin]) =
            OrderEmbedding.ofStrictMono g.1 g.2 := by
          apply (Finset.orderEmbOfFin_unique' _ _).symm
          intro b
          exact Finset.mem_image_of_mem g.1 (Finset.mem_univ b)
        exact congrFun (congrArg DFunLike.coe himg) a
      right_inv := fun s ↦
        Subtype.ext (by ext x; simp) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilter : (Finset.univ.filter fun s : Finset (Fin n) ↦ s.card = j) =
      (Finset.univ : Finset (Fin n)).powersetCard j := by
    ext s
    simp
  rw [hfilter, Finset.card_powersetCard, Finset.card_fin]

/-! ### 2. Harmonicity, Full Evenness, and Skew-Symmetry of the Explicit Generators -/

private lemma pderiv_X_pow {m : ℕ} (i k : Fin m) (d : ℕ) :
    pderiv i ((X k : MvPolynomial (Fin m) ℝ) ^ d) =
      if k = i then (d : MvPolynomial (Fin m) ℝ) * X i ^ (d - 1) else 0 := by
  by_cases hki : k = i
  · subst hki
    rw [pderiv_pow, pderiv_X_self]
    simp
  · rw [pderiv_pow, pderiv_X_of_ne hki]
    simp [hki]

private lemma pderiv_ofNat {m : ℕ} (i : Fin m) (d : ℕ) [d.AtLeastTwo] :
    pderiv i (no_index (OfNat.ofNat d) : MvPolynomial (Fin m) ℝ) = 0 := by
  change pderiv i ((d : ℕ) : MvPolynomial (Fin m) ℝ) = 0
  exact Derivation.map_natCast _ d

private lemma pderiv_ofNat_mul {m : ℕ} (i : Fin m) (d : ℕ) [d.AtLeastTwo]
    (p : MvPolynomial (Fin m) ℝ) :
    pderiv i (no_index (OfNat.ofNat d) * p) = OfNat.ofNat d * pderiv i p := by
  rw [pderiv_mul, pderiv_ofNat, zero_mul, zero_add]

private lemma polyCoordRefl_X_pow {m : ℕ} (i k : Fin m) (d : ℕ) :
    polyCoordRefl i ((X k : MvPolynomial (Fin m) ℝ) ^ d) =
      if k = i then (-X i) ^ d else X k ^ d := by
  rw [polyCoordRefl_eq_linearSubst, map_pow]
  change polyCoordRefl i (X k) ^ d = _
  rw [polyCoordRefl_X]
  split_ifs <;> rfl

/-- `polyF42` belongs to `harmonicSubmodule (Fin 2) ℝ 4`. -/
theorem polyF42_mem_harmonicSubmodule :
    polyF42 ∈ harmonicSubmodule (Fin 2) ℝ 4 := by
  refine mem_harmonicSubmodule_iff.mpr ⟨?_, ?_⟩
  · have hx0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 0
    have hx1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 1
    exact ((hx0.pow 4).sub ((hx0.pow 2).C_mul 6 |>.mul (hx1.pow 2))).add (hx1.pow 4)
  · rw [laplacian_apply, Fin.sum_univ_two, polyF42_eq]
    simp only [map_neg, map_sub, map_add, pderiv_mul, pderiv_ofNat,
      Derivation.map_natCast, pderiv_X_pow, Fin.isValue, zero_mul, mul_zero, add_zero,
      zero_add, zero_sub, ↓reduceIte, one_ne_zero, zero_ne_one]
    ring

/-- `polyF62` belongs to `harmonicSubmodule (Fin 2) ℝ 6`. -/
theorem polyF62_mem_harmonicSubmodule :
    polyF62 ∈ harmonicSubmodule (Fin 2) ℝ 6 := by
  refine mem_harmonicSubmodule_iff.mpr ⟨?_, ?_⟩
  · have hx0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 0
    have hx1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 1
    exact (((hx0.pow 6).sub ((hx0.pow 4).C_mul 15 |>.mul (hx1.pow 2))).add
      ((hx0.pow 2).C_mul 15 |>.mul (hx1.pow 4))).sub (hx1.pow 6)
  · rw [laplacian_apply, Fin.sum_univ_two, polyF62_eq]
    simp only [map_neg, map_sub, map_add, pderiv_mul, pderiv_ofNat,
      Derivation.map_natCast, pderiv_X_pow, Fin.isValue, zero_mul, mul_zero, add_zero, sub_zero,
      zero_add, zero_sub, ↓reduceIte, one_ne_zero, zero_ne_one]
    ring

/-- `polyF63` belongs to `harmonicSubmodule (Fin 3) ℝ 6`. -/
theorem polyF63_mem_harmonicSubmodule :
    polyF63 ∈ harmonicSubmodule (Fin 3) ℝ 6 := by
  refine mem_harmonicSubmodule_iff.mpr ⟨?_, ?_⟩
  · have hx0 : (X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 0
    have hx1 : (X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 1
    have hx2 : (X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 2
    have h1 := ((hx0.pow 6).add (hx1.pow 6) |>.add (hx2.pow 6)).C_mul 2
    have h2 := (((hx0.pow 4).mul (hx1.pow 2)).add ((hx0.pow 2).mul (hx1.pow 4))
      |>.add ((hx0.pow 4).mul (hx2.pow 2)) |>.add ((hx0.pow 2).mul (hx2.pow 4))
      |>.add ((hx1.pow 4).mul (hx2.pow 2)) |>.add ((hx1.pow 2).mul (hx2.pow 4))).C_mul 15
    have h3 := (((hx0.pow 2).C_mul 180).mul (hx1.pow 2)).mul (hx2.pow 2)
    exact (h1.sub h2).add h3
  · rw [laplacian_apply, Fin.sum_univ_three, polyF63_eq]
    simp only [map_sub, map_add, pderiv_mul, pderiv_ofNat,
      Derivation.map_natCast, pderiv_X_pow, Fin.isValue, zero_mul, mul_zero, add_zero,
      zero_add, ↓reduceIte, one_ne_zero, zero_ne_one]
    simp
    ring

/-- `polyF82` belongs to `harmonicSubmodule (Fin 2) ℝ 8`. -/
theorem polyF82_mem_harmonicSubmodule :
    polyF82 ∈ harmonicSubmodule (Fin 2) ℝ 8 := by
  refine mem_harmonicSubmodule_iff.mpr ⟨?_, ?_⟩
  · have hx0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 0
    have hx1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 1
    exact ((((hx0.pow 8).sub ((hx0.pow 6).C_mul 28 |>.mul (hx1.pow 2))).add
      ((hx0.pow 4).C_mul 70 |>.mul (hx1.pow 4))).sub
      ((hx0.pow 2).C_mul 28 |>.mul (hx1.pow 6))).add (hx1.pow 8)
  · rw [laplacian_apply, Fin.sum_univ_two, polyF82_eq]
    simp only [map_neg, map_sub, map_add, pderiv_mul, pderiv_ofNat,
      Derivation.map_natCast, pderiv_X_pow, Fin.isValue, zero_mul, mul_zero, add_zero,
      zero_add, zero_sub, ↓reduceIte, one_ne_zero, zero_ne_one]
    ring

/-- `polyF831` belongs to `harmonicSubmodule (Fin 3) ℝ 8`. -/
theorem polyF831_mem_harmonicSubmodule :
    polyF831 ∈ harmonicSubmodule (Fin 3) ℝ 8 := by
  refine mem_harmonicSubmodule_iff.mpr ⟨?_, ?_⟩
  · have hx0 : (X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 0
    have hx1 : (X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 1
    have hx2 : (X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 2
    have h1 := (hx0.pow 8).sub (hx1.pow 8)
    have h2 := (((hx0.pow 2).mul (hx1.pow 6)).add ((hx1.pow 6).mul (hx2.pow 2))).C_mul 14
    have h3 := (((hx0.pow 6).mul (hx1.pow 2)).add ((hx0.pow 6).mul (hx2.pow 2))).C_mul 14
    have h4 := (((hx0.pow 4).C_mul 210).mul (hx1.pow 2)).mul (hx2.pow 2)
    have h5 := (((hx0.pow 2).C_mul 210).mul (hx1.pow 4)).mul (hx2.pow 2)
    exact (((h1.add h2).sub h3).add h4).sub h5
  · rw [laplacian_apply, Fin.sum_univ_three, polyF831_eq]
    simp only [map_neg, map_sub, map_add, pderiv_mul, pderiv_ofNat,
      Derivation.map_natCast, pderiv_X_pow, Fin.isValue, zero_mul, mul_zero, add_zero, sub_zero,
      zero_add, zero_sub, ↓reduceIte, one_ne_zero, zero_ne_one]
    simp
    ring

/-- `polyF832` belongs to `harmonicSubmodule (Fin 3) ℝ 8`. -/
theorem polyF832_mem_harmonicSubmodule :
    polyF832 ∈ harmonicSubmodule (Fin 3) ℝ 8 := by
  refine mem_harmonicSubmodule_iff.mpr ⟨?_, ?_⟩
  · have hx0 : (X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 0
    have hx1 : (X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 1
    have hx2 : (X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 2
    have h1 := (hx0.pow 8).sub (hx2.pow 8)
    have h2 := (((hx0.pow 2).mul (hx2.pow 6)).add ((hx1.pow 2).mul (hx2.pow 6))).C_mul 14
    have h3 := (((hx0.pow 6).mul (hx2.pow 2)).add ((hx0.pow 6).mul (hx1.pow 2))).C_mul 14
    have h4 := (((hx0.pow 4).C_mul 210).mul (hx1.pow 2)).mul (hx2.pow 2)
    have h5 := (((hx0.pow 2).C_mul 210).mul (hx1.pow 2)).mul (hx2.pow 4)
    exact (((h1.add h2).sub h3).add h4).sub h5
  · rw [laplacian_apply, Fin.sum_univ_three, polyF832_eq]
    simp only [map_neg, map_sub, map_add, pderiv_mul, pderiv_ofNat,
      Derivation.map_natCast, pderiv_X_pow, Fin.isValue, zero_mul, mul_zero, add_zero,
      zero_add, zero_sub, ↓reduceIte, one_ne_zero, zero_ne_one]
    simp
    ring

private lemma pderiv2_last (i : Fin 4) :
    pderiv i (pderiv i (3780 * (X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 2 *
      X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 2)) =
      3780 * (pderiv i (pderiv i (X 0 ^ 2)) * X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 2 +
        X 0 ^ 2 * pderiv i (pderiv i (X 1 ^ 2)) * X 2 ^ 2 * X 3 ^ 2 +
        X 0 ^ 2 * X 1 ^ 2 * pderiv i (pderiv i (X 2 ^ 2)) * X 3 ^ 2 +
        X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 * pderiv i (pderiv i (X 3 ^ 2))) := by
  have hassoc : (3780 : MvPolynomial (Fin 4) ℝ) * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 2 =
      3780 * ((X 0 ^ 2 * X 1 ^ 2) * (X 2 ^ 2 * X 3 ^ 2)) := by ring
  rw [hassoc, pderiv_ofNat_mul, pderiv_ofNat_mul]
  simp only [pderiv_mul, map_add, pderiv_X_pow, Fin.isValue]
  fin_cases i <;> simp <;> ring

private lemma pderiv2_mul_step (i : Fin 4) (P Q : MvPolynomial (Fin 4) ℝ) :
    pderiv i (pderiv i (P * Q)) =
      pderiv i (pderiv i P) * Q + 2 * pderiv i P * pderiv i Q + P * pderiv i (pderiv i Q) := by
  simp only [pderiv_mul, map_add]
  ring

private lemma pderiv0_polyF84 :
    pderiv (0 : Fin 4) (pderiv 0 polyF84) =
      C 168 * X 0 ^ 6 - C 840 * X 0 ^ 4 * (X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2) -
      C 56 * (X 1 ^ 6 + X 2 ^ 6 + X 3 ^ 6) +
      C 2520 * X 0 ^ 2 * (X 1 ^ 2 * X 2 ^ 2 + X 1 ^ 2 * X 3 ^ 2 + X 2 ^ 2 * X 3 ^ 2) +
      C 420 * (X 1 ^ 4 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 4 + X 1 ^ 4 * X 3 ^ 2 +
        X 1 ^ 2 * X 3 ^ 4 + X 2 ^ 4 * X 3 ^ 2 + X 2 ^ 2 * X 3 ^ 4) -
      C 7560 * X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 2 := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  rw [polyF84_eq]
  simp only [map_sub, map_add, pderiv_ofNat_mul, pderiv2_last]
  simp only [pderiv2_mul_step, Fin.isValue]
  simp only [pderiv_mul, pderiv_ofNat, pderiv_X_pow, map_zero, Nat.reduceSub,
    Nat.cast_ofNat, ↓reduceIte, h01.symm, h02.symm, h03.symm, zero_mul, mul_zero, add_zero,
    map_ofNat]
  generalize (X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x0,
    (X (1 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x1,
    (X (2 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x2,
    (X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x3
  ring

private lemma pderiv1_polyF84 :
    pderiv (1 : Fin 4) (pderiv 1 polyF84) =
      C 168 * X 1 ^ 6 - C 840 * X 1 ^ 4 * (X 0 ^ 2 + X 2 ^ 2 + X 3 ^ 2) -
      C 56 * (X 0 ^ 6 + X 2 ^ 6 + X 3 ^ 6) +
      C 2520 * X 1 ^ 2 * (X 0 ^ 2 * X 2 ^ 2 + X 0 ^ 2 * X 3 ^ 2 + X 2 ^ 2 * X 3 ^ 2) +
      C 420 * (X 0 ^ 4 * X 2 ^ 2 + X 0 ^ 2 * X 2 ^ 4 + X 0 ^ 4 * X 3 ^ 2 +
        X 0 ^ 2 * X 3 ^ 4 + X 2 ^ 4 * X 3 ^ 2 + X 2 ^ 2 * X 3 ^ 4) -
      C 7560 * X 0 ^ 2 * X 2 ^ 2 * X 3 ^ 2 := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  rw [polyF84_eq]
  simp only [map_sub, map_add, pderiv_ofNat_mul, pderiv2_last]
  simp only [pderiv2_mul_step, Fin.isValue]
  simp only [pderiv_mul, pderiv_ofNat, pderiv_X_pow, map_zero, Nat.reduceSub,
    Nat.cast_ofNat, ↓reduceIte, h01, h12.symm, h13.symm, zero_mul, mul_zero, add_zero,
    map_ofNat]
  generalize (X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x0,
    (X (1 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x1,
    (X (2 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x2,
    (X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x3
  ring

private lemma pderiv2_polyF84 :
    pderiv (2 : Fin 4) (pderiv 2 polyF84) =
      C 168 * X 2 ^ 6 - C 840 * X 2 ^ 4 * (X 0 ^ 2 + X 1 ^ 2 + X 3 ^ 2) -
      C 56 * (X 0 ^ 6 + X 1 ^ 6 + X 3 ^ 6) +
      C 2520 * X 2 ^ 2 * (X 0 ^ 2 * X 1 ^ 2 + X 0 ^ 2 * X 3 ^ 2 + X 1 ^ 2 * X 3 ^ 2) +
      C 420 * (X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 + X 0 ^ 4 * X 3 ^ 2 +
        X 0 ^ 2 * X 3 ^ 4 + X 1 ^ 4 * X 3 ^ 2 + X 1 ^ 2 * X 3 ^ 4) -
      C 7560 * X 0 ^ 2 * X 1 ^ 2 * X 3 ^ 2 := by
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  rw [polyF84_eq]
  simp only [map_sub, map_add, pderiv_ofNat_mul, pderiv2_last]
  simp only [pderiv2_mul_step, Fin.isValue]
  simp only [pderiv_mul, pderiv_ofNat, pderiv_X_pow, map_zero, Nat.reduceSub,
    Nat.cast_ofNat, ↓reduceIte, h02, h12, h23.symm, zero_mul, mul_zero, add_zero,
    map_ofNat]
  generalize (X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x0,
    (X (1 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x1,
    (X (2 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x2,
    (X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x3
  ring

private lemma pderiv3_polyF84 :
    pderiv (3 : Fin 4) (pderiv 3 polyF84) =
      C 168 * X 3 ^ 6 - C 840 * X 3 ^ 4 * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) -
      C 56 * (X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6) +
      C 2520 * X 3 ^ 2 * (X 0 ^ 2 * X 1 ^ 2 + X 0 ^ 2 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 2) +
      C 420 * (X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 + X 0 ^ 4 * X 2 ^ 2 +
        X 0 ^ 2 * X 2 ^ 4 + X 1 ^ 4 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 4) -
      C 7560 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 := by
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  rw [polyF84_eq]
  simp only [map_sub, map_add, pderiv_ofNat_mul, pderiv2_last]
  simp only [pderiv2_mul_step, Fin.isValue]
  simp only [pderiv_mul, pderiv_ofNat, pderiv_X_pow, map_zero, Nat.reduceSub,
    Nat.cast_ofNat, ↓reduceIte, h03, h13, h23, zero_mul, mul_zero, add_zero,
    map_ofNat]
  generalize (X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x0,
    (X (1 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x1,
    (X (2 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x2,
    (X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x3
  ring

private lemma laplacian_polyF84 : laplacian polyF84 = 0 := by
  rw [laplacian_apply, Fin.sum_univ_four, pderiv0_polyF84, pderiv1_polyF84,
    pderiv2_polyF84, pderiv3_polyF84]
  simp only [map_ofNat]
  generalize (X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x0,
    (X (1 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x1,
    (X (2 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x2,
    (X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ) = x3
  ring

/-- `polyF84` belongs to `harmonicSubmodule (Fin 4) ℝ 8`. -/
theorem polyF84_mem_harmonicSubmodule :
    polyF84 ∈ harmonicSubmodule (Fin 4) ℝ 8 := by
  refine mem_harmonicSubmodule_iff.mpr ⟨?_, laplacian_polyF84⟩
  have hx0 : (X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 0
  have hx1 : (X (1 : Fin 4) : MvPolynomial (Fin 4) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 1
  have hx2 : (X (2 : Fin 4) : MvPolynomial (Fin 4) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 2
  have hx3 : (X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 3
  have h1 := ((hx0.pow 8).add (hx1.pow 8) |>.add (hx2.pow 8) |>.add (hx3.pow 8)).C_mul 3
  have h2 := (((hx0.pow 6).mul (hx1.pow 2)).add ((hx0.pow 2).mul (hx1.pow 6))
    |>.add ((hx0.pow 6).mul (hx2.pow 2)) |>.add ((hx0.pow 2).mul (hx2.pow 6))
    |>.add ((hx0.pow 6).mul (hx3.pow 2)) |>.add ((hx0.pow 2).mul (hx3.pow 6))
    |>.add ((hx1.pow 6).mul (hx2.pow 2)) |>.add ((hx1.pow 2).mul (hx2.pow 6))
    |>.add ((hx1.pow 6).mul (hx3.pow 2)) |>.add ((hx1.pow 2).mul (hx3.pow 6))
    |>.add ((hx2.pow 6).mul (hx3.pow 2)) |>.add ((hx2.pow 2).mul (hx3.pow 6))).C_mul 28
  have h3 := ((((hx0.pow 4).mul (hx1.pow 2)).mul (hx2.pow 2))
    |>.add (((hx0.pow 2).mul (hx1.pow 4)).mul (hx2.pow 2))
    |>.add (((hx0.pow 2).mul (hx1.pow 2)).mul (hx2.pow 4))
    |>.add (((hx0.pow 4).mul (hx1.pow 2)).mul (hx3.pow 2))
    |>.add (((hx0.pow 2).mul (hx1.pow 4)).mul (hx3.pow 2))
    |>.add (((hx0.pow 2).mul (hx1.pow 2)).mul (hx3.pow 4))
    |>.add (((hx0.pow 4).mul (hx2.pow 2)).mul (hx3.pow 2))
    |>.add (((hx0.pow 2).mul (hx2.pow 4)).mul (hx3.pow 2))
    |>.add (((hx0.pow 2).mul (hx2.pow 2)).mul (hx3.pow 4))
    |>.add (((hx1.pow 4).mul (hx2.pow 2)).mul (hx3.pow 2))
    |>.add (((hx1.pow 2).mul (hx2.pow 4)).mul (hx3.pow 2))
    |>.add (((hx1.pow 2).mul (hx2.pow 2)).mul (hx3.pow 4))).C_mul 210
  have h4 := ((((hx0.pow 2).C_mul 3780).mul (hx1.pow 2)).mul (hx2.pow 2)).mul (hx3.pow 2)
  exact ((h1.sub h2).add h3).sub h4

/-- `polyF42` is fully even under coordinate hyperplane reflections. -/
theorem polyF42_isFullyEvenPoly : IsFullyEvenPoly polyF42 := by
  intro i
  rw [polyF42_eq]
  simp only [polyCoordRefl_add, polyCoordRefl_sub, polyCoordRefl_mul, polyCoordRefl_ofNat,
    polyCoordRefl_X_pow]
  fin_cases i <;> simp <;> ring

/-- `polyF62` is fully even under coordinate hyperplane reflections. -/
theorem polyF62_isFullyEvenPoly : IsFullyEvenPoly polyF62 := by
  intro i
  rw [polyF62_eq]
  simp only [polyCoordRefl_add, polyCoordRefl_sub, polyCoordRefl_mul, polyCoordRefl_ofNat,
    polyCoordRefl_X_pow]
  fin_cases i <;> simp <;> ring

/-- `polyF63` is fully even under coordinate hyperplane reflections. -/
theorem polyF63_isFullyEvenPoly : IsFullyEvenPoly polyF63 := by
  intro i
  rw [polyF63_eq]
  simp only [polyCoordRefl_add, polyCoordRefl_sub, polyCoordRefl_mul, polyCoordRefl_ofNat,
    polyCoordRefl_X_pow]
  fin_cases i <;> simp <;> ring

/-- `polyF82` is fully even under coordinate hyperplane reflections. -/
theorem polyF82_isFullyEvenPoly : IsFullyEvenPoly polyF82 := by
  intro i
  rw [polyF82_eq]
  simp only [polyCoordRefl_add, polyCoordRefl_sub, polyCoordRefl_mul, polyCoordRefl_ofNat,
    polyCoordRefl_X_pow]
  fin_cases i <;> simp <;> ring

/-- `polyF831` is fully even under coordinate hyperplane reflections. -/
theorem polyF831_isFullyEvenPoly : IsFullyEvenPoly polyF831 := by
  intro i
  rw [polyF831_eq]
  simp only [polyCoordRefl_add, polyCoordRefl_sub, polyCoordRefl_mul, polyCoordRefl_ofNat,
    polyCoordRefl_X_pow]
  fin_cases i <;> simp <;> ring

/-- `polyF832` is fully even under coordinate hyperplane reflections. -/
theorem polyF832_isFullyEvenPoly : IsFullyEvenPoly polyF832 := by
  intro i
  rw [polyF832_eq]
  simp only [polyCoordRefl_add, polyCoordRefl_sub, polyCoordRefl_mul, polyCoordRefl_ofNat,
    polyCoordRefl_X_pow]
  fin_cases i <;> simp <;> ring

/-- `polyF84` is fully even under coordinate hyperplane reflections. -/
theorem polyF84_isFullyEvenPoly : IsFullyEvenPoly polyF84 := by
  intro i
  rw [polyF84_eq]
  simp only [polyCoordRefl_add, polyCoordRefl_sub, polyCoordRefl_mul, polyCoordRefl_ofNat,
    polyCoordRefl_X_pow]
  fin_cases i <;> simp <;> ring

/-- Swapping coordinates $0$ and $1$ negates `polyF62`. -/
theorem polyCoordTransp_polyF62 : polyCoordTransp 0 1 polyF62 = -polyF62 := by
  rw [polyF62_eq, polyCoordTransp_eq_rename]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- Swapping coordinates $0$ and $1$ negates `polyF831`. -/
theorem polyCoordTransp_polyF831 : polyCoordTransp 0 1 polyF831 = -polyF831 := by
  rw [polyF831_eq, polyCoordTransp_eq_rename]
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_right, h2]
  ring

/-- Swapping coordinates $0$ and $2$ negates `polyF832`. -/
theorem polyCoordTransp_polyF832 : polyCoordTransp 0 2 polyF832 = -polyF832 := by
  rw [polyF832_eq, polyCoordTransp_eq_rename]
  have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_right, h1]
  ring

/-! ### 3. Explicit Bases $F_2$ and $F_4$ of $\mathrm{FEvenHarm}_s(\mathbb{R}^n)$ -/

private lemma coeff_X_pow_mul_X_pow {n : ℕ} (a b : Fin n) (da db : ℕ) (m : Fin n →₀ ℕ) :
    ((X a : MvPolynomial (Fin n) ℝ) ^ da * (X b : MvPolynomial (Fin n) ℝ) ^ db).coeff m =
      if m = Finsupp.single a da + Finsupp.single b db then 1 else 0 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, coeff_monomial]
  simp [eq_comm]

private lemma single_add_single_eq_iff {n : ℕ} {da db : ℕ} (hda : 0 < da) (hdb : 0 < db)
    {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    (Finsupp.single a da + Finsupp.single b db = Finsupp.single c da + Finsupp.single d db) ↔
      (da = db ∧ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) ∨ (da ≠ db ∧ a = c ∧ b = d) := by
  constructor
  · intro h
    have ha := DFunLike.congr_fun h a
    have hb := DFunLike.congr_fun h b
    simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hab, hab.symm,
      add_zero, zero_add] at ha hb
    by_cases hca : c = a <;> by_cases hda' : d = a <;>
      by_cases hcb : c = b <;> by_cases hdb' : d = b <;>
      simp only [hca, hda', hcb, hdb', hab, hab.symm, ↓reduceIte] at ha hb
    · exact absurd (hca.trans hda'.symm) hcd
    · exact absurd (hca.trans hda'.symm) hcd
    · exact absurd (hca.trans hda'.symm) hcd
    · exact absurd (hca.trans hda'.symm) hcd
    · exact absurd (hca.symm.trans hcb) hab
    · exact absurd (hca.symm.trans hcb) hab
    · subst hca hdb'
      by_cases hd : da = db
      · exact Or.inl ⟨hd, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨hd, rfl, rfl⟩
    · omega
    · exact absurd (hcb.trans hdb'.symm) hcd
    · subst hda' hcb
      exact Or.inl ⟨by omega, Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd (hda'.symm.trans hdb') hab
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro (⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, rfl, rfl⟩)
    · rfl
    · exact add_comm _ _
    · rfl

private lemma two_pair_eq_iff {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    (Finsupp.single a 2 + Finsupp.single b 2 = Finsupp.single c 2 + Finsupp.single d 2) ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [single_add_single_eq_iff (by decide) (by decide) hab hcd]
  simp

private noncomputable def basisFEvenHarm2Vec (k : ℕ) (i : Fin (k + 1)) : FEvenHarm (k + 2) 2 :=
  ⟨⟨X i.castSucc ^ 2 - X (Fin.last (k + 1)) ^ 2, by
    refine mem_harmonicSubmodule_iff.mpr ⟨?_, ?_⟩
    · exact ((isHomogeneous_X ℝ i.castSucc).pow 2).sub
        ((isHomogeneous_X ℝ (Fin.last (k + 1))).pow 2)
    · rw [laplacian_apply]
      simp_rw [map_sub]
      rw [Finset.sum_sub_distrib]
      have hsum : ∀ a : Fin (k + 2),
          ∑ j : Fin (k + 2), pderiv j (pderiv j ((X a : MvPolynomial (Fin (k + 2)) ℝ) ^ 2)) =
            2 := by
        intro a
        rw [Finset.sum_eq_single a]
        · simp [pderiv_ofNat]
        · intro j _ hja
          simp [hja.symm]
        · intro h
          exact False.elim (h (Finset.mem_univ _))
      rw [hsum i.castSucc, hsum (Fin.last (k + 1)), sub_self]⟩,
    fun j ↦ by
      change polyCoordRefl j (X i.castSucc ^ 2 - X (Fin.last (k + 1)) ^ 2) =
        X i.castSucc ^ 2 - X (Fin.last (k + 1)) ^ 2
      rw [polyCoordRefl_sub, polyCoordRefl_X_pow, polyCoordRefl_X_pow]
      by_cases h1 : i.castSucc = j
      · have h2 : Fin.last (k + 1) ≠ j := by
          intro h2
          exact Fin.castSucc_ne_last i (h1.trans h2.symm)
        simp [h1, h2]
      · by_cases h2 : Fin.last (k + 1) = j <;> simp [h1, h2]⟩

private lemma card_eq_finrank_2 (k : ℕ) :
    Fintype.card (Fin (k + 1)) = Module.finrank ℝ (FEvenHarm (k + 2) 2) := by
  rw [Fintype.card_fin, finrank_fEvenHarm k 2 (by decide)]
  simp

/-- Explicit basis $F_2 = \{X_i^2 - X_{k+1}^2 \mid 0 \le i \le k\}$ of
$\mathrm{FEvenHarm}_2(\mathbb{R}^{k + 2})$. -/
noncomputable def basisFEvenHarm2 (k : ℕ) :
    Module.Basis (Fin (k + 1)) ℝ (FEvenHarm (k + 2) 2) :=
  have hv_li : LinearIndependent ℝ (basisFEvenHarm2Vec k) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hpoly : ∑ j : Fin (k + 1), c j •
        ((X j.castSucc : MvPolynomial (Fin (k + 2)) ℝ) ^ 2 - X (Fin.last (k + 1)) ^ 2) = 0 := by
      have h := congrArg (fun f : FEvenHarm (k + 2) 2 ↦ (f.1 : MvPolynomial (Fin (k + 2)) ℝ)) hc
      simpa [basisFEvenHarm2Vec] using h
    let φ := lcoeff ℝ (Finsupp.single i.castSucc 2)
    have hcoeff := congrArg φ hpoly
    simp only [map_sum, map_zero, map_smul, map_sub, smul_eq_mul] at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · have hne : Finsupp.single (Fin.last (k + 1)) 2 ≠ Finsupp.single i.castSucc 2 := by
        intro heq
        have := Finsupp.single_left_inj (by norm_num : (2 : ℕ) ≠ 0) |>.mp heq
        exact Fin.castSucc_ne_last i this.symm
      simp only [φ, lcoeff_apply, X_pow_eq_monomial, coeff_monomial, hne, ↓reduceIte, sub_zero,
        mul_one] at hcoeff
      exact hcoeff
    · intro j _ hji
      have hne1 : Finsupp.single j.castSucc 2 ≠ Finsupp.single i.castSucc 2 := by
        intro heq
        exact hji (Fin.castSucc_injective _
          ((Finsupp.single_left_inj (by norm_num : (2 : ℕ) ≠ 0)).mp heq))
      have hne2 : Finsupp.single (Fin.last (k + 1)) 2 ≠ Finsupp.single i.castSucc 2 := by
        intro heq
        exact Fin.castSucc_ne_last i
          ((Finsupp.single_left_inj (by norm_num : (2 : ℕ) ≠ 0)).mp heq).symm
      simp only [φ, lcoeff_apply, X_pow_eq_monomial, coeff_monomial, hne1, hne2, ↓reduceIte,
        sub_self, mul_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  basisOfLinearIndependentOfCardEqFinrank hv_li (card_eq_finrank_2 k)

/-- Evaluation of `basisFEvenHarm2 k` at index `i` yields $X_i^2 - X_{k+1}^2$. -/
@[simp]
theorem coe_basisFEvenHarm2_apply (k : ℕ) (i : Fin (k + 1)) :
    ((basisFEvenHarm2 k i : FEvenHarm (k + 2) 2).1 : MvPolynomial (Fin (k + 2)) ℝ) =
      X i.castSucc ^ 2 - X (Fin.last (k + 1)) ^ 2 := by
  have hcoe : (basisFEvenHarm2 k : Fin (k + 1) → FEvenHarm (k + 2) 2) = basisFEvenHarm2Vec k :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ (card_eq_finrank_2 k)
  exact congrArg (fun u : FEvenHarm (k + 2) 2 ↦ (u.1 : MvPolynomial (Fin (k + 2)) ℝ))
    (congrFun hcoe i)

private noncomputable def basisFEvenHarm4Vec (k : ℕ) (g : StrictMonoEmb (k + 2) 2) :
    FEvenHarm (k + 2) 4 :=
  ⟨⟨embedMonotone polyF42 g, embedMonotone_mem_harmonicSubmodule polyF42_mem_harmonicSubmodule g⟩,
    embedMonotone_isFullyEvenPoly polyF42_isFullyEvenPoly g⟩

private lemma card_eq_finrank_4 (k : ℕ) :
    Fintype.card (StrictMonoEmb (k + 2) 2) = Module.finrank ℝ (FEvenHarm (k + 2) 4) := by
  rw [← Nat.card_eq_fintype_card, card_strictMonoEmb, finrank_fEvenHarm k 4 (by decide)]
  simp only [Nat.reduceDiv]
  rw [Nat.choose_symm_add]

/-- Explicit basis $F_4 = f_{4,2}^{S_{k+2, 2}}$ of $\mathrm{FEvenHarm}_4(\mathbb{R}^{k + 2})$. -/
noncomputable def basisFEvenHarm4 (k : ℕ) :
    Module.Basis (StrictMonoEmb (k + 2) 2) ℝ (FEvenHarm (k + 2) 4) := by
  classical
  have hv_li : LinearIndependent ℝ (basisFEvenHarm4Vec k) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc g
    have hpoly : ∑ g' : StrictMonoEmb (k + 2) 2, c g' • embedMonotone polyF42 g' = 0 := by
      have h := congrArg (fun f : FEvenHarm (k + 2) 4 ↦ (f.1 : MvPolynomial (Fin (k + 2)) ℝ)) hc
      simpa [basisFEvenHarm4Vec] using h
    let m := Finsupp.single (g.1 0) 2 + Finsupp.single (g.1 1) 2
    let φ := lcoeff ℝ m
    have hcoeff42 : ∀ g' : StrictMonoEmb (k + 2) 2,
        φ (embedMonotone polyF42 g') =
          (if m = Finsupp.single (g'.1 0) 4 then 1 else 0) -
          6 * (if m = Finsupp.single (g'.1 0) 2 + Finsupp.single (g'.1 1) 2 then 1 else 0) +
          (if m = Finsupp.single (g'.1 1) 4 then 1 else 0) := by
      intro g'
      have h6 : (6 : MvPolynomial (Fin (k + 2)) ℝ) = C 6 := rfl
      rw [embedMonotone_eq_rename, polyF42_eq]
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, rename_X]
      rw [h6, mul_assoc (C 6)]
      simp only [φ, lcoeff_apply, coeff_C_mul, coeff_X_pow_mul_X_pow]
      simp only [X_pow_eq_monomial, coeff_monomial, eq_comm]
    have hcoeff := congrArg φ hpoly
    simp only [map_sum, map_zero, map_smul, smul_eq_mul] at hcoeff
    rw [Finset.sum_eq_single g] at hcoeff
    · rw [hcoeff42 g] at hcoeff
      have hg01 : g.1 0 ≠ g.1 1 := (g.2 (by decide : (0 : Fin 2) < 1)).ne
      have hne1 : Finsupp.single (g.1 0) 4 ≠ m := by
        intro e
        have := DFunLike.congr_fun e (g.1 1)
        simp [m, hg01] at this
      have hne2 : Finsupp.single (g.1 1) 4 ≠ m := by
        intro e
        have := DFunLike.congr_fun e (g.1 0)
        simp [m, hg01.symm] at this
      have hm : (if m = Finsupp.single (g.1 0) 2 + Finsupp.single (g.1 1) 2 then (1 : ℝ) else 0) =
          1 := ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))
      simp only [hne1.symm, hne2.symm, hm, ↓reduceIte] at hcoeff
      linarith
    · intro g' _ hne
      rw [hcoeff42 g']
      have hg01 : g.1 0 ≠ g.1 1 := (g.2 (by decide : (0 : Fin 2) < 1)).ne
      have hg'01 : g'.1 0 ≠ g'.1 1 := (g'.2 (by decide : (0 : Fin 2) < 1)).ne
      have h1 : Finsupp.single (g'.1 0) 4 ≠ m := by
        intro e
        have := DFunLike.congr_fun e (g.1 1)
        by_cases h : g'.1 0 = g.1 1 <;> simp [m, hg01, h] at this
      have h2 : Finsupp.single (g'.1 1) 4 ≠ m := by
        intro e
        have := DFunLike.congr_fun e (g.1 0)
        by_cases h : g'.1 1 = g.1 0 <;> simp [m, hg01.symm, h] at this
      have h3 : ¬ (m = Finsupp.single (g'.1 0) 2 + Finsupp.single (g'.1 1) 2) := by
        rw [two_pair_eq_iff hg01 hg'01]
        rintro (⟨e0, e1⟩ | ⟨e0, e1⟩)
        · apply hne; apply Subtype.ext; funext a; fin_cases a
          · exact e0.symm
          · exact e1.symm
        · have lt1 := g.2 (by decide : (0 : Fin 2) < 1)
          have lt2 := g'.2 (by decide : (0 : Fin 2) < 1)
          omega
      simp only [h1.symm, h2.symm, h3, ↓reduceIte, sub_self, mul_zero, add_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have : Nonempty (StrictMonoEmb (k + 2) 2) :=
    ⟨⟨fun a : Fin 2 ↦ ⟨a.1, by omega⟩, fun _ _ h ↦ h⟩⟩
  exact basisOfLinearIndependentOfCardEqFinrank hv_li (card_eq_finrank_4 k)

/-- Evaluation of `basisFEvenHarm4 k` at index `g` yields `embedMonotone polyF42 g`. -/
@[simp]
theorem coe_basisFEvenHarm4_apply (k : ℕ) (g : StrictMonoEmb (k + 2) 2) :
    ((basisFEvenHarm4 k g : FEvenHarm (k + 2) 4).1 : MvPolynomial (Fin (k + 2)) ℝ) =
      embedMonotone polyF42 g := by
  have : Nonempty (StrictMonoEmb (k + 2) 2) := ⟨g⟩
  have hcoe : (basisFEvenHarm4 k : StrictMonoEmb (k + 2) 2 → FEvenHarm (k + 2) 4) =
      basisFEvenHarm4Vec k :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ (card_eq_finrank_4 k)
  exact congrArg (fun u : FEvenHarm (k + 2) 4 ↦ (u.1 : MvPolynomial (Fin (k + 2)) ℝ))
    (congrFun hcoe g)

end Papers.arxiv_2406_04023
