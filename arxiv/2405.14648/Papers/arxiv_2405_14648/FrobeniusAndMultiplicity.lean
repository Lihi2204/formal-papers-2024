module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. I. García-García, R. Tapia-Ramos, A.
   Vigneron-Tenorio, "On ideals of affine semigroups and affine semigroups with maximal
   embedding dimension", arXiv:2405.14648, https://arxiv.org/abs/2405.14648. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14648.Tree

/-!
# `I(S)`-Semigroups with Fixed Frobenius Element or Fixed `i`-Multiplicities

This module formalizes Section 3
(`\section{Computing $I(S)$-semigroups with a fixed Frobenius element and i-multiplicities}`) of
García-García, Tapia-Ramos, and Vigneron-Tenorio (`arXiv:2405.14648`).

## Main declarations

- `Papers.arxiv_2405_14648.aperyComplementSet`: the set
  `A_S(f) = {x ∈ S | x ≺ f ∧ ¬ ∃ s ∈ S, x + s = f}` of elements of `S` strictly preceding `f`
  whose complement `f - x` does not lie in `S`.
- `Papers.arxiv_2405_14648.IsOrderClosedBelow`,
  `Papers.arxiv_2405_14648.frobeniusSliceSubmonoid`: subsets `X ⊆ A_S(f)` closed under `+ S`
  strictly below `f` and the associated submonoid `X ∪ {x ∈ 𝒞_S | x ≻ f} ∪ {0}`.
- `Papers.arxiv_2405_14648.isISemigroup_and_frobeniusElem_eq_iff`: repaired characterization of
  `I(S)`-semigroups `T` that are `𝒞`-semigroups with prescribed Frobenius element `Fb(T) = f`
  (Proposition 13) under initial-segment finiteness of `𝒞_S`.
- `Papers.arxiv_2405_14648.proposition13_converse_counterexample_lex`: explicit counterexample on
  `S = ℕ²` with lexicographic order `MonomialOrder.lex`, `f = (1, 0)`, and `X = ∅` showing that
  without initial-segment finiteness the slice submonoid need not be finitely generated or a
  `𝒞`-semigroup.
- `Papers.arxiv_2405_14648.computeISemigroupsFixedFb`,
  `Papers.arxiv_2405_14648.mem_computeISemigroupsFixedFb_iff`: enumeration algorithm for all
  `𝒞`-semigroup `I(S)`-semigroups with a fixed Frobenius element `f` (Algorithm 2).
- `Papers.arxiv_2405_14648.rayMultiplicitySet`,
  `Papers.arxiv_2405_14648.finite_and_nonempty_isISemigroup_fixedMult`: non-emptiness and
  finiteness of the family of `I(S)`-semigroups with prescribed `i`-multiplicities along all
  extremal rays of `𝒞_S` (Lemma 15).
- `Papers.arxiv_2405_14648.computeISemigroupsFixedMult`,
  `Papers.arxiv_2405_14648.mem_computeISemigroupsFixedMult_iff`: enumeration algorithm for all
  `I(S)`-semigroups with prescribed `i`-multiplicities (Algorithm 3).

## Source correspondence

Corresponds to Section 3 of `main.tex`
(`arXiv:2405.14648`).

## Formalization Notes

1. **Proposition 13 (non-graded monomial orders)**: Section 3 (`\label{FrobMultSection}`, lines
   267–273 of `main.tex`) asserts that for any `𝒞`-semigroup `S`,
   monomial order `preceq`, and `f ∈ 𝒞_S` with `f ⪰ Fb(S)`, every subset `X ⊆ A_S(f)` closed
   under `+ S` below `f` yields an `I(S)`-semigroup `T = X ⊔ {x ∈ 𝒞_S | x ≻ f} ∪ {0}` with
   `Fb(T) = f`. While true for graded monomial orders (where initial segments `{x ∈ 𝒞_S | x ≼ c}`
   are finite), for non-graded orders such as lexicographic order on `ℕ²` (`S = ℕ²`, `f = (1, 0)`,
   `X = ∅`), the submonoid `T = {(0, 0)} ∪ {(a, b) ∈ ℕ² | a ≥ 2 ∨ (a = 1 ∧ b ≥ 1)}` is neither
   finitely generated nor a `𝒞`-semigroup (`proposition13_converse_counterexample_lex`). Adding
   initial-segment finiteness (`∀ c ∈ 𝒞_S, {x ∈ 𝒞_S | x ≼ c}.Finite`) restores the equivalence
   (`isISemigroup_and_frobeniusElem_eq_iff`).
2. **Algorithm 3 and Example 16 (ray-minimality filter on `B`)**: Algorithm 3
   (`\label{computeI(S)fixedM}`, lines 329–338) and Example 16 (lines 340–349) take all subsets
   `X ⊆ B = ℋ((M + S) ∪ {0}) ∩ S`, which produces a finite superset of
   `{T | IsISemigroup S T ∧ rayMultiplicitySet T = M}` rather than exact equality whenever `B`
   contains elements on an extremal ray `τ` strictly below `m_τ` (such as `(5, 1) ∈ B` for
   `M = {(10, 2), (6, 2)}` in Example 16, or `1 ∈ B` for `S = ℕ` and `M = {2}` in
   `algorithm3_unfiltered_superset_example`). Filtering `B` to elements not strictly below `m_τ`
   on any extremal ray `τ` gives the exact equivalence `mem_computeISemigroupsFixedMult_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2405_14648

open Function

/-! ### Fixed Frobenius Element: `A_S(f)`, Slice Submonoids, and Enumeration -/

section FixedFrobenius

variable {p : ℕ}

private lemma nsmul_left_inj_pi_nat_frob {τ : Fin p → ℕ} (hτ : τ ≠ 0) {a b : ℕ}
    (h : a • τ = b • τ) : a = b := by
  have hex : ∃ j, τ j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hτ (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hmul : a * τ j = b * τ j := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun h j
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hj) hmul

/-- The Apéry-type complement set `A_S(f) = {x ∈ S | x ≺ f ∧ ¬ ∃ s ∈ S, x + s = f}` for a
monomial order `m`, a submonoid `S ≤ (Fin p → ℕ)`, and an element `f : Fin p → ℕ`. -/
def aperyComplementSet (m : MonomialOrder (Fin p)) (S : AddSubmonoid (Fin p → ℕ))
    (f : Fin p → ℕ) : Set (Fin p → ℕ) :=
  {x ∈ (S : Set (Fin p → ℕ)) |
    monomialOrderEquiv m x < monomialOrderEquiv m f ∧
      ¬ ∃ s ∈ (S : Set (Fin p → ℕ)), x + s = f}

/-- Definitional unfolding of `aperyComplementSet`. -/
lemma aperyComplementSet_def (m : MonomialOrder (Fin p)) (S : AddSubmonoid (Fin p → ℕ))
    (f : Fin p → ℕ) :
    aperyComplementSet m S f =
      {x ∈ (S : Set (Fin p → ℕ)) |
        monomialOrderEquiv m x < monomialOrderEquiv m f ∧
          ¬ ∃ s ∈ (S : Set (Fin p → ℕ)), x + s = f} :=
  rfl

/-- Membership in `aperyComplementSet m S f`. -/
@[simp, grind =]
lemma mem_aperyComplementSet_iff {m : MonomialOrder (Fin p)} {S : AddSubmonoid (Fin p → ℕ)}
    {f x : Fin p → ℕ} :
    x ∈ aperyComplementSet m S f ↔
      x ∈ S ∧ monomialOrderEquiv m x < monomialOrderEquiv m f ∧
        ¬ ∃ s ∈ (S : Set (Fin p → ℕ)), x + s = f :=
  Iff.rfl

/-- Every element of `aperyComplementSet m S f` belongs to `S`. -/
theorem aperyComplementSet_subset {m : MonomialOrder (Fin p)} {S : AddSubmonoid (Fin p → ℕ)}
    {f : Fin p → ℕ} :
    aperyComplementSet m S f ⊆ (S : Set (Fin p → ℕ)) :=
  fun _ hx ↦ hx.1

/-- A subset `X ⊆ A_S(f)` is order-closed below `f` if `x ∈ X`, `s ∈ S`, and `x + s ≺ f` imply
`x + s ∈ X`. -/
def IsOrderClosedBelow (m : MonomialOrder (Fin p)) (S : AddSubmonoid (Fin p → ℕ))
    (f : Fin p → ℕ) (X : Set (Fin p → ℕ)) : Prop :=
  X ⊆ aperyComplementSet m S f ∧
    ∀ x ∈ X, ∀ s ∈ S, monomialOrderEquiv m (x + s) < monomialOrderEquiv m f → x + s ∈ X

/-- Definitional unfolding of `IsOrderClosedBelow`. -/
lemma isOrderClosedBelow_def (m : MonomialOrder (Fin p)) (S : AddSubmonoid (Fin p → ℕ))
    (f : Fin p → ℕ) (X : Set (Fin p → ℕ)) :
    IsOrderClosedBelow m S f X ↔
      X ⊆ aperyComplementSet m S f ∧
        ∀ x ∈ X, ∀ s ∈ S, monomialOrderEquiv m (x + s) < monomialOrderEquiv m f → x + s ∈ X :=
  Iff.rfl

/-- Equivalent formulation of `IsOrderClosedBelow` restricting `s` to `{s ∈ S | s ≺ f}`. -/
theorem isOrderClosedBelow_iff_lt (m : MonomialOrder (Fin p)) (S : AddSubmonoid (Fin p → ℕ))
    (f : Fin p → ℕ) (X : Set (Fin p → ℕ)) :
    IsOrderClosedBelow m S f X ↔
      X ⊆ aperyComplementSet m S f ∧
        ∀ x ∈ X, ∀ s ∈ {s ∈ (S : Set (Fin p → ℕ)) |
          monomialOrderEquiv m s < monomialOrderEquiv m f},
          monomialOrderEquiv m (x + s) < monomialOrderEquiv m f → x + s ∈ X := by
  refine ⟨fun h ↦ ⟨h.1, fun x hx s hs hxs ↦ h.2 x hx s hs.1 hxs⟩, fun h ↦ ⟨h.1, ?_⟩⟩
  intro x hx s hs hxs
  have hs_lt : monomialOrderEquiv m s < monomialOrderEquiv m f := by
    have h0x : monomialOrderEquiv m 0 ≤ monomialOrderEquiv m x := monomialOrderEquiv_zero_le m x
    have hle : monomialOrderEquiv m s ≤ monomialOrderEquiv m (x + s) := by
      have hadd := add_le_add_left h0x (monomialOrderEquiv m s)
      simp
    exact lt_of_le_of_lt hle hxs
  exact h.2 x hx s ⟨hs, hs_lt⟩ hxs

private lemma gt_frobeniusElem_mem_of_isCSemigroup (m : MonomialOrder (Fin p))
    {S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S) {f x : Fin p → ℕ}
    (hf_ge : monomialOrderEquiv m (frobeniusElem m S) ≤ monomialOrderEquiv m f)
    (hx_cone : x ∈ coneOfSet (S : Set (Fin p → ℕ)))
    (hfx : monomialOrderEquiv m f < monomialOrderEquiv m x) :
    x ∈ S := by
  by_contra hxS
  have hx_gap : x ∈ gapSet S := ⟨hx_cone, hxS⟩
  have hle_fb := (frobeniusElem_spec m hS.2 ⟨x, hx_gap⟩).2 x hx_gap
  exact not_lt_of_ge (le_trans hle_fb hf_ge) hfx

/-- `(X ∪ {x ∈ 𝒞_S | x ≻ f}) \ {0}` is a semigroup ideal in `S` when `X` is order-closed below
`f`. -/
theorem frobeniusSlice_sdiff_zero_isSemigroupIdeal (m : MonomialOrder (Fin p))
    {S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S) {f : Fin p → ℕ}
    (hf_ge : monomialOrderEquiv m (frobeniusElem m S) ≤ monomialOrderEquiv m f)
    {X : Set (Fin p → ℕ)} (hX : IsOrderClosedBelow m S f X) :
    IsSemigroupIdeal S
      ((X ∪ {x ∈ coneOfSet (S : Set (Fin p → ℕ)) |
        monomialOrderEquiv m f < monomialOrderEquiv m x}) \ {0}) := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨hxX | ⟨hx_cone, hfx⟩, _⟩
    · exact aperyComplementSet_subset (hX.1 hxX)
    · exact gt_frobeniusElem_mem_of_isCSemigroup m hS hf_ge hx_cone hfx
  · rintro x ⟨hxU, hx0⟩ s hsS
    have hxs_ne : x + s ≠ 0 := fun h0 ↦ hx0 (add_eq_zero.mp h0).1
    refine ⟨?_, hxs_ne⟩
    have hs_cone : s ∈ coneOfSet (S : Set (Fin p → ℕ)) :=
      closure_le_coneOfSet _ (AddSubmonoid.subset_closure hsS)
    have h0s : monomialOrderEquiv m 0 ≤ monomialOrderEquiv m s := monomialOrderEquiv_zero_le m s
    rcases hxU with hxX | ⟨hx_cone, hfx⟩
    · have hxA := hX.1 hxX
      have hx_cone : x ∈ coneOfSet (S : Set (Fin p → ℕ)) :=
        closure_le_coneOfSet _ (AddSubmonoid.subset_closure hxA.1)
      rcases lt_trichotomy (monomialOrderEquiv m (x + s)) (monomialOrderEquiv m f) with
        hlt | heq | hgt
      · exact Or.inl (hX.2 x hxX s hsS hlt)
      · exact (hxA.2.2 ⟨s, hsS, (monomialOrderEquiv m).injective heq⟩).elim
      · exact Or.inr ⟨(coneOfSet (S : Set (Fin p → ℕ))).add_mem hx_cone hs_cone, hgt⟩
    · refine Or.inr ⟨(coneOfSet (S : Set (Fin p → ℕ))).add_mem hx_cone hs_cone, ?_⟩
      have hle : monomialOrderEquiv m x ≤ monomialOrderEquiv m (x + s) := by
        have hadd := add_le_add_right h0s (monomialOrderEquiv m x)
        simp only [map_zero, add_zero, ← map_add] at hadd
        exact hadd
      exact lt_of_lt_of_le hfx hle

/-- The slice submonoid `X ∪ {x ∈ 𝒞_S | x ≻ f} ∪ {0}` associated to a `𝒞`-semigroup `S`, an
element `f` with `Fb(S) ≼ f`, and an order-closed subset `X ⊆ A_S(f)`. -/
noncomputable def frobeniusSliceSubmonoid (m : MonomialOrder (Fin p))
    {S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S) {f : Fin p → ℕ}
    (hf_ge : monomialOrderEquiv m (frobeniusElem m S) ≤ monomialOrderEquiv m f)
    {X : Set (Fin p → ℕ)} (hX : IsOrderClosedBelow m S f X) :
    AddSubmonoid (Fin p → ℕ) :=
  idealSubmonoid
    ((X ∪ {x ∈ coneOfSet (S : Set (Fin p → ℕ)) |
      monomialOrderEquiv m f < monomialOrderEquiv m x}) \ {0})
    (frobeniusSlice_sdiff_zero_isSemigroupIdeal m hS hf_ge hX)

/-- Carrier set of `frobeniusSliceSubmonoid`. -/
@[simp]
theorem coe_frobeniusSliceSubmonoid (m : MonomialOrder (Fin p))
    {S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S) {f : Fin p → ℕ}
    (hf_ge : monomialOrderEquiv m (frobeniusElem m S) ≤ monomialOrderEquiv m f)
    {X : Set (Fin p → ℕ)} (hX : IsOrderClosedBelow m S f X) :
    (frobeniusSliceSubmonoid m hS hf_ge hX : Set (Fin p → ℕ)) =
      insert 0 (X ∪ {x ∈ coneOfSet (S : Set (Fin p → ℕ)) |
        monomialOrderEquiv m f < monomialOrderEquiv m x}) := by
  ext x
  change x ∈ (idealSubmonoid _ (frobeniusSlice_sdiff_zero_isSemigroupIdeal m hS hf_ge hX) :
      Set (Fin p → ℕ)) ↔ _
  rw [coe_idealSubmonoid]
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨hx, _⟩)
    · exact Or.inl rfl
    · exact Or.inr hx
  · rintro (rfl | hx)
    · exact Or.inl rfl
    · by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr ⟨hx, hx0⟩

/-- Membership in `frobeniusSliceSubmonoid`. -/
@[simp, grind =]
theorem mem_frobeniusSliceSubmonoid_iff (m : MonomialOrder (Fin p))
    {S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S) {f : Fin p → ℕ}
    (hf_ge : monomialOrderEquiv m (frobeniusElem m S) ≤ monomialOrderEquiv m f)
    {X : Set (Fin p → ℕ)} (hX : IsOrderClosedBelow m S f X) {x : Fin p → ℕ} :
    x ∈ frobeniusSliceSubmonoid m hS hf_ge hX ↔
      x = 0 ∨ x ∈ X ∨
        (x ∈ coneOfSet (S : Set (Fin p → ℕ)) ∧
          monomialOrderEquiv m f < monomialOrderEquiv m x) := by
  change x ∈ (frobeniusSliceSubmonoid m hS hf_ge hX : Set (Fin p → ℕ)) ↔ _
  rw [coe_frobeniusSliceSubmonoid]
  simp

private lemma exists_nsmul_gt_of_finite_init (m : MonomialOrder (Fin p))
    {S : AddSubmonoid (Fin p → ℕ)}
    {f : Fin p → ℕ} (hf_cone : f ∈ coneOfSet (S : Set (Fin p → ℕ)))
    (hfin_init : ∀ c ∈ coneOfSet (S : Set (Fin p → ℕ)),
      {x ∈ coneOfSet (S : Set (Fin p → ℕ)) |
        monomialOrderEquiv m x ≤ monomialOrderEquiv m c}.Finite)
    {y : Fin p → ℕ} (hy_cone : y ∈ coneOfSet (S : Set (Fin p → ℕ))) (hy_ne : y ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k • y ∈ coneOfSet (S : Set (Fin p → ℕ)) ∧
      monomialOrderEquiv m f < monomialOrderEquiv m (k • y) := by
  let I_f := {x ∈ coneOfSet (S : Set (Fin p → ℕ)) |
    monomialOrderEquiv m x ≤ monomialOrderEquiv m f}
  have hIf_fin : I_f.Finite := hfin_init f hf_cone
  let seq : ℕ → (Fin p → ℕ) := fun n ↦ (n + 1) • y
  have hseq_inj : Injective seq := fun a b hab ↦ by
    have hab' := nsmul_left_inj_pi_nat_frob hy_ne hab
    omega
  have hseq_inf : (Set.range seq).Infinite := Set.infinite_range_of_injective hseq_inj
  have hnot_sub : ¬ Set.range seq ⊆ I_f := fun hsub ↦ hseq_inf (hIf_fin.subset hsub)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨_, ⟨n, rfl⟩, hnot_mem⟩ := hnot_sub
  have hcone_n : (n + 1) • y ∈ coneOfSet (S : Set (Fin p → ℕ)) :=
    (coneOfSet (S : Set (Fin p → ℕ))).nsmul_mem hy_cone (n + 1)
  have hgt : monomialOrderEquiv m f < monomialOrderEquiv m ((n + 1) • y) := by
    by_contra hle
    exact hnot_mem ⟨hcone_n, not_lt.mp hle⟩
  exact ⟨n + 1, Nat.succ_pos n, hcone_n, hgt⟩

/-- Under initial-segment finiteness of `𝒞_S`, `frobeniusSliceSubmonoid` is a `𝒞`-semigroup, an
`I(S)`-semigroup, and has Frobenius element `f`. -/
theorem frobeniusSliceSubmonoid_spec (m : MonomialOrder (Fin p))
    {S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S)
    {f : Fin p → ℕ} (hf_cone : f ∈ coneOfSet (S : Set (Fin p → ℕ))) (hf_ne : f ≠ 0)
    (hf_ge : monomialOrderEquiv m (frobeniusElem m S) ≤ monomialOrderEquiv m f)
    (hfin_init : ∀ c ∈ coneOfSet (S : Set (Fin p → ℕ)),
      {x ∈ coneOfSet (S : Set (Fin p → ℕ)) |
        monomialOrderEquiv m x ≤ monomialOrderEquiv m c}.Finite)
    {X : Set (Fin p → ℕ)} (hX : IsOrderClosedBelow m S f X) :
    let T := frobeniusSliceSubmonoid m hS hf_ge hX
    IsISemigroup S T ∧ IsCSemigroup T ∧ frobeniusElem m T = f := by
  classical
  let P := (X ∪ {x ∈ coneOfSet (S : Set (Fin p → ℕ)) |
    monomialOrderEquiv m f < monomialOrderEquiv m x}) \ {0}
  have hP : IsSemigroupIdeal S P := frobeniusSlice_sdiff_zero_isSemigroupIdeal m hS hf_ge hX
  let T := frobeniusSliceSubmonoid m hS hf_ge hX
  obtain ⟨kf, hkf_pos, hkf_cone, hkf_gt⟩ :=
    exists_nsmul_gt_of_finite_init m hf_cone hfin_init hf_cone hf_ne
  have hkf_ne : kf • f ≠ 0 := fun h0 ↦
    hf_ne (nsmul_right_injective hkf_pos.ne' (by simpa using h0))
  have hP_ne : P.Nonempty := ⟨kf • f, ⟨Or.inr ⟨hkf_cone, hkf_gt⟩, hkf_ne⟩⟩
  have : Finite (ExtremalRay S) := finite_extremalRay hS.1
  have : Fintype (ExtremalRay S) := Fintype.ofFinite (ExtremalRay S)
  have hex_ray : ∀ τ : ExtremalRay S, ∃ y : Fin p → ℕ, y ∈ (P \ {0}) ∩ extremalRaySet τ := by
    intro τ
    obtain ⟨e, heτ, _, he_ne⟩ := exists_mem_extremalRaySet_inter_ne_zero τ
    obtain ⟨k, hk_pos, hk_cone, hk_gt⟩ :=
      exists_nsmul_gt_of_finite_init m hf_cone hfin_init (extremalRaySet_subset_cone τ heτ) he_ne
    have hke_ne : k • e ≠ 0 := fun h0 ↦
      he_ne (nsmul_right_injective hk_pos.ne' (by simpa using h0))
    obtain ⟨z, hzτ, rfl⟩ := heτ
    refine ⟨k • z.1, ⟨⟨Or.inr ⟨hk_cone, hk_gt⟩, hke_ne⟩, hke_ne⟩, ?_⟩
    exact ⟨k • z, τ.1.toAddSubmonoid.nsmul_mem hzτ k, rfl⟩
  let y_τ : ExtremalRay S → (Fin p → ℕ) := fun τ ↦ Classical.choose (hex_ray τ)
  have hy_τ : ∀ τ : ExtremalRay S, y_τ τ ∈ (P \ {0}) ∩ extremalRaySet τ :=
    fun τ ↦ Classical.choose_spec (hex_ray τ)
  have hCS_T : IsCSemigroup T := by
    change IsCSemigroup (idealSubmonoid P hP)
    refine (isCSemigroup_idealSubmonoid_iff hS hP hP_ne).mpr ⟨Finset.univ.image y_τ, ?_, ?_⟩
    · rw [Finset.coe_image]
      rintro _ ⟨τ, -, rfl⟩
      exact (hy_τ τ).1
    · intro τ
      exact ⟨y_τ τ, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ τ)),
        (hy_τ τ).2⟩
  have hIS_T : IsISemigroup S T := by
    change IsISemigroup S (idealSubmonoid P hP)
    exact isISemigroup_idealSubmonoid hP hCS_T.1
  have hT_ne : T ≠ ⊥ := by
    intro hbot
    obtain ⟨y, hyP⟩ := hP_ne
    have hyT : y ∈ idealSubmonoid P hP := (mem_idealSubmonoid_iff hP).mpr (Or.inr hyP)
    change y ∈ T at hyT
    rw [hbot] at hyT
    exact hyP.2 (AddSubmonoid.mem_bot.mp hyT)
  have hcone_eq : coneOfSet (T : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ)) :=
    coneOfSet_eq_of_isISemigroup hS hIS_T hT_ne
  have hf_not_T : f ∉ T := by
    rw [mem_frobeniusSliceSubmonoid_iff]
    rintro (rfl | hfX | ⟨_, hff⟩)
    · exact hf_ne rfl
    · exact lt_irrefl _ (hX.1 hfX).2.1
    · exact lt_irrefl _ hff
  have hf_gapT : f ∈ gapSet T := ⟨hcone_eq ▸ hf_cone, hf_not_T⟩
  obtain ⟨_, hfb_max⟩ := frobeniusElem_spec m hCS_T.2 ⟨f, hf_gapT⟩
  have hfb_le_f : monomialOrderEquiv m (frobeniusElem m T) ≤ monomialOrderEquiv m f := by
    have hfb_gap := (frobeniusElem_spec m hCS_T.2 ⟨f, hf_gapT⟩).1
    by_contra hgt
    push Not at hgt
    have hfb_coneS : frobeniusElem m T ∈ coneOfSet (S : Set (Fin p → ℕ)) := hcone_eq ▸ hfb_gap.1
    have hfb_T : frobeniusElem m T ∈ T :=
      (mem_frobeniusSliceSubmonoid_iff m hS hf_ge hX).mpr (Or.inr (Or.inr ⟨hfb_coneS, hgt⟩))
    exact hfb_gap.2 hfb_T
  have hfb_eq : frobeniusElem m T = f :=
    (monomialOrderEquiv m).injective (le_antisymm hfb_le_f (hfb_max f hf_gapT))
  exact ⟨hIS_T, hCS_T, hfb_eq⟩

private lemma coneOfSet_empty_eq_bot (p : ℕ) :
    coneOfSet (∅ : Set (Fin p → ℕ)) = ⊥ := by
  rw [coneOfSet_def, coneHullOfSet_def, Set.image_empty]
  have hbot : PointedCone.hull ℚ (∅ : Set (Fin p → ℚ)) = ⊥ :=
    le_antisymm (Submodule.span_le.mpr (Set.empty_subset _)) bot_le
  rw [hbot]
  ext x
  simp only [PointedCone.mem_latticePoints, Submodule.mem_bot, AddSubmonoid.mem_bot]
  exact ⟨fun hx ↦ toRatVec_injective p (by simpa using hx), fun hx ↦ by simp [hx]⟩

private lemma coneOfSet_bot_eq_bot (p : ℕ) :
    coneOfSet ((⊥ : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ)) = ⊥ := by
  have hsub : ((⊥ : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ)) ⊆
      (coneOfSet (∅ : Set (Fin p → ℕ)) : Set (Fin p → ℕ)) := by
    rintro x rfl
    exact (coneOfSet ∅).zero_mem
  have hmono := coneOfSet_mono hsub
  rw [coneOfSet_coneOfSet, coneOfSet_empty_eq_bot] at hmono
  exact le_antisymm hmono bot_le

private lemma gapSet_bot_eq_empty (p : ℕ) :
    gapSet (⊥ : AddSubmonoid (Fin p → ℕ)) = ∅ := by
  ext x
  rw [gapSet_def, coneOfSet_bot_eq_bot]
  simp

private lemma frobeniusElem_eq_zero_of_gapSet_eq_empty (m : MonomialOrder (Fin p))
    {S : AddSubmonoid (Fin p → ℕ)} (hemp : gapSet S = ∅) :
    frobeniusElem m S = 0 :=
  dite_eq_right (by simp [hemp])

/-- Characterization of `I(S)`-semigroups `T` that are `𝒞`-semigroups with Frobenius element
`Fb(T) = f` under initial-segment finiteness of `𝒞_S`: they are precisely the submonoids
`X ∪ {x ∈ 𝒞_S | x ≻ f} ∪ {0}` for order-closed subsets `X ⊆ A_S(f)`. -/
theorem isISemigroup_and_frobeniusElem_eq_iff (m : MonomialOrder (Fin p))
    {S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S)
    {f : Fin p → ℕ} (hf_cone : f ∈ coneOfSet (S : Set (Fin p → ℕ))) (hf_ne : f ≠ 0)
    (hf_ge : monomialOrderEquiv m (frobeniusElem m S) ≤ monomialOrderEquiv m f)
    (hfin_init : ∀ c ∈ coneOfSet (S : Set (Fin p → ℕ)),
      {x ∈ coneOfSet (S : Set (Fin p → ℕ)) |
        monomialOrderEquiv m x ≤ monomialOrderEquiv m c}.Finite)
    (T : AddSubmonoid (Fin p → ℕ)) :
    (IsISemigroup S T ∧ IsCSemigroup T ∧ frobeniusElem m T = f) ↔
      ∃ X, IsOrderClosedBelow m S f X ∧
        (T : Set (Fin p → ℕ)) =
          insert 0 (X ∪ {x ∈ coneOfSet (S : Set (Fin p → ℕ)) |
            monomialOrderEquiv m f < monomialOrderEquiv m x}) := by
  constructor
  · rintro ⟨hIS_T, hCS_T, hfb_T⟩
    have hT_ne : T ≠ ⊥ := by
      rintro rfl
      rw [frobeniusElem_eq_zero_of_gapSet_eq_empty m (gapSet_bot_eq_empty p)] at hfb_T
      exact hf_ne hfb_T.symm
    have hcone_eq : coneOfSet (T : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ)) :=
      coneOfSet_eq_of_isISemigroup hS hIS_T hT_ne
    have hgapT_ne : (gapSet T).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [frobeniusElem_eq_zero_of_gapSet_eq_empty m hemp] at hfb_T
      exact hf_ne hfb_T.symm
    have hf_gapT : f ∈ gapSet T := hfb_T ▸ (frobeniusElem_spec m hCS_T.2 hgapT_ne).1
    let X : Set (Fin p → ℕ) := ((T : Set (Fin p → ℕ)) \ {0}) ∩ aperyComplementSet m S f
    have hX_closed : IsOrderClosedBelow m S f X := by
      refine ⟨Set.inter_subset_right, fun x hx s hsS hxs ↦ ?_⟩
      have hxs_ideal : x + s ∈ (T : Set (Fin p → ℕ)) \ {0} := hIS_T.2.2 x hx.1 s hsS
      refine ⟨hxs_ideal, isISemigroup_le hIS_T hxs_ideal.1, hxs, ?_⟩
      rintro ⟨s', hs'S, hsum⟩
      exact hx.2.2.2 ⟨s + s', S.add_mem hsS hs'S, by rw [← add_assoc, hsum]⟩
    refine ⟨X, hX_closed, ?_⟩
    ext x
    simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hxT
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        have hx_coneS : x ∈ coneOfSet (S : Set (Fin p → ℕ)) :=
          closure_le_coneOfSet _ (AddSubmonoid.subset_closure (isISemigroup_le hIS_T hxT))
        rcases lt_trichotomy (monomialOrderEquiv m x) (monomialOrderEquiv m f) with
          hlt | heq | hgt
        · left
          refine ⟨⟨hxT, hx0⟩, isISemigroup_le hIS_T hxT, hlt, ?_⟩
          rintro ⟨s, hsS, rfl⟩
          exact hf_gapT.2 (hIS_T.2.2 x ⟨hxT, hx0⟩ s hsS).1
        · exact (hf_gapT.2 ((monomialOrderEquiv m).injective heq ▸ hxT)).elim
        · exact Or.inr ⟨hx_coneS, hgt⟩
    · rintro (rfl | hxX | ⟨hx_coneS, hfx⟩)
      · exact T.zero_mem
      · exact hxX.1.1
      · by_contra hxT
        have hx_gapT : x ∈ gapSet T := ⟨hcone_eq ▸ hx_coneS, hxT⟩
        have hle := (frobeniusElem_spec m hCS_T.2 hgapT_ne).2 x hx_gapT
        rw [hfb_T] at hle
        exact not_lt_of_ge hle hfx
  · rintro ⟨X, hX, hT_eq⟩
    have hT_sub : T = frobeniusSliceSubmonoid m hS hf_ge hX := by
      apply SetLike.coe_injective
      rw [hT_eq, coe_frobeniusSliceSubmonoid]
    rw [hT_sub]
    exact frobeniusSliceSubmonoid_spec m hS hf_cone hf_ne hf_ge hfin_init hX

private lemma coneOfSet_top_eq_top (p : ℕ) :
    coneOfSet ((⊤ : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ)) = ⊤ :=
  le_antisymm le_top (subset_coneOfSet _)

private lemma lex_fin2_lt_iff (x y : Fin 2 → ℕ) :
    monomialOrderEquiv (MonomialOrder.lex : MonomialOrder (Fin 2)) x <
      monomialOrderEquiv (MonomialOrder.lex : MonomialOrder (Fin 2)) y ↔
      x 0 < y 0 ∨ (x 0 = y 0 ∧ x 1 < y 1) := by
  change toLex (Finsupp.addEquivFunOnFinite.symm x) <
      toLex (Finsupp.addEquivFunOnFinite.symm y) ↔ _
  rw [Finsupp.Lex.lt_iff]
  have happ : ∀ (z : Fin 2 → ℕ) (i : Fin 2), (Finsupp.addEquivFunOnFinite.symm z) i = z i :=
    fun _ _ ↦ rfl
  simp only [ofLex_toLex, happ]
  constructor
  · rintro ⟨i, heq, hlt⟩
    fin_cases i
    · exact Or.inl hlt
    · exact Or.inr ⟨heq 0 (by decide), hlt⟩
  · rintro (h0 | ⟨h0, h1⟩)
    · exact ⟨0, fun j hj ↦ (Nat.not_lt_zero j.1 hj).elim, h0⟩
    · refine ⟨1, fun j hj ↦ ?_, h1⟩
      fin_cases j
      · exact h0
      · exact (lt_irrefl _ hj).elim

/-- Explicit counterexample to the converse of Proposition 13 when initial-segment finiteness is
omitted: on `S = ℕ²` with lexicographic monomial order `MonomialOrder.lex`, `f = (1, 0)`, and
`X = ∅`, the slice submonoid `T = {(0, 0)} ∪ {x ∈ ℕ² | x ≻_lex (1, 0)}` is neither a
`𝒞`-semigroup nor an affine semigroup (and hence not an `I(S)`-semigroup). -/
theorem proposition13_converse_counterexample_lex :
    let S : AddSubmonoid (Fin 2 → ℕ) := ⊤
    let m : MonomialOrder (Fin 2) := MonomialOrder.lex
    let f : Fin 2 → ℕ := ![1, 0]
    ∃ (hS : IsCSemigroup S)
      (hf_ge : monomialOrderEquiv m (frobeniusElem m S) ≤ monomialOrderEquiv m f)
      (hX : IsOrderClosedBelow m S f ∅),
      f ∈ coneOfSet (S : Set (Fin 2 → ℕ)) ∧
      f ≠ 0 ∧
      let T := frobeniusSliceSubmonoid m hS hf_ge hX
      (T : Set (Fin 2 → ℕ)) =
        insert 0 (∅ ∪ {x ∈ coneOfSet (S : Set (Fin 2 → ℕ)) |
          monomialOrderEquiv m f < monomialOrderEquiv m x}) ∧
      ¬ IsCSemigroup T ∧
      ¬ IsAffineSemigroup T ∧
      ¬ IsISemigroup S T := by
  let S : AddSubmonoid (Fin 2 → ℕ) := ⊤
  let m : MonomialOrder (Fin 2) := MonomialOrder.lex
  let f : Fin 2 → ℕ := ![1, 0]
  have hS_fg : S.FG := by
    refine AddSubmonoid.isAddFG_iff.mpr ⟨{![1, 0], ![0, 1]}, le_antisymm le_top ?_⟩
    intro x _
    have hx_decomp : x = x 0 • ![1, 0] + x 1 • ![0, 1] := by
      ext i
      fin_cases i <;> simp
    rw [hx_decomp]
    exact (AddSubmonoid.closure _).add_mem
      ((AddSubmonoid.closure _).nsmul_mem
        (AddSubmonoid.subset_closure (by simp)) _)
      ((AddSubmonoid.closure _).nsmul_mem
        (AddSubmonoid.subset_closure (by simp)) _)
  have hconeS : coneOfSet (S : Set (Fin 2 → ℕ)) = ⊤ := coneOfSet_top_eq_top 2
  have hgapS : gapSet S = ∅ := by
    ext x
    rw [gapSet_def, hconeS]
    simp [S]
  have hS : IsCSemigroup S := ⟨hS_fg, by rw [← gapSet_def, hgapS]; exact Set.finite_empty⟩
  have hfb0 : frobeniusElem m S = 0 := frobeniusElem_eq_zero_of_gapSet_eq_empty m hgapS
  have hf_ge : monomialOrderEquiv m (frobeniusElem m S) ≤ monomialOrderEquiv m f := by
    rw [hfb0]
    exact monomialOrderEquiv_zero_le m f
  have hX : IsOrderClosedBelow m S f ∅ := ⟨Set.empty_subset _, by simp⟩
  have hf_cone : f ∈ coneOfSet (S : Set (Fin 2 → ℕ)) := by
    rw [hconeS]
    trivial
  have hf_ne : f ≠ 0 := by decide
  let T := frobeniusSliceSubmonoid m hS hf_ge hX
  have hT_mem_iff : ∀ x : Fin 2 → ℕ, x ∈ T ↔ x = 0 ∨ (1 < x 0 ∨ (1 = x 0 ∧ 0 < x 1)) := by
    intro x
    dsimp only [T]
    rw [mem_frobeniusSliceSubmonoid_iff, hconeS]
    simp only [Set.mem_empty_iff_false, AddSubmonoid.mem_top, true_and]
    rw [lex_fin2_lt_iff]
    dsimp only [f]
    simp
  have hT_not_aff : ¬ IsAffineSemigroup T := by
    intro hT_fg
    obtain ⟨F, hF⟩ := AddSubmonoid.isAddFG_iff.mp hT_fg
    let M : ℕ := ∑ g ∈ F, g 1
    let w : Fin 2 → ℕ := ![1, M + 1]
    have hwT : w ∈ T := (hT_mem_iff w).mpr (Or.inr (Or.inr ⟨rfl, Nat.succ_pos M⟩))
    rw [← hF] at hwT
    have hex_c : ∀ u ∈ AddSubmonoid.closure (F : Set (Fin 2 → ℕ)),
        ∃ c : F → ℕ, ∑ g : F, c g • g.1 = u := by
      intro u hu
      induction hu using AddSubmonoid.closure_induction with
      | mem g hg =>
        refine ⟨fun q ↦ if q = ⟨g, hg⟩ then 1 else 0, ?_⟩
        simp
      | zero => exact ⟨0, by simp⟩
      | add a b _ _ iha ihb =>
        obtain ⟨ca, hca⟩ := iha
        obtain ⟨cb, hcb⟩ := ihb
        exact ⟨ca + cb, by simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib, hca, hcb]⟩
    obtain ⟨c, hc⟩ := hex_c w hwT
    have h0_sum : (∑ g : F, c g * g.1 0) = 1 := by
      have h0 := congrFun hc 0
      simpa [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
    have h1_sum : (∑ g : F, c g * g.1 1) = M + 1 := by
      have h1 := congrFun hc 1
      simpa [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1
    have hge1 : ∀ g : F, g.1 ≠ 0 → 1 ≤ g.1 0 := by
      intro g hg0
      have hgT : g.1 ∈ T := by
        rw [← hF]
        exact AddSubmonoid.subset_closure g.2
      rcases (hT_mem_iff g.1).mp hgT with h0 | hgt
      · exact (hg0 h0).elim
      · omega
    have hle1 : ∀ g : F, c g * g.1 1 ≤ g.1 1 := by
      intro g
      by_cases hg0 : g.1 = 0
      · simp [hg0]
      · have hg0_pos : 1 ≤ g.1 0 := hge1 g hg0
        have hterm_le : c g * g.1 0 ≤ 1 := by
          calc
            c g * g.1 0 ≤ ∑ q : F, c q * q.1 0 :=
              Finset.single_le_sum (f := fun q : F ↦ c q * q.1 0)
                (fun q _ ↦ Nat.zero_le _) (Finset.mem_univ g)
            _ = 1 := h0_sum
        have hcg_le : c g ≤ 1 := by nlinarith
        simpa using Nat.mul_le_mul_right (g.1 1) hcg_le
    have hsum1_le : (∑ g : F, c g * g.1 1) ≤ M := by
      calc
        (∑ g : F, c g * g.1 1) ≤ ∑ g : F, g.1 1 := Finset.sum_le_sum fun g _ ↦ hle1 g
        _ = M := by
          dsimp only [M]
          exact Finset.sum_coe_sort F (fun g ↦ g 1)
    omega
  refine ⟨hS, hf_ge, hX, hf_cone, hf_ne, ?_, fun hCS ↦ hT_not_aff hCS.1,
    hT_not_aff, fun hIS ↦ hT_not_aff hIS.1⟩
  exact coe_frobeniusSliceSubmonoid m hS hf_ge hX

/-- Output of the fixed-Frobenius enumeration algorithm: returns `∅` when `f ≺ Fb(S)`, and
otherwise returns `{X ∪ {x ∈ 𝒞_S | x ≻ f} ∪ {0} | X ⊆ A_S(f) order-closed below f}`. -/
noncomputable def computeISemigroupsFixedFb (m : MonomialOrder (Fin p))
    (S : AddSubmonoid (Fin p → ℕ)) (f : Fin p → ℕ) : Set (AddSubmonoid (Fin p → ℕ)) :=
  if monomialOrderEquiv m f < monomialOrderEquiv m (frobeniusElem m S) then ∅
  else
    {T : AddSubmonoid (Fin p → ℕ) | ∃ X, IsOrderClosedBelow m S f X ∧
      (T : Set (Fin p → ℕ)) =
        insert 0 (X ∪ {x ∈ coneOfSet (S : Set (Fin p → ℕ)) |
          monomialOrderEquiv m f < monomialOrderEquiv m x})}

/-- Definitional unfolding of `computeISemigroupsFixedFb`. -/
lemma computeISemigroupsFixedFb_def (m : MonomialOrder (Fin p))
    (S : AddSubmonoid (Fin p → ℕ)) (f : Fin p → ℕ) :
    computeISemigroupsFixedFb m S f =
      if monomialOrderEquiv m f < monomialOrderEquiv m (frobeniusElem m S) then ∅
      else
        {T : AddSubmonoid (Fin p → ℕ) | ∃ X, IsOrderClosedBelow m S f X ∧
          (T : Set (Fin p → ℕ)) =
            insert 0 (X ∪ {x ∈ coneOfSet (S : Set (Fin p → ℕ)) |
              monomialOrderEquiv m f < monomialOrderEquiv m x})} :=
  rfl

/-- Correctness of the fixed-Frobenius enumeration algorithm under initial-segment finiteness of
`𝒞_S`. -/
theorem mem_computeISemigroupsFixedFb_iff (m : MonomialOrder (Fin p))
    {S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S)
    {f : Fin p → ℕ} (hf_cone : f ∈ coneOfSet (S : Set (Fin p → ℕ))) (hf_ne : f ≠ 0)
    (hfin_init : ∀ c ∈ coneOfSet (S : Set (Fin p → ℕ)),
      {x ∈ coneOfSet (S : Set (Fin p → ℕ)) |
        monomialOrderEquiv m x ≤ monomialOrderEquiv m c}.Finite)
    (T : AddSubmonoid (Fin p → ℕ)) :
    T ∈ computeISemigroupsFixedFb m S f ↔
      IsISemigroup S T ∧ IsCSemigroup T ∧ frobeniusElem m T = f := by
  rw [computeISemigroupsFixedFb_def]
  split_ifs with hlt
  · simp only [Set.mem_empty_iff_false, false_iff, not_and]
    intro hIS_T hCS_T hfb_T
    have hT_ne : T ≠ ⊥ := by
      rintro rfl
      rw [frobeniusElem_eq_zero_of_gapSet_eq_empty m (gapSet_bot_eq_empty p)] at hfb_T
      exact hf_ne hfb_T.symm
    have hcone_eq := coneOfSet_eq_of_isISemigroup hS hIS_T hT_ne
    have hgap_sub := gapSet_subset_of_coneOfSet_eq (isISemigroup_le hIS_T) hcone_eq
    have hgapT_ne : (gapSet T).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [frobeniusElem_eq_zero_of_gapSet_eq_empty m hemp] at hfb_T
      exact hf_ne hfb_T.symm
    by_cases hgapS_ne : (gapSet S).Nonempty
    · have hfbS_gapT : frobeniusElem m S ∈ gapSet T :=
        hgap_sub (frobeniusElem_spec m hS.2 hgapS_ne).1
      have hle := (frobeniusElem_spec m hCS_T.2 hgapT_ne).2 (frobeniusElem m S) hfbS_gapT
      rw [hfb_T] at hle
      exact not_lt_of_ge hle hlt
    · rw [Set.not_nonempty_iff_eq_empty] at hgapS_ne
      rw [frobeniusElem_eq_zero_of_gapSet_eq_empty m hgapS_ne] at hlt
      exact not_lt_of_ge (monomialOrderEquiv_zero_le m f) hlt
  · exact (isISemigroup_and_frobeniusElem_eq_iff m hS hf_cone hf_ne (not_lt.mp hlt)
      hfin_init T).symm

/-- `computeISemigroupsFixedFb m S f` is finite under initial-segment finiteness of `𝒞_S`. -/
theorem finite_computeISemigroupsFixedFb (m : MonomialOrder (Fin p))
    {S : AddSubmonoid (Fin p → ℕ)}
    {f : Fin p → ℕ} (hf_cone : f ∈ coneOfSet (S : Set (Fin p → ℕ)))
    (hfin_init : ∀ c ∈ coneOfSet (S : Set (Fin p → ℕ)),
      {x ∈ coneOfSet (S : Set (Fin p → ℕ)) |
        monomialOrderEquiv m x ≤ monomialOrderEquiv m c}.Finite) :
    (computeISemigroupsFixedFb m S f).Finite := by
  rw [computeISemigroupsFixedFb_def]
  split_ifs
  · exact Set.finite_empty
  · have hA_fin : (aperyComplementSet m S f).Finite := by
      refine (hfin_init f hf_cone).subset fun x hx ↦ ?_
      exact ⟨closure_le_coneOfSet _ (AddSubmonoid.subset_closure hx.1), hx.2.1.le⟩
    let φ : Set (Fin p → ℕ) → Set (Fin p → ℕ) := fun X ↦
      insert 0 (X ∪ {x ∈ coneOfSet (S : Set (Fin p → ℕ)) |
        monomialOrderEquiv m f < monomialOrderEquiv m x})
    have himg_fin : (φ '' Set.powerset (aperyComplementSet m S f)).Finite :=
      hA_fin.powerset.image φ
    refine Set.Finite.of_finite_image (himg_fin.subset ?_) (SetLike.coe_injective.injOn)
    rintro _ ⟨T, ⟨X, hX, hT⟩, rfl⟩
    exact ⟨X, hX.1, hT.symm⟩

end FixedFrobenius

/-! ### Fixed `i`-Multiplicities: Finiteness, Non-Emptiness, and Enumeration -/

section FixedMultiplicity

variable {p : ℕ}

/-- The set `{mult_i(S) | i ∈ [t]}` of all `i`-multiplicities of `S` along the extremal rays of
`𝒞_S`. -/
noncomputable def rayMultiplicitySet (S : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  Set.range (rayMultiplicity S)

/-- Definitional unfolding of `rayMultiplicitySet`. -/
lemma rayMultiplicitySet_def (S : AddSubmonoid (Fin p → ℕ)) :
    rayMultiplicitySet S = Set.range (rayMultiplicity S) :=
  rfl

/-- Membership in `rayMultiplicitySet S`. -/
@[simp, grind =]
lemma mem_rayMultiplicitySet_iff {S : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ rayMultiplicitySet S ↔ ∃ τ : ExtremalRay S, rayMultiplicity S τ = x :=
  Iff.rfl

private noncomputable def extremalRayOfConeEq {S T : AddSubmonoid (Fin p → ℕ)}
    (hcone : coneOfSet (T : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ)))
    (τ' : ExtremalRay T) : ExtremalRay S :=
  let F : SaturatedAddSubmonoid (coneOfSet (S : Set (Fin p → ℕ))) :=
    { carrier := {x : coneOfSet (S : Set (Fin p → ℕ)) |
        (⟨x.1, hcone.symm ▸ x.2⟩ : coneOfSet (T : Set (Fin p → ℕ))) ∈ τ'.1}
      zero_mem' := τ'.1.zero_mem
      add_mem' := fun ha hb ↦ τ'.1.add_mem ha hb
      addSaturated := fun {a b} hab ↦ τ'.1.addSaturated hab }
  ⟨F, by
    let e : τ'.1 ≃+ F :=
      { toFun := fun x ↦ ⟨⟨x.1.1, hcone ▸ x.1.2⟩, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1.1, hcone.symm ▸ y.1.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    rw [← AffineAddMonoid.dim_congr e, τ'.2]⟩

private lemma extremalRaySet_extremalRayOfConeEq {S T : AddSubmonoid (Fin p → ℕ)}
    (hcone : coneOfSet (T : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ)))
    (τ' : ExtremalRay T) :
    extremalRaySet (extremalRayOfConeEq hcone τ') = extremalRaySet τ' := by
  ext x
  simp only [extremalRaySet_def, Set.mem_image, SetLike.mem_coe, extremalRayOfConeEq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y.1, hcone.symm ▸ y.2⟩, hy, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z.1, hcone ▸ z.2⟩, hz, rfl⟩

private lemma eq_bot_of_isEmpty_extremalRay {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (hemp : IsEmpty (ExtremalRay S)) : S = ⊥ := by
  have hcone := coneOfSet_eq_coneOfSet_extremalRays hS
  have hunion : (⋃ τ : ExtremalRay S, extremalRaySet τ) = ∅ := Set.iUnion_of_empty _
  rw [hunion, coneOfSet_empty_eq_bot] at hcone
  refine le_antisymm ?_ bot_le
  intro s hsS
  have hs_cone : s ∈ coneOfSet (S : Set (Fin p → ℕ)) :=
    closure_le_coneOfSet _ (AddSubmonoid.subset_closure hsS)
  rw [hcone] at hs_cone
  exact hs_cone

private lemma rayMultiplicitySet_eq_range_of_cone_eq {S T : AddSubmonoid (Fin p → ℕ)}
    (hT : T.FG)
    (hcone : coneOfSet (T : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ)))
    {m_ray : ExtremalRay S → (Fin p → ℕ)}
    (hm_ray : ∀ τ : ExtremalRay S, m_ray τ ∈ extremalRaySet τ ∩ (S : Set (Fin p → ℕ)) ∧ m_ray τ ≠ 0)
    (hmem : ∀ τ : ExtremalRay S, m_ray τ ∈ T)
    (hge : ∀ (τ : ExtremalRay S) {x : Fin p → ℕ},
      x ∈ T → x ≠ 0 → x ∈ extremalRaySet τ → m_ray τ ≤ x) :
    rayMultiplicitySet T = Set.range m_ray := by
  ext y
  simp only [mem_rayMultiplicitySet_iff, Set.mem_range]
  constructor
  · rintro ⟨τ', rfl⟩
    let τ : ExtremalRay S := extremalRayOfConeEq hcone τ'
    have hset : extremalRaySet τ = extremalRaySet τ' := extremalRaySet_extremalRayOfConeEq hcone τ'
    have hle1 : rayMultiplicity T τ' ≤ m_ray τ :=
      rayMultiplicity_le_of_mem hT τ' (hset ▸ (hm_ray τ).1.1) (hmem τ) (hm_ray τ).2
    have hle2 : m_ray τ ≤ rayMultiplicity T τ' :=
      hge τ (rayMultiplicity_mem hT τ') (rayMultiplicity_ne_zero hT τ')
        (hset.symm ▸ rayMultiplicity_mem_extremalRaySet hT τ')
    exact ⟨τ, le_antisymm hle2 hle1⟩
  · rintro ⟨τ, rfl⟩
    let τ' : ExtremalRay T := extremalRayOfConeEq hcone.symm τ
    have hset : extremalRaySet τ' = extremalRaySet τ :=
      extremalRaySet_extremalRayOfConeEq hcone.symm τ
    have hle1 : rayMultiplicity T τ' ≤ m_ray τ :=
      rayMultiplicity_le_of_mem hT τ' (hset.symm ▸ (hm_ray τ).1.1) (hmem τ) (hm_ray τ).2
    have hle2 : m_ray τ ≤ rayMultiplicity T τ' :=
      hge τ (rayMultiplicity_mem hT τ') (rayMultiplicity_ne_zero hT τ')
        (hset ▸ rayMultiplicity_mem_extremalRaySet hT τ')
    exact ⟨τ', le_antisymm hle1 hle2⟩

/-- The ideal `(M + S)` generated in `S` by `M = Set.range m_ray`. -/
theorem fixedMultBaseIdeal {S : AddSubmonoid (Fin p → ℕ)}
    {m_ray : ExtremalRay S → (Fin p → ℕ)}
    (hm_ray : ∀ τ : ExtremalRay S,
      m_ray τ ∈ extremalRaySet τ ∩ (S : Set (Fin p → ℕ)) ∧ m_ray τ ≠ 0) :
    IsSemigroupIdeal S (idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))) := by
  refine idealAddSet_isSemigroupIdeal ?_
  rintro _ ⟨τ, rfl⟩
  exact (hm_ray τ).1.2

/-- The minimal `I(S)`-semigroup `(M + S) ∪ {0}` having `i`-multiplicities `M = Set.range m_ray`. -/
noncomputable def fixedMultBaseSubmonoid {S : AddSubmonoid (Fin p → ℕ)}
    {m_ray : ExtremalRay S → (Fin p → ℕ)}
    (hm_ray : ∀ τ : ExtremalRay S,
      m_ray τ ∈ extremalRaySet τ ∩ (S : Set (Fin p → ℕ)) ∧ m_ray τ ≠ 0) :
    AddSubmonoid (Fin p → ℕ) :=
  idealSubmonoid (idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))) (fixedMultBaseIdeal hm_ray)

/-- Carrier set of `fixedMultBaseSubmonoid`. -/
@[simp]
theorem coe_fixedMultBaseSubmonoid {S : AddSubmonoid (Fin p → ℕ)}
    {m_ray : ExtremalRay S → (Fin p → ℕ)}
    (hm_ray : ∀ τ : ExtremalRay S,
      m_ray τ ∈ extremalRaySet τ ∩ (S : Set (Fin p → ℕ)) ∧ m_ray τ ≠ 0) :
    (fixedMultBaseSubmonoid hm_ray : Set (Fin p → ℕ)) =
      insert 0 (idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))) :=
  rfl

/-- `fixedMultBaseSubmonoid hm_ray` is an `I(S)`-semigroup and a `𝒞`-semigroup with
`rayMultiplicitySet` equal to `Set.range m_ray`. -/
theorem fixedMultBaseSubmonoid_spec {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup S) {m_ray : ExtremalRay S → (Fin p → ℕ)}
    (hm_ray : ∀ τ : ExtremalRay S,
      m_ray τ ∈ extremalRaySet τ ∩ (S : Set (Fin p → ℕ)) ∧ m_ray τ ≠ 0) :
    let T₀ := fixedMultBaseSubmonoid hm_ray
    IsISemigroup S T₀ ∧ IsCSemigroup T₀ ∧ rayMultiplicitySet T₀ = Set.range m_ray := by
  classical
  let T₀ := fixedMultBaseSubmonoid hm_ray
  have hbot_fg : (⊥ : AddSubmonoid (Fin p → ℕ)).FG :=
    AddSubmonoid.isAddFG_iff.mpr ⟨∅, by simp⟩
  by_cases hemp : IsEmpty (ExtremalRay S)
  · have hS_bot : S = ⊥ := eq_bot_of_isEmpty_extremalRay hS.1 hemp
    have hT₀_bot : T₀ = ⊥ := le_antisymm (hS_bot ▸ idealSubmonoid_le _) bot_le
    refine ⟨?_, ?_, ?_⟩
    · change IsISemigroup S T₀
      rw [hT₀_bot, hS_bot]
      exact isISemigroup_self hbot_fg
    · change IsCSemigroup T₀
      rw [hT₀_bot]
      exact ⟨hbot_fg, by rw [← gapSet_def, gapSet_bot_eq_empty]; exact Set.finite_empty⟩
    · change rayMultiplicitySet T₀ = Set.range m_ray
      rw [hT₀_bot]
      ext x
      simp only [mem_rayMultiplicitySet_iff, Set.mem_range]
      exact ⟨fun ⟨τ, _⟩ ↦ ((hS_bot ▸ hemp).false τ).elim, fun ⟨τ, _⟩ ↦ (hemp.false τ).elim⟩
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨τ₀⟩ := hemp
    have hP₀ := fixedMultBaseIdeal hm_ray
    have hP₀_ne : (idealAddSet (Set.range m_ray) (S : Set (Fin p → ℕ))).Nonempty :=
      ⟨m_ray τ₀, m_ray τ₀, ⟨τ₀, rfl⟩, 0, S.zero_mem, add_zero _⟩
    have : Finite (ExtremalRay S) := finite_extremalRay hS.1
    have : Fintype (ExtremalRay S) := Fintype.ofFinite (ExtremalRay S)
    have hCS_T₀ : IsCSemigroup T₀ := by
      refine (isCSemigroup_idealSubmonoid_iff hS hP₀ hP₀_ne).mpr
        ⟨Finset.univ.image m_ray, ?_, ?_⟩
      · rw [Finset.coe_image]
        rintro _ ⟨τ, -, rfl⟩
        exact ⟨⟨m_ray τ, ⟨τ, rfl⟩, 0, S.zero_mem, add_zero _⟩, (hm_ray τ).2⟩
      · intro τ
        exact ⟨m_ray τ, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ τ)),
          (hm_ray τ).1.1⟩
    have hIS_T₀ : IsISemigroup S T₀ := isISemigroup_idealSubmonoid hP₀ hCS_T₀.1
    have hT₀_ne : T₀ ≠ ⊥ := by
      intro hbot
      have hmem : m_ray τ₀ ∈ T₀ :=
        Or.inr ⟨m_ray τ₀, ⟨τ₀, rfl⟩, 0, S.zero_mem, add_zero _⟩
      rw [hbot] at hmem
      exact (hm_ray τ₀).2 (AddSubmonoid.mem_bot.mp hmem)
    have hcone_eq : coneOfSet (T₀ : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ)) :=
      coneOfSet_eq_of_isISemigroup hS hIS_T₀ hT₀_ne
    refine ⟨hIS_T₀, hCS_T₀, ?_⟩
    refine rayMultiplicitySet_eq_range_of_cone_eq hCS_T₀.1 hcone_eq hm_ray ?_ ?_
    · intro τ
      exact Or.inr ⟨m_ray τ, ⟨τ, rfl⟩, 0, S.zero_mem, add_zero _⟩
    · intro τ x hxT₀ hx0 hxτ
      rcases hxT₀ with rfl | ⟨_, ⟨τ₁, rfl⟩, s, hsS, rfl⟩
      · exact (hx0 rfl).elim
      · have hm₁_cone : m_ray τ₁ ∈ coneOfSet (S : Set (Fin p → ℕ)) :=
          extremalRaySet_subset_cone τ₁ (hm_ray τ₁).1.1
        have hs_cone : s ∈ coneOfSet (S : Set (Fin p → ℕ)) :=
          closure_le_coneOfSet _ (AddSubmonoid.subset_closure hsS)
        have hm₁_mem_τ : m_ray τ₁ ∈ extremalRaySet τ :=
          ((mem_extremalRaySet_add_iff τ hm₁_cone hs_cone).mp hxτ).1
        have hτ_eq : τ₁ = τ := by
          by_contra hne
          have hinter : m_ray τ₁ ∈ extremalRaySet τ₁ ∩ extremalRaySet τ :=
            ⟨(hm_ray τ₁).1.1, hm₁_mem_τ⟩
          rw [extremalRaySet_inter_eq_zero hS.1 hne, Set.mem_singleton_iff] at hinter
          exact (hm_ray τ₁).2 hinter
        subst hτ_eq
        intro j
        exact Nat.le_add_right _ _

/-- **Lemma 15**: For a `𝒞`-semigroup `S` and a choice `m_ray : ExtremalRay S → (Fin p → ℕ)` of
non-zero elements `m_ray τ ∈ τ ∩ S`, the set of `I(S)`-semigroups `T` with
`rayMultiplicitySet T = Set.range m_ray` is non-empty and finite. -/
theorem finite_and_nonempty_isISemigroup_fixedMult {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup S) {m_ray : ExtremalRay S → (Fin p → ℕ)}
    (hm_ray : ∀ τ : ExtremalRay S,
      m_ray τ ∈ extremalRaySet τ ∩ (S : Set (Fin p → ℕ)) ∧ m_ray τ ≠ 0) :
    {T : AddSubmonoid (Fin p → ℕ) |
      IsISemigroup S T ∧ rayMultiplicitySet T = Set.range m_ray}.Nonempty ∧
    {T : AddSubmonoid (Fin p → ℕ) |
      IsISemigroup S T ∧ rayMultiplicitySet T = Set.range m_ray}.Finite := by
  obtain ⟨hIS_T₀, _, hmult_T₀⟩ := fixedMultBaseSubmonoid_spec hS hm_ray
  refine ⟨⟨fixedMultBaseSubmonoid hm_ray, hIS_T₀, hmult_T₀⟩, ?_⟩
  by_cases hemp : IsEmpty (ExtremalRay S)
  · have hS_bot : S = ⊥ := eq_bot_of_isEmpty_extremalRay hS.1 hemp
    refine (Set.finite_singleton (⊥ : AddSubmonoid (Fin p → ℕ))).subset ?_
    rintro T ⟨hIS_T, _⟩
    exact le_antisymm (hS_bot ▸ isISemigroup_le hIS_T) bot_le
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨τ₀⟩ := hemp
    have hT₀_ne : fixedMultBaseSubmonoid hm_ray ≠ ⊥ := by
      intro hbot
      have hmem : m_ray τ₀ ∈ fixedMultBaseSubmonoid hm_ray :=
        Or.inr ⟨m_ray τ₀, ⟨τ₀, rfl⟩, 0, S.zero_mem, add_zero _⟩
      rw [hbot] at hmem
      exact (hm_ray τ₀).2 (AddSubmonoid.mem_bot.mp hmem)
    let B : Set (Fin p → ℕ) :=
      (S : Set (Fin p → ℕ)) \ (fixedMultBaseSubmonoid hm_ray : Set (Fin p → ℕ))
    have hB_fin : B.Finite := finite_sdiff_of_isISemigroup hS hIS_T₀ hT₀_ne
    let φ : Set (Fin p → ℕ) → Set (Fin p → ℕ) := fun X ↦
      insert 0 (idealAddSet (Set.range m_ray ∪ X) (S : Set (Fin p → ℕ)))
    have himg_fin : (φ '' Set.powerset B).Finite := hB_fin.powerset.image φ
    refine Set.Finite.of_finite_image (himg_fin.subset ?_) (SetLike.coe_injective.injOn)
    rintro _ ⟨T, ⟨hIS_T, hmult_T⟩, rfl⟩
    have hT_ne : T ≠ ⊥ := by
      rintro rfl
      have hmem_range : m_ray τ₀ ∈ rayMultiplicitySet (⊥ : AddSubmonoid (Fin p → ℕ)) :=
        hmult_T ▸ ⟨τ₀, rfl⟩
      obtain ⟨τ', _⟩ := hmem_range
      have hne_ray := exists_mem_extremalRaySet_inter_ne_zero τ'
      obtain ⟨_, _, hx_bot, hx0⟩ := hne_ray
      exact hx0 (AddSubmonoid.mem_bot.mp hx_bot)
    have hcone_eq : coneOfSet (T : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ)) :=
      coneOfSet_eq_of_isISemigroup hS hIS_T hT_ne
    have hrange_sub_imsg : Set.range m_ray ⊆ imsg S ((T : Set (Fin p → ℕ)) \ {0}) := by
      rintro _ ⟨τ, rfl⟩
      let τ' : ExtremalRay T := extremalRayOfConeEq hcone_eq.symm τ
      have hset : extremalRaySet τ' = extremalRaySet τ :=
        extremalRaySet_extremalRayOfConeEq hcone_eq.symm τ
      have hmult_τ' : rayMultiplicity T τ' = m_ray τ := by
        have hmem_r : rayMultiplicity T τ' ∈ Set.range m_ray := hmult_T ▸ ⟨τ', rfl⟩
        obtain ⟨τ₁, hτ₁⟩ := hmem_r
        have hinter : rayMultiplicity T τ' ∈ extremalRaySet τ₁ ∩ extremalRaySet τ :=
          ⟨hτ₁ ▸ (hm_ray τ₁).1.1, hset ▸ rayMultiplicity_mem_extremalRaySet hIS_T.1 τ'⟩
        have hτ_eq : τ₁ = τ := by
          by_contra hne
          rw [extremalRaySet_inter_eq_zero hS.1 hne, Set.mem_singleton_iff] at hinter
          exact rayMultiplicity_ne_zero hIS_T.1 τ' hinter
        rw [← hτ₁, hτ_eq]
      rw [imsg_eq_minimalsLe, mem_minimalsLe_iff]
      refine ⟨⟨hmult_τ' ▸ rayMultiplicity_mem hIS_T.1 τ', (hm_ray τ).2⟩, ?_⟩
      rintro y ⟨hyT, hy0⟩ ⟨s, hsS, hys⟩
      have hy_cone : y ∈ coneOfSet (S : Set (Fin p → ℕ)) :=
        closure_le_coneOfSet _ (AddSubmonoid.subset_closure (isISemigroup_le hIS_T hyT))
      have hs_cone : s ∈ coneOfSet (S : Set (Fin p → ℕ)) :=
        closure_le_coneOfSet _ (AddSubmonoid.subset_closure hsS)
      have hy_ray : y ∈ extremalRaySet τ :=
        ((mem_extremalRaySet_add_iff τ hy_cone hs_cone).mp (hys ▸ (hm_ray τ).1.1)).1
      have hle_min : m_ray τ ≤ y :=
        hmult_τ' ▸ rayMultiplicity_le_of_mem hIS_T.1 τ' (hset ▸ hy_ray) hyT hy0
      ext j
      have hj1 : m_ray τ j ≤ y j := hle_min j
      have hj2 : y j + s j = m_ray τ j := congrFun hys j
      omega
    let X : Set (Fin p → ℕ) := imsg S ((T : Set (Fin p → ℕ)) \ {0}) \ Set.range m_ray
    have hX_sub_B : X ⊆ B := by
      intro x hx
      have hx_imsg : x ∈ imsg S ((T : Set (Fin p → ℕ)) \ {0}) := hx.1
      have hx_ideal : x ∈ (T : Set (Fin p → ℕ)) \ {0} := hx_imsg.1
      refine ⟨isISemigroup_le hIS_T hx_ideal.1, ?_⟩
      rw [coe_fixedMultBaseSubmonoid]
      rintro (rfl | ⟨_, ⟨τ, rfl⟩, s, hsS, hms⟩)
      · exact hx_ideal.2 rfl
      · have hm_ideal : m_ray τ ∈ (T : Set (Fin p → ℕ)) \ {0} := (hrange_sub_imsg ⟨τ, rfl⟩).1
        have heq := hx_imsg.2 (m_ray τ) hm_ideal ⟨s, hsS, hms⟩
        exact hx.2 ⟨τ, heq⟩
    have himsg_union : imsg S ((T : Set (Fin p → ℕ)) \ {0}) = Set.range m_ray ∪ X := by
      ext x
      simp only [X, Set.mem_union, Set.mem_sdiff]
      constructor
      · intro hx
        by_cases hm : x ∈ Set.range m_ray
        · exact Or.inl hm
        · exact Or.inr ⟨hx, hm⟩
      · rintro (hm | ⟨hx, _⟩)
        · exact hrange_sub_imsg hm
        · exact hx
    refine ⟨X, hX_sub_B, ?_⟩
    dsimp only [φ]
    rw [← himsg_union, imsg_eq_minimalsLe, idealAddSet_minimalsLe_eq hS.1 hIS_T.2]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨hxT, _⟩)
      · exact T.zero_mem
      · exact hxT
    · intro hxT
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr ⟨hxT, hx0⟩

/-- Candidate elements in `ℋ((M + S) ∪ {0}) ∩ S` that do not lie strictly below `m_ray τ` along
any extremal ray `τ` of `𝒞_S`. -/
noncomputable def fixedMultCandidateSet {S : AddSubmonoid (Fin p → ℕ)}
    {m_ray : ExtremalRay S → (Fin p → ℕ)}
    (hm_ray : ∀ τ : ExtremalRay S,
      m_ray τ ∈ extremalRaySet τ ∩ (S : Set (Fin p → ℕ)) ∧ m_ray τ ≠ 0) :
    Set (Fin p → ℕ) :=
  {x ∈ gapSet (fixedMultBaseSubmonoid hm_ray) ∩ (S : Set (Fin p → ℕ)) |
    ∀ τ : ExtremalRay S, x ∈ extremalRaySet τ → m_ray τ ≤ x}

/-- Output of the fixed-multiplicity enumeration algorithm: all submonoids
`((M ∪ X) + S) ∪ {0}` for subsets `X ⊆ fixedMultCandidateSet hm_ray`. -/
noncomputable def computeISemigroupsFixedMult {S : AddSubmonoid (Fin p → ℕ)}
    {m_ray : ExtremalRay S → (Fin p → ℕ)}
    (hm_ray : ∀ τ : ExtremalRay S,
      m_ray τ ∈ extremalRaySet τ ∩ (S : Set (Fin p → ℕ)) ∧ m_ray τ ≠ 0) :
    Set (AddSubmonoid (Fin p → ℕ)) :=
  {T : AddSubmonoid (Fin p → ℕ) | ∃ X ⊆ fixedMultCandidateSet hm_ray,
    (T : Set (Fin p → ℕ)) =
      insert 0 (idealAddSet (Set.range m_ray ∪ X) (S : Set (Fin p → ℕ)))}

/-- Definitional unfolding of `computeISemigroupsFixedMult`. -/
lemma computeISemigroupsFixedMult_def {S : AddSubmonoid (Fin p → ℕ)}
    {m_ray : ExtremalRay S → (Fin p → ℕ)}
    (hm_ray : ∀ τ : ExtremalRay S,
      m_ray τ ∈ extremalRaySet τ ∩ (S : Set (Fin p → ℕ)) ∧ m_ray τ ≠ 0) :
    computeISemigroupsFixedMult hm_ray =
      {T : AddSubmonoid (Fin p → ℕ) | ∃ X ⊆ fixedMultCandidateSet hm_ray,
        (T : Set (Fin p → ℕ)) =
          insert 0 (idealAddSet (Set.range m_ray ∪ X) (S : Set (Fin p → ℕ)))} :=
  rfl

/-- Correctness of the fixed-multiplicity enumeration algorithm: `computeISemigroupsFixedMult`
enumerates precisely all `I(S)`-semigroups `T` with `rayMultiplicitySet T = Set.range m_ray`. -/
theorem mem_computeISemigroupsFixedMult_iff {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup S) {m_ray : ExtremalRay S → (Fin p → ℕ)}
    (hm_ray : ∀ τ : ExtremalRay S,
      m_ray τ ∈ extremalRaySet τ ∩ (S : Set (Fin p → ℕ)) ∧ m_ray τ ≠ 0)
    (T : AddSubmonoid (Fin p → ℕ)) :
    T ∈ computeISemigroupsFixedMult hm_ray ↔
      IsISemigroup S T ∧ rayMultiplicitySet T = Set.range m_ray := by
  obtain ⟨hIS_T₀, hCS_T₀, _⟩ := fixedMultBaseSubmonoid_spec hS hm_ray
  let T₀ := fixedMultBaseSubmonoid hm_ray
  have hbot_fg : (⊥ : AddSubmonoid (Fin p → ℕ)).FG :=
    AddSubmonoid.isAddFG_iff.mpr ⟨∅, by simp⟩
  constructor
  · rintro ⟨X, hX_sub, hT_eq⟩
    have hMX_sub_S : Set.range m_ray ∪ X ⊆ (S : Set (Fin p → ℕ)) := by
      rintro x (⟨τ, rfl⟩ | hxX)
      · exact (hm_ray τ).1.2
      · exact (hX_sub hxX).1.2
    have hPX : IsSemigroupIdeal S (idealAddSet (Set.range m_ray ∪ X) (S : Set (Fin p → ℕ))) :=
      idealAddSet_isSemigroupIdeal hMX_sub_S
    have hT_is_idealSub : T = idealSubmonoid _ hPX := SetLike.coe_injective hT_eq
    have hT₀_le_T : T₀ ≤ T := by
      intro x hx
      change x ∈ (T : Set (Fin p → ℕ))
      rw [hT_eq]
      rcases hx with rfl | ⟨m, hm, s, hsS, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨m, Or.inl hm, s, hsS, rfl⟩
    have hT_le_S : T ≤ S := by
      rw [hT_is_idealSub]
      exact idealSubmonoid_le hPX
    by_cases hemp : IsEmpty (ExtremalRay S)
    · have hS_bot : S = ⊥ := eq_bot_of_isEmpty_extremalRay hS.1 hemp
      have hT_bot : T = ⊥ := le_antisymm (hS_bot ▸ hT_le_S) bot_le
      rw [hT_bot]
      refine ⟨?_, ?_⟩
      · rw [hS_bot]
        exact isISemigroup_self hbot_fg
      · ext x
        simp only [mem_rayMultiplicitySet_iff, Set.mem_range]
        exact ⟨fun ⟨τ, _⟩ ↦ ((hS_bot ▸ hemp).false τ).elim, fun ⟨τ, _⟩ ↦ (hemp.false τ).elim⟩
    · rw [not_isEmpty_iff] at hemp
      obtain ⟨τ₀⟩ := hemp
      have hT₀_ne : T₀ ≠ ⊥ := by
        intro hbot
        have hmem : m_ray τ₀ ∈ T₀ :=
          Or.inr ⟨m_ray τ₀, ⟨τ₀, rfl⟩, 0, S.zero_mem, add_zero _⟩
        rw [hbot] at hmem
        exact (hm_ray τ₀).2 (AddSubmonoid.mem_bot.mp hmem)
      have hcone_T₀ : coneOfSet (T₀ : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ)) :=
        coneOfSet_eq_of_isISemigroup hS hIS_T₀ hT₀_ne
      have hcone_eq : coneOfSet (T : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ)) :=
        le_antisymm (coneOfSet_mono hT_le_S) (hcone_T₀ ▸ coneOfSet_mono hT₀_le_T)
      have hgap_sub : gapSet T ⊆ gapSet T₀ := gapSet_subset_of_coneOfSet_eq hT₀_le_T
        (hcone_T₀.trans hcone_eq.symm)
      have hgapT_fin : (gapSet T).Finite := hCS_T₀.2.subset hgap_sub
      have hconeP_fg :
          (coneOfSet (idealAddSet (Set.range m_ray ∪ X) (S : Set (Fin p → ℕ)))).FG := by
        have hce := coneOfSet_idealSubmonoid hPX
        rw [← hT_is_idealSub, hcone_eq] at hce
        rw [← hce]
        exact coneOfSet_fg_of_fg hS.1
      have hT_aff : IsAffineSemigroup T := by
        rw [hT_is_idealSub]
        exact (isAffineSemigroup_idealSubmonoid_iff hPX).mpr hconeP_fg
      have hIS_T : IsISemigroup S T := by
        rw [hT_is_idealSub]
        exact isISemigroup_idealSubmonoid hPX (hT_is_idealSub ▸ hT_aff)
      have hmult_T : rayMultiplicitySet T = Set.range m_ray := by
        refine rayMultiplicitySet_eq_range_of_cone_eq hT_aff hcone_eq hm_ray ?_ ?_
        · intro τ
          exact hT₀_le_T (Or.inr ⟨m_ray τ, ⟨τ, rfl⟩, 0, S.zero_mem, add_zero _⟩)
        · intro τ x hxT hx0 hxτ
          change x ∈ (T : Set (Fin p → ℕ)) at hxT
          rw [hT_eq] at hxT
          rcases hxT with rfl | ⟨z, hzMX, s, hsS, rfl⟩
          · exact (hx0 rfl).elim
          · have hz_cone : z ∈ coneOfSet (S : Set (Fin p → ℕ)) :=
              closure_le_coneOfSet _ (AddSubmonoid.subset_closure (hMX_sub_S hzMX))
            have hs_cone : s ∈ coneOfSet (S : Set (Fin p → ℕ)) :=
              closure_le_coneOfSet _ (AddSubmonoid.subset_closure hsS)
            have hz_ray : z ∈ extremalRaySet τ :=
              ((mem_extremalRaySet_add_iff τ hz_cone hs_cone).mp hxτ).1
            have hm_le_z : m_ray τ ≤ z := by
              rcases hzMX with ⟨τ₁, rfl⟩ | hzX
              · have hτ_eq : τ₁ = τ := by
                  by_contra hne
                  have hinter : m_ray τ₁ ∈ extremalRaySet τ₁ ∩ extremalRaySet τ :=
                    ⟨(hm_ray τ₁).1.1, hz_ray⟩
                  rw [extremalRaySet_inter_eq_zero hS.1 hne, Set.mem_singleton_iff] at hinter
                  exact (hm_ray τ₁).2 hinter
                subst hτ_eq
                exact le_rfl
              · exact (hX_sub hzX).2 τ hz_ray
            intro j
            exact le_trans (hm_le_z j) (Nat.le_add_right _ _)
      exact ⟨hIS_T, hmult_T⟩
  · rintro ⟨hIS_T, hmult_T⟩
    by_cases hemp : IsEmpty (ExtremalRay S)
    · have hS_bot : S = ⊥ := eq_bot_of_isEmpty_extremalRay hS.1 hemp
      have hT_bot : T = ⊥ := le_antisymm (hS_bot ▸ isISemigroup_le hIS_T) bot_le
      refine ⟨∅, Set.empty_subset _, ?_⟩
      rw [hT_bot]
      ext x
      simp only [AddSubmonoid.coe_bot, Set.mem_singleton_iff, Set.mem_insert_iff,
        mem_idealAddSet_iff, Set.mem_union, Set.mem_empty_iff_false, or_false, Set.mem_range]
      constructor
      · rintro rfl
        exact Or.inl rfl
      · rintro (rfl | ⟨_, ⟨τ, _⟩, _, _, _⟩)
        · rfl
        · exact (hemp.false τ).elim
    · rw [not_isEmpty_iff] at hemp
      obtain ⟨τ₀⟩ := hemp
      have hT_ne : T ≠ ⊥ := by
        rintro rfl
        have hmem_range : m_ray τ₀ ∈ rayMultiplicitySet (⊥ : AddSubmonoid (Fin p → ℕ)) :=
          hmult_T ▸ ⟨τ₀, rfl⟩
        obtain ⟨τ', _⟩ := hmem_range
        obtain ⟨_, _, hx_bot, hx0⟩ := exists_mem_extremalRaySet_inter_ne_zero τ'
        exact hx0 (AddSubmonoid.mem_bot.mp hx_bot)
      have hT₀_ne : T₀ ≠ ⊥ := by
        intro hbot
        have hmem : m_ray τ₀ ∈ T₀ :=
          Or.inr ⟨m_ray τ₀, ⟨τ₀, rfl⟩, 0, S.zero_mem, add_zero _⟩
        rw [hbot] at hmem
        exact (hm_ray τ₀).2 (AddSubmonoid.mem_bot.mp hmem)
      have hcone_eq : coneOfSet (T : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ)) :=
        coneOfSet_eq_of_isISemigroup hS hIS_T hT_ne
      have hcone_T₀ : coneOfSet (T₀ : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ)) :=
        coneOfSet_eq_of_isISemigroup hS hIS_T₀ hT₀_ne
      have hmult_τ' : ∀ τ : ExtremalRay S,
          rayMultiplicity T (extremalRayOfConeEq hcone_eq.symm τ) = m_ray τ := by
        intro τ
        let τ' : ExtremalRay T := extremalRayOfConeEq hcone_eq.symm τ
        have hset : extremalRaySet τ' = extremalRaySet τ :=
          extremalRaySet_extremalRayOfConeEq hcone_eq.symm τ
        have hmem_r : rayMultiplicity T τ' ∈ Set.range m_ray := hmult_T ▸ ⟨τ', rfl⟩
        obtain ⟨τ₁, hτ₁⟩ := hmem_r
        have hinter : rayMultiplicity T τ' ∈ extremalRaySet τ₁ ∩ extremalRaySet τ :=
          ⟨hτ₁ ▸ (hm_ray τ₁).1.1, hset ▸ rayMultiplicity_mem_extremalRaySet hIS_T.1 τ'⟩
        have hτ_eq : τ₁ = τ := by
          by_contra hne
          rw [extremalRaySet_inter_eq_zero hS.1 hne, Set.mem_singleton_iff] at hinter
          exact rayMultiplicity_ne_zero hIS_T.1 τ' hinter
        rw [← hτ₁, hτ_eq]
      have hrange_sub_imsg : Set.range m_ray ⊆ imsg S ((T : Set (Fin p → ℕ)) \ {0}) := by
        rintro _ ⟨τ, rfl⟩
        let τ' : ExtremalRay T := extremalRayOfConeEq hcone_eq.symm τ
        have hset : extremalRaySet τ' = extremalRaySet τ :=
          extremalRaySet_extremalRayOfConeEq hcone_eq.symm τ
        rw [imsg_eq_minimalsLe, mem_minimalsLe_iff]
        refine ⟨⟨hmult_τ' τ ▸ rayMultiplicity_mem hIS_T.1 τ', (hm_ray τ).2⟩, ?_⟩
        rintro y ⟨hyT, hy0⟩ ⟨s, hsS, hys⟩
        have hy_cone : y ∈ coneOfSet (S : Set (Fin p → ℕ)) :=
          closure_le_coneOfSet _ (AddSubmonoid.subset_closure (isISemigroup_le hIS_T hyT))
        have hs_cone : s ∈ coneOfSet (S : Set (Fin p → ℕ)) :=
          closure_le_coneOfSet _ (AddSubmonoid.subset_closure hsS)
        have hy_ray : y ∈ extremalRaySet τ :=
          ((mem_extremalRaySet_add_iff τ hy_cone hs_cone).mp (hys ▸ (hm_ray τ).1.1)).1
        have hle_min : m_ray τ ≤ y :=
          hmult_τ' τ ▸ rayMultiplicity_le_of_mem hIS_T.1 τ' (hset ▸ hy_ray) hyT hy0
        ext j
        have hj1 : m_ray τ j ≤ y j := hle_min j
        have hj2 : y j + s j = m_ray τ j := congrFun hys j
        omega
      let X : Set (Fin p → ℕ) := imsg S ((T : Set (Fin p → ℕ)) \ {0}) \ Set.range m_ray
      have hX_sub : X ⊆ fixedMultCandidateSet hm_ray := by
        intro x hx
        have hx_imsg : x ∈ imsg S ((T : Set (Fin p → ℕ)) \ {0}) := hx.1
        have hx_ideal : x ∈ (T : Set (Fin p → ℕ)) \ {0} := hx_imsg.1
        have hxS : x ∈ S := isISemigroup_le hIS_T hx_ideal.1
        have hx_not_T₀ : x ∉ T₀ := by
          change x ∉ (fixedMultBaseSubmonoid hm_ray : Set (Fin p → ℕ))
          rw [coe_fixedMultBaseSubmonoid]
          rintro (rfl | ⟨_, ⟨τ, rfl⟩, s, hsS, hms⟩)
          · exact hx_ideal.2 rfl
          · have hm_ideal : m_ray τ ∈ (T : Set (Fin p → ℕ)) \ {0} :=
              (hrange_sub_imsg ⟨τ, rfl⟩).1
            have heq := hx_imsg.2 (m_ray τ) hm_ideal ⟨s, hsS, hms⟩
            exact hx.2 ⟨τ, heq⟩
        have hx_gapT₀ : x ∈ gapSet T₀ :=
          ⟨hcone_T₀ ▸ closure_le_coneOfSet _ (AddSubmonoid.subset_closure hxS), hx_not_T₀⟩
        refine ⟨⟨hx_gapT₀, hxS⟩, fun τ hx_ray ↦ ?_⟩
        let τ' : ExtremalRay T := extremalRayOfConeEq hcone_eq.symm τ
        have hset : extremalRaySet τ' = extremalRaySet τ :=
          extremalRaySet_extremalRayOfConeEq hcone_eq.symm τ
        exact hmult_τ' τ ▸ rayMultiplicity_le_of_mem hIS_T.1 τ' (hset ▸ hx_ray)
          hx_ideal.1 hx_ideal.2
      have himsg_union : imsg S ((T : Set (Fin p → ℕ)) \ {0}) = Set.range m_ray ∪ X := by
        ext x
        simp only [X, Set.mem_union, Set.mem_sdiff]
        constructor
        · intro hx
          by_cases hm : x ∈ Set.range m_ray
          · exact Or.inl hm
          · exact Or.inr ⟨hx, hm⟩
        · rintro (hm | ⟨hx, _⟩)
          · exact hrange_sub_imsg hm
          · exact hx
      refine ⟨X, hX_sub, ?_⟩
      rw [← himsg_union, imsg_eq_minimalsLe, idealAddSet_minimalsLe_eq hS.1 hIS_T.2]
      ext x
      change x ∈ T ↔ x ∈ insert 0 ((T : Set (Fin p → ℕ)) \ {0})
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro hxT
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · exact Or.inr ⟨hxT, hx0⟩
      · rintro (hx0 | ⟨hxT, _⟩)
        · rw [hx0]
          exact T.zero_mem
        · exact hxT

/-- Every semigroup produced by `computeISemigroupsFixedMult` is a `𝒞`-semigroup. -/
theorem isCSemigroup_of_mem_computeISemigroupsFixedMult {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup S) {m_ray : ExtremalRay S → (Fin p → ℕ)}
    (hm_ray : ∀ τ : ExtremalRay S,
      m_ray τ ∈ extremalRaySet τ ∩ (S : Set (Fin p → ℕ)) ∧ m_ray τ ≠ 0)
    {T : AddSubmonoid (Fin p → ℕ)} (hT : T ∈ computeISemigroupsFixedMult hm_ray) :
    IsCSemigroup T := by
  obtain ⟨hIS_T, hmult_T⟩ := (mem_computeISemigroupsFixedMult_iff hS hm_ray T).mp hT
  by_cases hT_ne : T = ⊥
  · subst hT_ne
    have hbot_fg : (⊥ : AddSubmonoid (Fin p → ℕ)).FG :=
      AddSubmonoid.isAddFG_iff.mpr ⟨∅, by simp⟩
    exact ⟨hbot_fg, by rw [← gapSet_def, gapSet_bot_eq_empty]; exact Set.finite_empty⟩
  · exact isCSemigroup_of_isISemigroup hS hIS_T hT_ne

/-- `computeISemigroupsFixedMult hm_ray` is finite. -/
theorem finite_computeISemigroupsFixedMult {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup S) {m_ray : ExtremalRay S → (Fin p → ℕ)}
    (hm_ray : ∀ τ : ExtremalRay S,
      m_ray τ ∈ extremalRaySet τ ∩ (S : Set (Fin p → ℕ)) ∧ m_ray τ ≠ 0) :
    (computeISemigroupsFixedMult hm_ray).Finite := by
  refine (finite_and_nonempty_isISemigroup_fixedMult hS hm_ray).2.subset fun T hT ↦ ?_
  exact (mem_computeISemigroupsFixedMult_iff hS hm_ray T).mp hT

/-- Counterexample showing why filtering ray elements strictly below `m_ray τ` is necessary in
Algorithm 3: for `S = ℕ` (`p = 1`) and `m_ray τ = 2`, the gap `1 ∈ ℋ((M + S) ∪ {0}) ∩ S` lies
in `B`, yet `X = {1}` yields `((M ∪ X) + S) ∪ {0} = ℕ` whose ray multiplicity is `{1} ≠ {2}`. -/
theorem algorithm3_unfiltered_superset_example :
    let S : AddSubmonoid (Fin 1 → ℕ) := ⊤
    ∃ (hS : IsCSemigroup S) (m_ray : ExtremalRay S → (Fin 1 → ℕ))
      (hm_ray : ∀ τ : ExtremalRay S,
        m_ray τ ∈ extremalRaySet τ ∩ (S : Set (Fin 1 → ℕ)) ∧ m_ray τ ≠ 0),
      let X : Set (Fin 1 → ℕ) := {![1]}
      let hMX_ideal : IsSemigroupIdeal S
          (idealAddSet (Set.range m_ray ∪ X) (S : Set (Fin 1 → ℕ))) :=
        idealAddSet_isSemigroupIdeal (by
          rintro x (⟨τ, rfl⟩ | _)
          · exact (hm_ray τ).1.2
          · simp [S])
      X ⊆ gapSet (fixedMultBaseSubmonoid hm_ray) ∩ (S : Set (Fin 1 → ℕ)) ∧
      rayMultiplicitySet (idealSubmonoid _ hMX_ideal) ≠ Set.range m_ray := by
  let S : AddSubmonoid (Fin 1 → ℕ) := ⊤
  have hS_fg : S.FG := by
    refine AddSubmonoid.isAddFG_iff.mpr ⟨{![1]}, le_antisymm le_top ?_⟩
    intro x _
    have hx : x = x 0 • ![1] := by
      ext i
      fin_cases i
      simp
    rw [hx]
    exact (AddSubmonoid.closure _).nsmul_mem
      (AddSubmonoid.subset_closure (Finset.mem_singleton_self _)) _
  have hconeS : coneOfSet (S : Set (Fin 1 → ℕ)) = ⊤ := coneOfSet_top_eq_top 1
  have hgapS : gapSet S = ∅ := by
    ext x
    rw [gapSet_def, hconeS]
    simp [S]
  have hS : IsCSemigroup S := ⟨hS_fg, by rw [← gapSet_def, hgapS]; exact Set.finite_empty⟩
  have hS_ne : S ≠ ⊥ := by
    intro hbot
    have h1 : (![1] : Fin 1 → ℕ) ∈ S := trivial
    rw [hbot] at h1
    exact absurd (AddSubmonoid.mem_bot.mp h1) (by decide)
  have hray_ne : Nonempty (ExtremalRay S) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hS_ne (eq_bot_of_isEmpty_extremalRay hS_fg hemp)
  obtain ⟨τ₀⟩ := hray_ne
  have hray_all : ∀ τ : ExtremalRay S, (![1] : Fin 1 → ℕ) ∈ extremalRaySet τ := by
    intro τ
    obtain ⟨y, hyτ, _, hy0⟩ := exists_mem_extremalRaySet_inter_ne_zero τ
    have hy0_pos : 0 < y 0 := by
      by_contra h0
      apply hy0
      ext i
      fin_cases i
      simp only [Fin.zero_eta, Pi.zero_apply]
      omega
    have hy_eq : y = y 0 • ![1] := by
      ext i
      fin_cases i
      simp
    obtain ⟨z, hzτ, hzy⟩ := hyτ
    obtain ⟨k, hk⟩ : ∃ k, y 0 = k + 1 := ⟨y 0 - 1, by omega⟩
    have hsum_cone : (![1] : Fin 1 → ℕ) + k • ![1] ∈ coneOfSet (S : Set (Fin 1 → ℕ)) := by
      rw [hconeS]
      trivial
    have h1_cone : (![1] : Fin 1 → ℕ) ∈ coneOfSet (S : Set (Fin 1 → ℕ)) := by
      rw [hconeS]
      trivial
    have hk_cone : k • (![1] : Fin 1 → ℕ) ∈ coneOfSet (S : Set (Fin 1 → ℕ)) := by
      rw [hconeS]
      trivial
    have hsum_ray : (![1] : Fin 1 → ℕ) + k • ![1] ∈ extremalRaySet τ := by
      have heq : (![1] : Fin 1 → ℕ) + k • ![1] = y := by
        rw [hy_eq, hk, add_nsmul, one_nsmul, add_comm]
      rw [heq]
      exact ⟨z, hzτ, hzy⟩
    exact ((mem_extremalRaySet_add_iff τ h1_cone hk_cone).mp hsum_ray).1
  let m_ray : ExtremalRay S → (Fin 1 → ℕ) := fun _ ↦ ![2]
  have hm_ray : ∀ τ : ExtremalRay S,
      m_ray τ ∈ extremalRaySet τ ∩ (S : Set (Fin 1 → ℕ)) ∧ m_ray τ ≠ 0 := by
    intro τ
    have h2 : (![2] : Fin 1 → ℕ) = 2 • ![1] := by
      ext i
      fin_cases i
      rfl
    obtain ⟨z, hzτ, hz1⟩ := hray_all τ
    have h2z : ((2 • z : coneOfSet (S : Set (Fin 1 → ℕ))) : Fin 1 → ℕ) = m_ray τ := by
      change 2 • (z : Fin 1 → ℕ) = m_ray τ
      rw [hz1, ← h2]
    refine ⟨⟨⟨2 • z, τ.1.nsmul_mem hzτ 2, h2z⟩, trivial⟩, ?_⟩
    dsimp only [m_ray]
    decide
  let X : Set (Fin 1 → ℕ) := {![1]}
  let hMX_ideal : IsSemigroupIdeal S
      (idealAddSet (Set.range m_ray ∪ X) (S : Set (Fin 1 → ℕ))) :=
    idealAddSet_isSemigroupIdeal (by
      rintro x (⟨τ, rfl⟩ | hxX)
      · exact (hm_ray τ).1.2
      · simp [S])
  refine ⟨hS, m_ray, hm_ray, ?_, ?_⟩
  · rintro x rfl
    have hIS_T₀ := (fixedMultBaseSubmonoid_spec hS hm_ray).1
    have hT₀_ne : fixedMultBaseSubmonoid hm_ray ≠ ⊥ := by
      intro hbot
      have hmem : m_ray τ₀ ∈ fixedMultBaseSubmonoid hm_ray :=
        Or.inr ⟨m_ray τ₀, ⟨τ₀, rfl⟩, 0, S.zero_mem, add_zero _⟩
      rw [hbot] at hmem
      exact (hm_ray τ₀).2 (AddSubmonoid.mem_bot.mp hmem)
    have hcone_T₀ : coneOfSet (fixedMultBaseSubmonoid hm_ray : Set (Fin 1 → ℕ)) =
        coneOfSet (S : Set (Fin 1 → ℕ)) :=
      coneOfSet_eq_of_isISemigroup hS hIS_T₀ hT₀_ne
    have h1_cone : (![1] : Fin 1 → ℕ) ∈
        coneOfSet (fixedMultBaseSubmonoid hm_ray : Set (Fin 1 → ℕ)) := by
      rw [hcone_T₀, hconeS]
      trivial
    have h1_not_T₀ : (![1] : Fin 1 → ℕ) ∉ fixedMultBaseSubmonoid hm_ray := by
      change (![1] : Fin 1 → ℕ) ∉ (fixedMultBaseSubmonoid hm_ray : Set (Fin 1 → ℕ))
      rw [coe_fixedMultBaseSubmonoid]
      rintro (h0 | ⟨_, ⟨τ, rfl⟩, s, _, hms⟩)
      · exact absurd h0 (by decide)
      · have h0 := congrFun hms 0
        dsimp only [m_ray] at h0
        simp only [Pi.add_apply, Matrix.cons_val_zero] at h0
        omega
    refine ⟨⟨h1_cone, h1_not_T₀⟩, trivial⟩
  · have hT_top : idealSubmonoid _ hMX_ideal = S := by
      refine le_antisymm (idealSubmonoid_le hMX_ideal) fun x _ ↦ ?_
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · have hx0_pos : 0 < x 0 := by
          by_contra h0
          apply hx0
          ext i
          fin_cases i
          simp only [Fin.zero_eta, Pi.zero_apply]
          omega
        refine Or.inr ⟨![1], Or.inr (Set.mem_singleton _), ![x 0 - 1], trivial, ?_⟩
        ext i
        fin_cases i
        simp only [Fin.zero_eta, Pi.add_apply, Matrix.cons_val_zero]
        omega
    rw [hT_top]
    intro heq
    have h1_mult : (![1] : Fin 1 → ℕ) ∈ rayMultiplicitySet S := by
      refine ⟨τ₀, ?_⟩
      have hle1 : rayMultiplicity S τ₀ ≤ ![1] :=
        rayMultiplicity_le_of_mem hS_fg τ₀ (hray_all τ₀) trivial (by decide)
      have hne0 := rayMultiplicity_ne_zero hS_fg τ₀
      ext i
      fin_cases i
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      have h0_le : rayMultiplicity S τ₀ 0 ≤ 1 := hle1 0
      have h0_ne : rayMultiplicity S τ₀ 0 ≠ 0 := fun h0 ↦ hne0 (by
        ext j
        fin_cases j
        exact h0)
      omega
    rw [heq] at h1_mult
    obtain ⟨τ, hτ⟩ := h1_mult
    exact absurd (congrFun hτ 0) (by simp [m_ray])

end FixedMultiplicity

end Papers.arxiv_2405_14648
