module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AliReza Olfati and Eliza Wajch,
   "Characterizations of $\mathbb{N}$-compactness and realcompactness via ultrafilters in the
   absence of the axiom of choice", arXiv:2408.01461 (v1), https://arxiv.org/abs/2408.01461.
   Original paper copyright (c) 2024 AliReza Olfati and Eliza Wajch, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2408_01461.Extensions
public import Papers.arxiv_2408_01461.WeakChoice

/-!
# The Choice-Free Herrlich--Chew Theorem

This module formalizes Section 3 of Olfati and Wajch (`arXiv:2408.01461v1`), proving:

1. **Proposition 3.1** (`booleanPrimeIdealTheorem_iff_infinite_pi_onePoint_nat_compact` and
   `booleanPrimeIdealTheorem_iff_hewittECompactExtension_onePoint_nat_compact`): $\mathbf{BPI}$ is
   equivalent to compactness of $\mathbb{N}(\infty)^J$ for every infinite set $J$, and also to
   compactness of $v_{\mathbb{N}(\infty)}\mathbf{X}$ for every zero-dimensional $T_1$ space
   $\mathbf{X}$.
2. **Theorem 3.2 / Theorem 1.7(i)** (`isNCompactSpace_iff_hasNoFreeCIPSetUltrafilter_clopenSets`):
   the choice-free proof of the Herrlich--Chew theorem, showing that a zero-dimensional $T_1$ space
   is $\mathbb{N}$-compact if and only if every clopen ultrafilter with the countable intersection
   property is fixed.

## Main declarations

- `booleanPrimeIdealTheorem_iff_infinite_pi_onePoint_nat_compact`
- `booleanPrimeIdealTheorem_iff_hewittECompactExtension_onePoint_nat_compact`
- `isNCompactSpace_iff_hasNoFreeCIPSetUltrafilter_clopenSets`

## Source correspondence

- `main.tex` (`\label{s3:p1}`):
  `booleanPrimeIdealTheorem_iff_infinite_pi_onePoint_nat_compact`,
  `booleanPrimeIdealTheorem_iff_hewittECompactExtension_onePoint_nat_compact`.
- `\label{s3:t2}` & `\label{s1:t7}` item (i):
  `isNCompactSpace_iff_hasNoFreeCIPSetUltrafilter_clopenSets`.
-/

@[expose] public section

namespace Papers.arxiv_2408_01461

open Filter Function Set Topology TopologicalSpace
open scoped OnePoint Papers.arxiv_2408_01461

universe u

/-! ### 1. Equivalence of $\mathbf{BPI}$ with compactness of $\mathbb{N}(\infty)^J$ and
$v_{\mathbb{N}(\infty)}\mathbf{X}$ (Proposition 3.1) -/

/-- The Cantor cube `J → Bool` embeds as a closed subspace of `J → OnePoint ℕ`. -/
private lemma isClosedEmbedding_pi_bool_onePoint_nat (J : Type u) :
    IsClosedEmbedding (fun (f : J → Bool) (j : J) ↦ ((cond (f j) 1 0 : ℕ) : OnePoint ℕ)) := by
  let ι : Bool → OnePoint ℕ := fun b ↦ ((cond b 1 0 : ℕ) : OnePoint ℕ)
  have hι_inj : Function.Injective ι := by
    intro a b hab
    cases a <;> cases b <;> simp [ι] at hab ⊢
  have hι_closed : IsClosedEmbedding ι := continuous_of_discreteTopology.isClosedEmbedding hι_inj
  exact IsClosedEmbedding.piMap fun _ : J ↦ hι_closed

/-- **Proposition 3.1(i)**: $\mathbf{BPI}$ holds in universe `u` if and only if
$\mathbb{N}(\infty)^J$ is compact for every infinite index type $J : \mathrm{Type}\ u$. -/
theorem booleanPrimeIdealTheorem_iff_infinite_pi_onePoint_nat_compact :
    BooleanPrimeIdealTheorem.{u} ↔
      ∀ (J : Type u) (_ : Infinite J), CompactSpace (J → OnePoint ℕ) := by
  refine ⟨fun hBPI J _ ↦ ?_, fun hinf ↦ ?_⟩
  · have hTych := booleanPrimeIdealTheorem_iff_tychonoffHausdorffProductPrinciple.mp hBPI
    have : CompactSpace (ULift.{u} (OnePoint ℕ)) := Homeomorph.ulift.symm.compactSpace
    have : T2Space (ULift.{u} (OnePoint ℕ)) := Homeomorph.ulift.isEmbedding.t2Space
    have : CompactSpace (J → ULift.{u} (OnePoint ℕ)) := hTych J (fun _ ↦ ULift.{u} (OnePoint ℕ))
    exact (Homeomorph.piCongrRight fun _ : J ↦ Homeomorph.ulift).compactSpace
  · rw [booleanPrimeIdealTheorem_iff_cantorCubeCompactnessPrinciple]
    intro J
    by_cases hJ : Infinite J
    · have : CompactSpace (J → OnePoint ℕ) := hinf J hJ
      exact (isClosedEmbedding_pi_bool_onePoint_nat J).compactSpace
    · rw [not_infinite_iff_finite] at hJ
      exact Pi.compactSpace

/-- **Proposition 3.1(ii)**: $\mathbf{BPI}$ holds in universe `u` if and only if
$v_{\mathbb{N}(\infty)}\mathbf{X}$ is compact for every zero-dimensional $T_1$ space
$X : \mathrm{Type}\ u$. -/
theorem booleanPrimeIdealTheorem_iff_hewittECompactExtension_onePoint_nat_compact :
    BooleanPrimeIdealTheorem.{u} ↔
      ∀ (X : Type u) [TopologicalSpace X] [ZeroDimensionalSpace X] [T1Space X],
        CompactSpace (hewittECompactExtension (OnePoint ℕ) X
          (isECompletelyRegular_onePoint_nat_of_zeroDimensional_t1 X)).carrier := by
  refine ⟨fun hBPI X _ _ _ ↦ ?_, fun hvX ↦ ?_⟩
  · let J := ↥(univ : Set C(X, OnePoint ℕ))
    have hPi : CompactSpace (J → OnePoint ℕ) := by
      by_cases hJ : Infinite J
      · exact (booleanPrimeIdealTheorem_iff_infinite_pi_onePoint_nat_compact.mp hBPI) J hJ
      · rw [not_infinite_iff_finite] at hJ
        exact Pi.compactSpace
    exact isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  · rw [booleanPrimeIdealTheorem_iff_cantorCubeCompactnessPrinciple]
    intro J
    let X := J → Bool
    have hX_onePt : IsECompact (OnePoint ℕ) X := by
      rcases isEmpty_or_nonempty J with hemp | hJ
      · have : Subsingleton X := ⟨fun f g ↦ funext fun j ↦ hemp.elim j⟩
        refine ⟨PUnit.{u + 1}, ⟨⟨⟩⟩, fun _ _ ↦ ((0 : ℕ) : OnePoint ℕ),
          { eq_induced := Subsingleton.elim _ _,
            injective := fun a b _ ↦ Subsingleton.elim a b,
            isClosed_range := ?_ }⟩
        have hr : range (fun (_ : X) (_ : PUnit.{u + 1}) ↦ ((0 : ℕ) : OnePoint ℕ)) =
            {fun _ ↦ ((0 : ℕ) : OnePoint ℕ)} := range_const
        rw [hr]; exact isClosed_singleton
      · exact ⟨J, hJ, _, isClosedEmbedding_pi_bool_onePoint_nat J⟩
    have hcr := isECompletelyRegular_onePoint_nat_of_zeroDimensional_t1 X
    let ext := hewittECompactExtension (OnePoint ℕ) X hcr
    have hcl : IsClosed (range (evalMap (univ : Set C(X, OnePoint ℕ)))) :=
      ((isECompact_tfae hcr).out 1 3).mp hX_onePt
    have hsurj : Function.Surjective ext.emb := by
      rintro ⟨p, hp⟩
      rw [genExtensionCarrier_def, hcl.closure_eq] at hp
      obtain ⟨x, hx⟩ := hp
      exact ⟨x, Subtype.ext hx⟩
    have : CompactSpace ext.carrier := hvX X
    exact (ext.isEmbedding.toHomeomorphOfSurjective hsurj).symm.compactSpace

/-! ### 2. Helper lemmas for closures of clopen sets in $v_{\mathbb{N}(\infty)}\mathbf{X}$ -/

section ClopenClosures

variable {X : Type u} [TopologicalSpace X] [ZeroDimensionalSpace X] [T1Space X]

private noncomputable def clopenIndicatorOnePoint (A : Set X) (hA : IsClopen A) :
    C(X, OnePoint ℕ) where
  toFun x := @ite _ (x ∈ A) (Classical.propDecidable (x ∈ A))
    ((1 : ℕ) : OnePoint ℕ) ((0 : ℕ) : OnePoint ℕ)
  continuous_toFun := by
    rw [continuous_def]; intro U _
    by_cases h1 : ((1 : ℕ) : OnePoint ℕ) ∈ U <;> by_cases h0 : ((0 : ℕ) : OnePoint ℕ) ∈ U
    · convert isOpen_univ using 1
      ext x; by_cases hx : x ∈ A <;> simp [hx, h1, h0]
    · convert hA.isOpen using 1
      ext x; by_cases hx : x ∈ A <;> simp [hx, h1, h0]
    · convert hA.compl.isOpen using 1
      ext x; by_cases hx : x ∈ A <;> simp [hx, h1, h0]
    · convert isOpen_empty using 1
      ext x; by_cases hx : x ∈ A <;> simp [hx, h1, h0]

private lemma closure_emb_image_eq_preimage_one (A : Set X) (hA : IsClopen A) :
    let ext := hewittECompactExtension (OnePoint ℕ) X
      (isECompletelyRegular_onePoint_nat_of_zeroDimensional_t1 X)
    let jA : ↥(univ : Set C(X, OnePoint ℕ)) := ⟨clopenIndicatorOnePoint A hA, mem_univ _⟩
    closure (ext.emb '' A) = {p : ext.carrier | p.1 jA = ((1 : ℕ) : OnePoint ℕ)} := by
  dsimp only
  let ext := hewittECompactExtension (OnePoint ℕ) X
    (isECompletelyRegular_onePoint_nat_of_zeroDimensional_t1 X)
  let jA : ↥(univ : Set C(X, OnePoint ℕ)) := ⟨clopenIndicatorOnePoint A hA, mem_univ _⟩
  let S : Set ext.carrier := {p : ext.carrier | p.1 jA = ((1 : ℕ) : OnePoint ℕ)}
  have hS_clopen : IsClopen S := by
    have hcont : Continuous (fun p : ext.carrier ↦ p.1 jA) :=
      (continuous_apply jA).comp continuous_subtype_val
    have h1_clopen : IsClopen ({((1 : ℕ) : OnePoint ℕ)} : Set (OnePoint ℕ)) :=
      ⟨isClosed_singleton,
        image_singleton ▸ OnePoint.isOpen_image_coe.mpr (isOpen_discrete {1})⟩
    exact h1_clopen.preimage hcont
  refine Subset.antisymm (closure_minimal ?_ hS_clopen.isClosed) fun p hpS ↦ ?_
  · rintro _ ⟨x, hxA, rfl⟩
    change clopenIndicatorOnePoint A hA x = ((1 : ℕ) : OnePoint ℕ)
    simp [clopenIndicatorOnePoint, hxA]
  · rw [mem_closure_iff]; intro U hUo hpU
    obtain ⟨_, ⟨hqUS, ⟨x, rfl⟩⟩⟩ := mem_closure_iff.mp (ext.denseRange_emb p)
      (U ∩ S) (hUo.inter hS_clopen.isOpen) ⟨hpU, hpS⟩
    have hxA : x ∈ A := by
      have h1 : clopenIndicatorOnePoint A hA x = ((1 : ℕ) : OnePoint ℕ) := hqUS.2
      by_contra hxA; simp [clopenIndicatorOnePoint, hxA] at h1
    exact ⟨ext.emb x, hqUS.1, mem_image_of_mem _ hxA⟩

private lemma isClopen_closure_emb_image (A : Set X) (hA : IsClopen A) :
    let ext := hewittECompactExtension (OnePoint ℕ) X
      (isECompletelyRegular_onePoint_nat_of_zeroDimensional_t1 X)
    IsClopen (closure (ext.emb '' A)) := by
  dsimp only
  rw [closure_emb_image_eq_preimage_one A hA]
  have hcont : Continuous (fun p : (hewittECompactExtension (OnePoint ℕ) X
      (isECompletelyRegular_onePoint_nat_of_zeroDimensional_t1 X)).carrier ↦
        p.1 ⟨clopenIndicatorOnePoint A hA, mem_univ _⟩) :=
    (continuous_apply _).comp continuous_subtype_val
  have h1_clopen : IsClopen ({((1 : ℕ) : OnePoint ℕ)} : Set (OnePoint ℕ)) :=
    ⟨isClosed_singleton,
      image_singleton ▸ OnePoint.isOpen_image_coe.mpr (isOpen_discrete {1})⟩
  exact h1_clopen.preimage hcont

private lemma compl_closure_emb_image (A : Set X) (hA : IsClopen A) :
    let ext := hewittECompactExtension (OnePoint ℕ) X
      (isECompletelyRegular_onePoint_nat_of_zeroDimensional_t1 X)
    (closure (ext.emb '' A))ᶜ = closure (ext.emb '' Aᶜ) := by
  dsimp only
  let ext := hewittECompactExtension (OnePoint ℕ) X
    (isECompletelyRegular_onePoint_nat_of_zeroDimensional_t1 X)
  have hunion : closure (ext.emb '' A) ∪ closure (ext.emb '' Aᶜ) = univ := by
    rw [← closure_union, ← image_union, union_compl_self, image_univ]
    exact ext.denseRange_emb.closure_range
  have hdisj : Disjoint (closure (ext.emb '' A)) (closure (ext.emb '' Aᶜ)) := by
    rw [Set.disjoint_left]; intro p hpA hpAc
    rw [closure_emb_image_eq_preimage_one A hA] at hpA
    rw [closure_emb_image_eq_preimage_one Aᶜ hA.compl] at hpAc
    have hev : ∀ x : X, clopenIndicatorOnePoint Aᶜ hA.compl x =
        @ite _ (x ∈ A) (Classical.propDecidable (x ∈ A))
          ((0 : ℕ) : OnePoint ℕ) ((1 : ℕ) : OnePoint ℕ) := by
      intro x; by_cases hx : x ∈ A <;> simp [clopenIndicatorOnePoint, hx]
    have hclosed : IsClosed {q : ext.carrier |
        (q.1 ⟨clopenIndicatorOnePoint A hA, mem_univ _⟩ = ((1 : ℕ) : OnePoint ℕ) ∧
         q.1 ⟨clopenIndicatorOnePoint Aᶜ hA.compl, mem_univ _⟩ = ((0 : ℕ) : OnePoint ℕ)) ∨
        (q.1 ⟨clopenIndicatorOnePoint A hA, mem_univ _⟩ = ((0 : ℕ) : OnePoint ℕ) ∧
         q.1 ⟨clopenIndicatorOnePoint Aᶜ hA.compl, mem_univ _⟩ = ((1 : ℕ) : OnePoint ℕ))} :=
      ((isClosed_singleton.preimage ((continuous_apply _).comp continuous_subtype_val)).inter
        (isClosed_singleton.preimage ((continuous_apply _).comp continuous_subtype_val))).union
        ((isClosed_singleton.preimage ((continuous_apply _).comp continuous_subtype_val)).inter
          (isClosed_singleton.preimage ((continuous_apply _).comp continuous_subtype_val)))
    have hsub : range ext.emb ⊆ {q : ext.carrier |
        (q.1 ⟨clopenIndicatorOnePoint A hA, mem_univ _⟩ = ((1 : ℕ) : OnePoint ℕ) ∧
         q.1 ⟨clopenIndicatorOnePoint Aᶜ hA.compl, mem_univ _⟩ = ((0 : ℕ) : OnePoint ℕ)) ∨
        (q.1 ⟨clopenIndicatorOnePoint A hA, mem_univ _⟩ = ((0 : ℕ) : OnePoint ℕ) ∧
         q.1 ⟨clopenIndicatorOnePoint Aᶜ hA.compl, mem_univ _⟩ = ((1 : ℕ) : OnePoint ℕ))} := by
      rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ A
      · left
        have hx1 : (ext.emb x).1 ⟨clopenIndicatorOnePoint A hA, mem_univ _⟩ =
            ((1 : ℕ) : OnePoint ℕ) := by
          change clopenIndicatorOnePoint A hA x = _; simp [clopenIndicatorOnePoint, hx]
        have hx2 : (ext.emb x).1 ⟨clopenIndicatorOnePoint Aᶜ hA.compl, mem_univ _⟩ =
            ((0 : ℕ) : OnePoint ℕ) := by
          change clopenIndicatorOnePoint Aᶜ hA.compl x = _; simp [hev, hx]
        exact ⟨hx1, hx2⟩
      · right
        have hx1 : (ext.emb x).1 ⟨clopenIndicatorOnePoint A hA, mem_univ _⟩ =
            ((0 : ℕ) : OnePoint ℕ) := by
          change clopenIndicatorOnePoint A hA x = _; simp [clopenIndicatorOnePoint, hx]
        have hx2 : (ext.emb x).1 ⟨clopenIndicatorOnePoint Aᶜ hA.compl, mem_univ _⟩ =
            ((1 : ℕ) : OnePoint ℕ) := by
          change clopenIndicatorOnePoint Aᶜ hA.compl x = _; simp [hev, hx]
        exact ⟨hx1, hx2⟩
    have hp_mem := closure_minimal hsub hclosed (ext.denseRange_emb p)
    rcases hp_mem with ⟨_, h0⟩ | ⟨h0, _⟩
    · rw [hpAc] at h0; exact absurd (Option.some.inj h0) (by decide)
    · rw [hpA] at h0; exact absurd (Option.some.inj h0) (by decide)
  exact (⟨hdisj, codisjoint_iff.mpr hunion⟩ :
    IsCompl (closure (ext.emb '' A)) (closure (ext.emb '' Aᶜ))).compl_eq

/-- Condition `(a)` in Theorem 3.2: closures of clopen subsets of $X$ in
$v_{\mathbb{N}(\infty)}X$ commute with binary intersections. -/
private lemma closure_emb_image_inter (A B : Set X) (hA : IsClopen A) (hB : IsClopen B) :
    let ext := hewittECompactExtension (OnePoint ℕ) X
      (isECompletelyRegular_onePoint_nat_of_zeroDimensional_t1 X)
    closure (ext.emb '' (A ∩ B)) = closure (ext.emb '' A) ∩ closure (ext.emb '' B) := by
  dsimp only
  let ext := hewittECompactExtension (OnePoint ℕ) X
    (isECompletelyRegular_onePoint_nat_of_zeroDimensional_t1 X)
  refine Subset.antisymm (subset_inter (closure_mono (image_mono inter_subset_left))
    (closure_mono (image_mono inter_subset_right))) fun p ⟨hpA, hpB⟩ ↦ ?_
  by_contra hpAB
  have hp_open : p ∈ (closure (ext.emb '' (A ∩ B)))ᶜ ∩
      (closure (ext.emb '' A) ∩ closure (ext.emb '' B)) :=
    ⟨hpAB, hpA, hpB⟩
  have hopen : IsOpen ((closure (ext.emb '' (A ∩ B)))ᶜ ∩
      (closure (ext.emb '' A) ∩ closure (ext.emb '' B))) :=
    isClosed_closure.isOpen_compl.inter
      ((isClopen_closure_emb_image A hA).isOpen.inter (isClopen_closure_emb_image B hB).isOpen)
  obtain ⟨_, ⟨⟨hqnot, hqA, hqB⟩, ⟨x, rfl⟩⟩⟩ :=
    mem_closure_iff.mp (ext.denseRange_emb p) _ hopen hp_open
  have hxA : x ∈ A := by
    rw [closure_emb_image_eq_preimage_one A hA] at hqA
    have hqA' : clopenIndicatorOnePoint A hA x = ((1 : ℕ) : OnePoint ℕ) := hqA
    by_contra hx; simp [clopenIndicatorOnePoint, hx] at hqA'
  have hxB : x ∈ B := by
    rw [closure_emb_image_eq_preimage_one B hB] at hqB
    have hqB' : clopenIndicatorOnePoint B hB x = ((1 : ℕ) : OnePoint ℕ) := hqB
    by_contra hx; simp [clopenIndicatorOnePoint, hx] at hqB'
  exact hqnot (subset_closure ⟨x, ⟨hxA, hxB⟩, rfl⟩)

end ClopenClosures

/-! ### 3. The Herrlich--Chew Theorem in $\mathbf{ZF}$ (Theorem 3.2 / Theorem 1.7(i)) -/

private def onePointNatToNat : OnePoint ℕ → ℕ
  | none => 0
  | some n => n + 1

private def natToOnePointNat : ℕ → OnePoint ℕ
  | 0 => ∞
  | n + 1 => (n : OnePoint ℕ)

private lemma natToOnePointNat_onePointNatToNat (x : OnePoint ℕ) :
    natToOnePointNat (onePointNatToNat x) = x := by
  cases x <;> rfl

/-- **Herrlich--Chew Theorem in $\mathbf{ZF}$ (Theorem 3.2 / Theorem 1.7(i))**: for every
zero-dimensional $T_1$ space $\mathbf{X}$, $\mathbf{X}$ is $\mathbb{N}$-compact if and only if
every clopen ultrafilter with the countable intersection property in $\mathbf{X}$ is fixed. -/
theorem isNCompactSpace_iff_hasNoFreeCIPSetUltrafilter_clopenSets (X : Type u)
    [TopologicalSpace X] [ZeroDimensionalSpace X] [T1Space X] :
    IsNCompactSpace X ↔ HasNoFreeCIPSetUltrafilter (clopenSets X) := by
  rcases isEmpty_or_nonempty X with hemp | hne
  · refine ⟨fun _ 𝒰 h𝒰 _ _ ↦ ?_, fun _ ↦ IsECompact.of_isEmpty ℕ X⟩
    obtain ⟨U, hU⟩ := h𝒰.1.1.1
    obtain ⟨x, _⟩ := h𝒰.1.1.nonempty_of_mem hU
    exact hemp.false x
  · let ext := hewittECompactExtension (OnePoint ℕ) X
      (isECompletelyRegular_onePoint_nat_of_zeroDimensional_t1 X)
    have hext := hewittECompactExtension_isHewittECompactExtension
      (isECompletelyRegular_onePoint_nat_of_zeroDimensional_t1 X)
    have _ : T2Space ext.carrier := hext.1.t2Space
    refine ⟨fun hX 𝒰 h𝒰 hcip hfree ↦ ?_, fun hnofree ↦ ?_⟩
    · -- Direction (→): construct `p ∈ ⋂₀ 𝒰*` in `v_{ℕ(∞)} X` without choice
      let 𝒰s : Set (Set ext.carrier) :=
        {V : Set ext.carrier | ∃ U ∈ 𝒰, V = closure (ext.emb '' U)}
      have h𝒰s_clopen : ∀ V ∈ 𝒰s, IsClopen V := by
        rintro _ ⟨U, hU, rfl⟩; exact isClopen_closure_emb_image U (h𝒰.1.1.2.1 hU)
      have h𝒰s_base : IsSetFilterBase (clopenSets ext.carrier) 𝒰s := by
        refine ⟨?_, h𝒰s_clopen, ?_⟩
        · obtain ⟨U, hU⟩ := h𝒰.1.1.1; exact ⟨closure (ext.emb '' U), U, hU, rfl⟩
        · rintro _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩
          have hU₁₂ : U₁ ∩ U₂ ∈ 𝒰 :=
            h𝒰.1.inter_mem (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB) hU₁ hU₂
          refine ⟨closure (ext.emb '' (U₁ ∩ U₂)), ⟨U₁ ∩ U₂, hU₁₂, rfl⟩, ?_, ?_⟩
          · obtain ⟨x, hx⟩ := h𝒰.1.1.nonempty_of_mem hU₁₂
            exact ⟨ext.emb x, subset_closure (mem_image_of_mem _ hx)⟩
          · rw [closure_emb_image_inter U₁ U₂ (h𝒰.1.1.2.1 hU₁) (h𝒰.1.1.2.1 hU₂)]
      have h𝒰s_ultra : IsSetUltrafilter (clopenSets ext.carrier) 𝒰s := by
        refine (isSetUltrafilter_iff_forall_inter_nonempty
          (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB) h𝒰s_base).mpr fun W hW hmeet ↦ ?_
        let A : Set X := ext.emb ⁻¹' W
        have hAc : IsClopen A := hW.preimage ext.continuous_emb
        have hA𝒰 : A ∈ 𝒰 := by
          refine ((isSetUltrafilter_iff_forall_inter_nonempty
            (fun _ hC _ hD ↦ inter_mem_clopenSets hC hD) h𝒰.1.1).mp h𝒰) A hAc fun U hU ↦ ?_
          obtain ⟨p, hpW, hpU⟩ := hmeet (closure (ext.emb '' U)) ⟨U, hU, rfl⟩
          rw [mem_closure_iff] at hpU
          obtain ⟨_, ⟨hqW, ⟨x, hxU, rfl⟩⟩⟩ := hpU W hW.isOpen hpW
          exact ⟨x, hqW, hxU⟩
        have hclW : closure (ext.emb '' A) = W := by
          refine Subset.antisymm (closure_minimal (image_preimage_subset _ _) hW.isClosed)
            fun p hpW ↦ ?_
          rw [mem_closure_iff]; intro O hOo hpO
          obtain ⟨_, ⟨⟨hqO, hqW⟩, ⟨x, rfl⟩⟩⟩ :=
            mem_closure_iff.mp (ext.denseRange_emb p) (O ∩ W) (hOo.inter hW.isOpen) ⟨hpO, hpW⟩
          exact ⟨ext.emb x, hqO, mem_image_of_mem _ hqW⟩
        exact ⟨A, hA𝒰, hclW.symm⟩
      have h𝒰s_max :=
        (isSetUltrafilter_iff_forall_inter_nonempty
          (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB) h𝒰s_ultra.1.1).mp h𝒰s_ultra
      let J := ↥(univ : Set C(X, OnePoint ℕ))
      let 𝒜 : J → Set (Set (OnePoint ℕ)) := fun j ↦
        {K : Set (OnePoint ℕ) | ∃ V ∈ 𝒰s, K = closure ((fun q : ext.carrier ↦ q.1 j) '' V)}
      have h𝒜_ne : ∀ j : J, (⋂₀ 𝒜 j).Nonempty := fun j ↦ by
        have h_inter := IsCompact.inter_iInter_nonempty (s := univ) isCompact_univ
          (fun V : ↥𝒰s ↦ closure ((fun q : ext.carrier ↦ q.1 j) '' V.1))
          (fun _ ↦ isClosed_closure) fun S ↦ by
            have hS_ne : (⋂ V ∈ S, V.1).Nonempty := by
              classical
              induction S using Finset.induction_on with
              | empty => obtain ⟨V₀, hV₀⟩ := h𝒰s_ultra.1.1.1; obtain ⟨q, hq⟩ :=
                  h𝒰s_ultra.1.1.nonempty_of_mem hV₀; exact ⟨q, by simp⟩
              | insert V T _ _ =>
                have hVT_mem : ⋂ W ∈ insert V T, W.1 ∈ 𝒰s :=
                  h𝒰s_ultra.1.biInter_mem (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB)
                    univ_mem_clopenSets (fun W _ ↦ W.2)
                exact h𝒰s_ultra.1.1.nonempty_of_mem hVT_mem
            obtain ⟨q, hq⟩ := hS_ne
            refine ⟨q.1 j, mem_univ _, mem_iInter₂.mpr fun V hVS ↦ subset_closure ?_⟩
            exact ⟨q, mem_iInter₂.mp hq V hVS, rfl⟩
        obtain ⟨y, _, hy⟩ := h_inter
        exact ⟨y, by rintro _ ⟨V, hV, rfl⟩; exact mem_iInter.mp hy ⟨V, hV⟩⟩
      classical
      let pVal : J → OnePoint ℕ := fun j ↦
        natToOnePointNat (Nat.find (⟨onePointNatToNat (h𝒜_ne j).some,
          by rw [natToOnePointNat_onePointNatToNat]; exact (h𝒜_ne j).some_mem⟩ :
          ∃ n : ℕ, natToOnePointNat n ∈ ⋂₀ 𝒜 j))
      have hpVal_mem : ∀ j : J, pVal j ∈ ⋂₀ 𝒜 j := fun j ↦
        Nat.find_spec (⟨onePointNatToNat (h𝒜_ne j).some,
          by rw [natToOnePointNat_onePointNatToNat]; exact (h𝒜_ne j).some_mem⟩ :
          ∃ n : ℕ, natToOnePointNat n ∈ ⋂₀ 𝒜 j)
      have hOnePt_zdim : ZeroDimensionalSpace (OnePoint ℕ) :=
        have := isStronglyZeroDimensionalSpace_onePoint_nat; inferInstance
      have hpVal_P : pVal ∈ genExtensionCarrier (univ : Set C(X, OnePoint ℕ)) := by
        rw [genExtensionCarrier_def, mem_closure_iff]; intro O hOo hpO
        rw [isOpen_pi_iff] at hOo
        obtain ⟨K, U, hUo, hpU⟩ := hOo pVal hpO
        have hC_ex : ∀ j : K, ∃ C : Set (OnePoint ℕ), IsClopen C ∧ pVal j.1 ∈ C ∧ C ⊆ U j.1 :=
          fun j ↦ exists_isClopen_mem_of_isOpen (hUo j.1 j.2).1 (hUo j.1 j.2).2
        choose C hCc hpC hCU using hC_ex
        let W : K → Set ext.carrier := fun j ↦ {q : ext.carrier | q.1 j.1 ∈ C j}
        have hW_mem : ∀ j : K, W j ∈ 𝒰s := fun j ↦ by
          refine h𝒰s_max (W j)
            ((hCc j).preimage ((continuous_apply j.1).comp continuous_subtype_val)) fun V hV ↦ ?_
          have hpj : pVal j.1 ∈ closure ((fun q : ext.carrier ↦ q.1 j.1) '' V) :=
            mem_sInter.mp (hpVal_mem j.1) _ ⟨V, hV, rfl⟩
          obtain ⟨_, ⟨hqC, ⟨q, hqV, rfl⟩⟩⟩ :=
            mem_closure_iff.mp hpj (C j) (hCc j).isOpen (hpC j)
          exact ⟨q, hqC, hqV⟩
        have hWinter : (⋂ j : K, W j) ∈ 𝒰s := by
          simpa using h𝒰s_ultra.1.biInter_mem (s := Finset.univ)
            (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB)
            univ_mem_clopenSets (fun j _ ↦ hW_mem j)
        obtain ⟨q, hq⟩ := h𝒰s_ultra.1.1.nonempty_of_mem hWinter
        let B : Set (J → OnePoint ℕ) := {y : J → OnePoint ℕ | ∀ j ∈ K, y j ∈ U j}
        have hBo : IsOpen B := isOpen_pi_iff.mpr fun f hf ↦
          ⟨K, U, fun j hj ↦ ⟨(hUo j hj).1, hf j hj⟩, Subset.rfl⟩
        have hqB : q.1 ∈ B := fun j hj ↦ hCU ⟨j, hj⟩ (mem_iInter.mp hq ⟨j, hj⟩)
        obtain ⟨_, ⟨hyB, ⟨x, rfl⟩⟩⟩ := mem_closure_iff.mp q.2 B hBo hqB
        exact ⟨evalMap (univ : Set C(X, OnePoint ℕ)) x, hpU hyB, mem_range_self x⟩
      let p : ext.carrier := ⟨pVal, hpVal_P⟩
      have hp_inter : p ∈ ⋂₀ 𝒰s := by
        rw [mem_sInter]; intro V₀ hV₀
        by_contra hpV₀
        have hV₀_open : IsOpen V₀ᶜ := (h𝒰s_clopen V₀ hV₀).isClosed.isOpen_compl
        obtain ⟨O, hOo, hOeq⟩ := IsInducing.subtypeVal.isOpen_iff.mp hV₀_open
        have hpO : pVal ∈ O := by change p ∈ Subtype.val ⁻¹' O; rw [hOeq]; exact hpV₀
        rw [isOpen_pi_iff] at hOo
        obtain ⟨K, U, hUo, hpU⟩ := hOo pVal hpO
        have hC_ex : ∀ j : K, ∃ C : Set (OnePoint ℕ), IsClopen C ∧ pVal j.1 ∈ C ∧ C ⊆ U j.1 :=
          fun j ↦ exists_isClopen_mem_of_isOpen (hUo j.1 j.2).1 (hUo j.1 j.2).2
        choose C hCc hpC hCU using hC_ex
        let W : K → Set ext.carrier := fun j ↦ {q : ext.carrier | q.1 j.1 ∈ C j}
        have hW_mem : ∀ j : K, W j ∈ 𝒰s := fun j ↦ by
          refine h𝒰s_max (W j)
            ((hCc j).preimage ((continuous_apply j.1).comp continuous_subtype_val)) fun V hV ↦ ?_
          have hpj : pVal j.1 ∈ closure ((fun q : ext.carrier ↦ q.1 j.1) '' V) :=
            mem_sInter.mp (hpVal_mem j.1) _ ⟨V, hV, rfl⟩
          obtain ⟨_, ⟨hqC, ⟨q, hqV, rfl⟩⟩⟩ :=
            mem_closure_iff.mp hpj (C j) (hCc j).isOpen (hpC j)
          exact ⟨q, hqC, hqV⟩
        have hWinter : (⋂ j : K, W j) ∈ 𝒰s := by
          simpa using h𝒰s_ultra.1.biInter_mem (s := Finset.univ)
            (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB)
            univ_mem_clopenSets (fun j _ ↦ hW_mem j)
        obtain ⟨q, hq⟩ := h𝒰s_ultra.1.1.nonempty_of_mem hWinter
        have hqO : q.1 ∈ O := hpU fun j hj ↦ hCU ⟨j, hj⟩ (mem_iInter.mp hq ⟨j, hj⟩)
        have hqV₀c : q ∈ V₀ᶜ := by rw [← hOeq]; exact hqO
        have hqV₀ : q ∈ V₀ := by
          have hinter_all : (⋂ j : K, W j) ∩ V₀ ∈ 𝒰s :=
            h𝒰s_ultra.1.inter_mem (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB) hWinter hV₀
          obtain ⟨r, hrW, hrV₀⟩ := h𝒰s_ultra.1.1.nonempty_of_mem hinter_all
          exact False.elim (Set.disjoint_left.mp (by
            rw [Set.disjoint_left]; intro z hzW hzV₀
            have hzO : z.1 ∈ O := hpU fun j hj ↦ hCU ⟨j, hj⟩ (mem_iInter.mp hzW ⟨j, hj⟩)
            have hzV₀c : z ∈ V₀ᶜ := by rw [← hOeq]; exact hzO
            exact hzV₀c hzV₀) hrW hrV₀)
        exact hqV₀c hqV₀
      have hp_not_emb : p ∉ range ext.emb := by
        rintro ⟨x, hxp⟩
        have hx_inter : x ∈ ⋂₀ 𝒰 := by
          rw [mem_sInter]; intro U hU
          have hpU : ext.emb x ∈ closure (ext.emb '' U) :=
            hxp ▸ mem_sInter.mp hp_inter _ ⟨U, hU, rfl⟩
          rw [← (h𝒰.1.1.2.1 hU).isClosed.closure_eq]
          exact ext.isEmbedding.isInducing.closure_eq_preimage_closure_image U ▸ hpU
        rw [hfree] at hx_inter; exact hx_inter
      obtain ⟨f, hfp, hfx⟩ :=
        (isNCompactSpace_iff_forall_notMem_range_exists_eq_infty X).mp hX p hp_not_emb
      let V : ℕ → Set (OnePoint ℕ) := fun n ↦
        {z : OnePoint ℕ | ∀ k ≤ n, z ≠ (k : OnePoint ℕ)}
      have hV_clopen : ∀ n : ℕ, IsClopen (V n) := fun n ↦ by
        have hcompl : (V n)ᶜ = (OnePoint.some : ℕ → OnePoint ℕ) '' ↑(Finset.range (n + 1)) := by
          ext z; cases z using OnePoint.rec <;> simp [V, eq_comm]
        rw [← isClopen_compl_iff, hcompl]
        exact ⟨(Finset.finite_toSet _).image _ |>.isClosed,
          OnePoint.isOpen_image_coe.mpr (isOpen_discrete _)⟩
      let W : ℕ → Set X := fun n ↦ ext.emb ⁻¹' (f ⁻¹' V n)
      have hW_mem : ∀ n : ℕ, W n ∈ 𝒰 := fun n ↦ by
        refine ((isSetUltrafilter_iff_forall_inter_nonempty
          (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB) h𝒰.1.1).mp h𝒰)
          (W n) ((hV_clopen n).preimage (f.continuous.comp ext.continuous_emb)) fun U hU ↦ ?_
        have hpU : p ∈ closure (ext.emb '' U) := mem_sInter.mp hp_inter _ ⟨U, hU, rfl⟩
        have hpfn : p ∈ f ⁻¹' V n := by
          change f p ∈ V n; rw [hfp]; intro k _; exact (OnePoint.coe_ne_infty k).symm
        obtain ⟨_, ⟨hqfn, ⟨x, hxU, rfl⟩⟩⟩ :=
          mem_closure_iff.mp hpU (f ⁻¹' V n) ((hV_clopen n).isOpen.preimage f.continuous) hpfn
        exact ⟨x, hqfn, hxU⟩
      obtain ⟨x₀, hx₀⟩ := hcip W hW_mem
      cases hval : f (ext.emb x₀) using OnePoint.rec with
      | infty => exact hfx x₀ hval
      | coe m =>
        have hxm : f (ext.emb x₀) ∈ V m := mem_iInter.mp hx₀ m
        rw [hval] at hxm
        exact hxm m le_rfl rfl
    · -- Direction (←): if `X` is not `ℕ`-compact, build a free clopen ultrafilter with c.i.p.
      by_contra hX_not
      have hnot := (isNCompactSpace_iff_forall_notMem_range_exists_eq_infty X).not.mp hX_not
      dsimp only at hnot
      push Not at hnot
      obtain ⟨p₀, hp₀_not, hp₀_fin⟩ := hnot
      let ℱ : Set (Set X) := {A ∈ clopenSets X | p₀ ∈ closure (ext.emb '' A)}
      have hℱ_base : IsSetFilterBase (clopenSets X) ℱ := by
        refine ⟨?_, fun _ h ↦ h.1, ?_⟩
        · exact ⟨univ, univ_mem_clopenSets, by rw [image_univ]; exact ext.denseRange_emb p₀⟩
        · intro A hA B hB
          have hpAB : p₀ ∈ closure (ext.emb '' (A ∩ B)) := by
            rw [closure_emb_image_inter A B hA.1 hB.1]; exact ⟨hA.2, hB.2⟩
          refine ⟨A ∩ B, ⟨inter_mem_clopenSets hA.1 hB.1, hpAB⟩, ?_, Subset.rfl⟩
          by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
          simp [hemp] at hpAB
      have hℱ_ultra : IsSetUltrafilter (clopenSets X) ℱ := by
        refine (isSetUltrafilter_iff_forall_inter_nonempty
          (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB) hℱ_base).mpr fun A hAc hmeet ↦ ?_
        refine ⟨hAc, ?_⟩
        by_contra hpA
        have hpAc : p₀ ∈ closure (ext.emb '' Aᶜ) := by
          rw [← compl_closure_emb_image A hAc]; exact hpA
        obtain ⟨x, hxA, hxAc⟩ := hmeet Aᶜ ⟨hAc.compl, hpAc⟩
        exact hxAc hxA
      have hℱ_free : IsFreeSetFilter ℱ := by
        rw [isFreeSetFilter_iff, eq_empty_iff_forall_notMem]; intro x hx
        obtain ⟨U, V, hUo, hVo, hpU, hxV, hUV⟩ :=
          t2_separation (fun h : p₀ = ext.emb x ↦ hp₀_not ⟨x, h.symm⟩)
        obtain ⟨C, hCc, hxC, hCV⟩ := exists_isClopen_mem_of_isOpen
          (hVo.preimage ext.continuous_emb) hxV
        have hCc_mem : Cᶜ ∈ ℱ := ⟨hCc.compl, by
          by_contra hpCc
          have hpC : p₀ ∈ closure (ext.emb '' C) := by
            have h1 := compl_closure_emb_image C hCc
            rw [← compl_compl (closure (ext.emb '' C)), h1]
            exact hpCc
          obtain ⟨_, ⟨hqU, ⟨y, hyC, rfl⟩⟩⟩ := mem_closure_iff.mp hpC U hUo hpU
          exact Set.disjoint_left.mp hUV hqU (hCV hyC)⟩
        exact mem_sInter.mp hx Cᶜ hCc_mem hxC
      refine hnofree ℱ hℱ_ultra (fun F hF ↦ ?_) hℱ_free
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      let G : ℕ → Set X := fun n ↦ ⋂ k ≤ n, F k
      have hG_clopen : ∀ n : ℕ, IsClopen (G n) := fun n ↦
        (finite_le_nat n).isClopen_biInter fun k _ ↦ (hF k).1
      have hG_anti : Antitone G := antitone_nat_of_succ_le fun n ↦
        subset_iInter₂ fun k hk ↦ iInter₂_subset k (Nat.le_succ_of_le hk)
      have hG_mem : ∀ n : ℕ, G n ∈ ℱ := fun n ↦ by
        induction n with
        | zero => simpa [G] using hF 0
        | succ k ih =>
          have hGeq : G (k + 1) = G k ∩ F (k + 1) := by
            ext x; simp only [G, mem_iInter, mem_inter_iff, Nat.le_succ_iff]
            exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), h (k + 1) (Or.inr rfl)⟩,
              fun ⟨h1, h2⟩ i hi ↦ hi.elim (h1 i) (fun e ↦ e ▸ h2)⟩
          rw [hGeq]
          exact ⟨inter_mem_clopenSets (hG_clopen k) (hF (k + 1)).1, by
            rw [closure_emb_image_inter (G k) (F (k + 1)) (hG_clopen k) (hF (k + 1)).1]
            exact ⟨ih.2, (hF (k + 1)).2⟩⟩
      have hG_inter_empty : (⋂ n : ℕ, G n) = ∅ := by
        rw [← hemp]; refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · exact mem_iInter.mpr fun n ↦ mem_iInter₂.mp (mem_iInter.mp hx n) n le_rfl
        · exact mem_iInter.mpr fun n ↦ mem_iInter₂.mpr fun k _ ↦ mem_iInter.mp hx k
      have hex_not : ∀ x : X, ∃ n : ℕ, x ∉ G n := fun x ↦ by
        by_contra hall; push Not at hall
        have hx : x ∈ ⋂ n : ℕ, G n := mem_iInter.mpr hall
        rw [hG_inter_empty] at hx; exact hx
      classical
      let f₀ : X → ℕ := fun x ↦ Nat.find (hex_not x)
      have hf₀_cont : Continuous f₀ := by
        rw [continuous_discrete_rng]; intro m
        have hpre : f₀ ⁻¹' {m} = (⋂ k < m, G k) \ G m := by
          ext x; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_iInter, f₀]
          rw [Nat.find_eq_iff]; simp only [not_not, and_comm]
        rw [hpre]
        exact ((finite_lt_nat m).isClopen_biInter fun k _ ↦ hG_clopen k).diff
          (hG_clopen m) |>.isOpen
      let f₁ : C(X, OnePoint ℕ) := ⟨fun x ↦ (f₀ x : OnePoint ℕ),
        OnePoint.continuous_coe.comp hf₀_cont⟩
      obtain ⟨g₀, hg₀, _⟩ := hext.existsUnique_continuousMap_of_isECompact
        (isECompact_self (OnePoint ℕ)) f₁
      have hg₀_fin : g₀ p₀ ≠ ∞ := fun hinf ↦ by
        obtain ⟨x, hx⟩ := hp₀_fin g₀ hinf
        rw [hg₀] at hx
        exact OnePoint.coe_ne_infty _ hx
      cases hval : g₀ p₀ using OnePoint.rec with
      | infty => exact hg₀_fin hval
      | coe m =>
        have hpGm : p₀ ∈ closure (ext.emb '' G m) := (hG_mem m).2
        have hopen : IsOpen (g₀ ⁻¹' {(m : OnePoint ℕ)}) :=
          (image_singleton ▸ OnePoint.isOpen_image_coe.mpr (isOpen_discrete {m})).preimage
            g₀.continuous
        obtain ⟨_, ⟨hqm, ⟨x, hxGm, rfl⟩⟩⟩ :=
          mem_closure_iff.mp hpGm (g₀ ⁻¹' {(m : OnePoint ℕ)}) hopen hval
        have hf₀x : f₀ x = m := Option.some.inj ((hg₀ x).symm.trans hqm)
        have hxGm' : x ∈ G (f₀ x) := hf₀x.symm ▸ hxGm
        exact Nat.find_spec (hex_not x) hxGm'

end Papers.arxiv_2408_01461
