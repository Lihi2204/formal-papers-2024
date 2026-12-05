module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Piotr Koszmider,
   "Products of C*-algebras that do not embed into the Calkin algebra", arXiv:2412.11191,
   https://arxiv.org/abs/2412.11191, DOI: https://doi.org/10.4064/fm250516-22-9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11191.NonCompactProduct

/-!
# Section 4 and Main Theorem: Reduced Products and Coronas of Stabilizations

Formalizes all Section 4 results and the headline Section 1 theorem of Damian Głodkowski and
Piotr Koszmider, *Products of C*-algebras that do not embed into the Calkin algebra*
(`arXiv:2412.11191`), under standard Lean axioms (`main.tex:196-214`, `1042-1129`):

1. **Theorem `\label{reduced_products}` (`no_emb_reducedProduct_calkin`)**: in the Cohen model
   (`ZFClass.IsCohenModel`), if each non-unital $C^*$-algebra $\mathcal{A}_n$ admits a
   pairwise orthogonal family of star projections of cardinality $2^{\aleph_0}$ and
   $\wp(\mathbb{N}) / \mathcal{I}$ is infinite, then $\prod_{n \in \mathbb{N}} \mathcal{A}_n /
   \bigoplus_{\mathcal{I}} \mathcal{A}_n$ does not embed into $\mathcal{Q}(\ell_2)$.
2. **Corollary `\label{cor_products}` (`no_emb_product_calkin`, `no_emb_calkinProd_calkin`)**: in
   the Cohen model, neither $\prod_{n \in \mathbb{N}} \mathcal{A}_n$ nor
   $(\mathcal{Q}(\ell_2))^{\mathbb{N}}$ embeds into $\mathcal{Q}(\ell_2)$.
3. **Corollary `\label{corona-no-embedding}` (`no_emb_coronaStabilization_calkin`,
   `no_emb_coronaStabilization_calkin_self`)**: in the Cohen model, neither
   $\mathcal{Q}(\mathcal{A} \otimes \mathcal{K}(\ell_2))$ nor
   $\mathcal{Q}(\mathcal{Q}(\ell_2) \otimes \mathcal{K}(\ell_2))$ embeds into
   $\mathcal{Q}(\ell_2)$.
4. **Theorem `\label{main}` (`no_emb_products_and_coronas_calkin_main`)**: combined headline
   theorem collecting $(c_0(2^{\aleph_0}))^{\mathbb{N}}$, products, reduced products, and coronas
   of stabilizations.
5. **Intended-domain non-vacuity and `\label{cor_products}` ideal counterexamples**:
   explicit witnesses verifying that the $C^*$-algebra, ideal, and projection hypotheses are
   jointly inhabited on genuine non-degenerate infinite-dimensional objects, together with the
   counterexample showing why `{{0}}` (`main.tex:1075`) is not an ideal and its principal ideal
   kills coordinate `0` rather than recovering the full product.

## Source correspondence

- Theorem `\label{reduced_products}` (`main.tex:1046-1051`): `no_emb_reducedProduct_calkin`.
- Corollary `\label{cor_products}` (`main.tex:1075-1082`): `no_emb_product_calkin`,
  `no_emb_calkinProd_calkin`.
- Corollary `\label{corona-no-embedding}` (`main.tex:1119-1125`):
  `no_emb_coronaStabilization_calkin`, `no_emb_coronaStabilization_calkin_self`.
- Theorem `\label{main}` (`main.tex:196-214`): `no_emb_products_and_coronas_calkin_main`.

## Formalization Notes

- In `main.tex:1075` (preceding Corollary `\label{cor_products}`), the specialization is written as
  `Taking \I = \{\{0\}\}`. Literally `({{0}} : Set (Set ℕ))` does not contain `∅`, so it is not
  an ideal of subsets of `ℕ` (`notMem_empty_singleton_singleton_zero`), while the principal ideal
  `Order.Ideal.principal ({0} : Set ℕ)` contains coordinate-`0` elements
  (`single_mem_reducedIdeal_principal_singleton_zero`) so its reduced product kills coordinate `0`.
  Using the trivial ideal `⊥ = {∅}` (`mem_reducedIdeal_bot_iff`) yields the full product
  `lp A ⊤`.
-/

public section

open CStarAlgebra Set ZFClass
open scoped CStarAlgebra lp

namespace Papers.arxiv_2412_11191

/-! ### 1. Section 4 Obstruction Theorems and Headline Theorem `\label{main}` -/

section ReducedProductAndCorona

universe u v w

/-- **Theorem `\label{reduced_products}`**: in the Cohen model (`ZFClass.IsCohenModel`), if
for every $n \in \mathbb{N}$ a non-unital $C^*$-algebra $\mathcal{A}_n$ admits a pairwise
orthogonal family of star projections of cardinality $2^{\aleph_0}$
(`HasContinuumOrthogonalProjections (A n)`) and $\mathcal{I}$ is an ideal of subsets of
$\mathbb{N}$ whose quotient Boolean algebra $\wp(\mathbb{N}) / \mathcal{I}$ is infinite, then the
reduced product $\prod_{n \in \mathbb{N}} \mathcal{A}_n / \bigoplus_{\mathcal{I}} \mathcal{A}_n$
admits no injective non-unital $*$-algebra homomorphism into the Calkin algebra
$\mathcal{Q}(\ell_2)$. -/
theorem no_emb_reducedProduct_calkin (hCohen : ZFClass.IsCohenModel.{w})
    (A : ℕ → Type u) [∀ n, NonUnitalCStarAlgebra (A n)]
    (hA : ∀ n, HasContinuumOrthogonalProjections (A n))
    (I : Order.Ideal (Set ℕ)) [Infinite I.BooleanQuotient] :
    ¬ ∃ Φ : ((lp A ⊤) ⧸ reducedIdeal A I) →⋆ₙₐ[ℂ]
      ContinuousLinearMap.CalkinAlgebra ℂ L2,
      Function.Injective Φ := by
  rintro ⟨Φ, hΦ⟩
  have hproj : ∀ n : ℕ, ∃ p : Cardinal.continuum.{0}.out → A n,
      (∀ α, IsStarProjection (p α)) ∧ (∀ α β, α ≠ β → p α * p β = 0) ∧
        (∀ α, p α ≠ 0) := by
    intro n
    obtain ⟨p, _, hp, horth, hne⟩ := (hA n).exists_indexed_nonzero
    exact ⟨p, hp, horth, hne⟩
  obtain ⟨B, hB_disj, hB_not_mem⟩ :=
    exists_pairwiseDisjoint_notMem_of_infinite_booleanQuotient I
  obtain ⟨Ψ, hΨ⟩ := exists_emb_c0ContinuumProd_reducedProduct A hproj I ⟨B, hB_disj, hB_not_mem⟩
  exact no_emb_c0ContinuumProd_calkin hCohen ⟨Φ.comp Ψ, hΦ.comp hΨ⟩

/-- **Corollary `\label{cor_products}` (part 1)**: in the Cohen model (`ZFClass.IsCohenModel`),
if for every $n \in \mathbb{N}$ a non-unital $C^*$-algebra $\mathcal{A}_n$ admits a pairwise
orthogonal family of star projections of cardinality $2^{\aleph_0}$, then the product
$\prod_{n \in \mathbb{N}} \mathcal{A}_n$ admits no injective non-unital $*$-algebra homomorphism
into $\mathcal{Q}(\ell_2)$. -/
theorem no_emb_product_calkin (hCohen : ZFClass.IsCohenModel.{w})
    (A : ℕ → Type u) [∀ n, NonUnitalCStarAlgebra (A n)]
    (hA : ∀ n, HasContinuumOrthogonalProjections (A n)) :
    ¬ ∃ Φ : lp A ⊤ →⋆ₙₐ[ℂ] ContinuousLinearMap.CalkinAlgebra ℂ L2,
      Function.Injective Φ := by
  rintro ⟨Φ, hΦ⟩
  obtain ⟨Ψ, hΨ⟩ := exists_emb_reducedProduct_bot_product A
  have : Infinite (⊥ : Order.Ideal (Set ℕ)).BooleanQuotient := infinite_booleanQuotient_bot
  exact no_emb_reducedProduct_calkin hCohen A hA (⊥ : Order.Ideal (Set ℕ))
    ⟨Φ.comp Ψ, hΦ.comp hΨ⟩

/-- **Corollary `\label{cor_products}` (part 2)**: in the Cohen model (`ZFClass.IsCohenModel`),
there is no injective non-unital $*$-algebra homomorphism from $(\mathcal{Q}(\ell_2))^{\mathbb{N}}$
into $\mathcal{Q}(\ell_2)$. -/
theorem no_emb_calkinProd_calkin (hCohen : ZFClass.IsCohenModel.{w}) :
    ¬ ∃ Φ : lp (fun _ : ℕ ↦ ContinuousLinearMap.CalkinAlgebra ℂ L2) ⊤ →⋆ₙₐ[ℂ]
      ContinuousLinearMap.CalkinAlgebra ℂ L2,
      Function.Injective Φ :=
  no_emb_product_calkin hCohen _ fun _ ↦ hasContinuumOrthogonalProjections_calkin

/-- **Corollary `\label{corona-no-embedding}` (part 1)**: in the Cohen model
(`ZFClass.IsCohenModel`), there is no injective non-unital $*$-algebra homomorphism from the
corona $\mathcal{Q}(\mathcal{A} \otimes \mathcal{K}(\ell_2))$ of the stabilization of
$\mathcal{A}$ into $\mathcal{Q}(\ell_2)$ for any non-unital $C^*$-algebra $\mathcal{A}$
admitting a pairwise orthogonal family of star projections of cardinality $2^{\aleph_0}$. -/
theorem no_emb_coronaStabilization_calkin (hCohen : ZFClass.IsCohenModel.{w})
    (A : Type u) [NonUnitalCStarAlgebra A]
    (hA : HasContinuumOrthogonalProjections A) :
    ¬ ∃ Φ : CoronaAlgebra (CompactStabilization A) →⋆ₙₐ[ℂ]
      ContinuousLinearMap.CalkinAlgebra ℂ L2,
      Function.Injective Φ := by
  rintro ⟨Φ, hΦ⟩
  obtain ⟨J, hJ⟩ := exists_emb_seqModFin_coronaStabilization A
  have : Infinite (Order.Ideal.finiteIdeal ℕ).BooleanQuotient := BooleanAlgebra.infinite_pomegaFin
  exact no_emb_reducedProduct_calkin hCohen (fun _ : ℕ ↦ A) (fun _ ↦ hA)
    (Order.Ideal.finiteIdeal ℕ) ⟨Φ.comp J, hΦ.comp hJ⟩

/-- **Corollary `\label{corona-no-embedding}` (part 2)**: in the Cohen model
(`ZFClass.IsCohenModel`), there is no injective non-unital $*$-algebra homomorphism from
$\mathcal{Q}(\mathcal{Q}(\ell_2) \otimes \mathcal{K}(\ell_2))$ into $\mathcal{Q}(\ell_2)$. -/
theorem no_emb_coronaStabilization_calkin_self (hCohen : ZFClass.IsCohenModel.{w}) :
    ¬ ∃ Φ :
      CoronaAlgebra (CompactStabilization (ContinuousLinearMap.CalkinAlgebra ℂ L2)) →⋆ₙₐ[ℂ]
        ContinuousLinearMap.CalkinAlgebra ℂ L2,
      Function.Injective Φ :=
  no_emb_coronaStabilization_calkin hCohen _ hasContinuumOrthogonalProjections_calkin

/-- **Theorem `\label{main}`**: in the Cohen model (`ZFClass.IsCohenModel`), none of the
following non-unital $C^*$-algebras embed into the Calkin algebra $\mathcal{Q}(\ell_2)$:
1. $(c_0(2^{\aleph_0}))^{\mathbb{N}}$;
2. products $\prod_{n \in \mathbb{N}} \mathcal{A}_n$ where each $\mathcal{A}_n$ admits
   $2^{\aleph_0}$ pairwise orthogonal projections;
3. reduced products $\prod_{n \in \mathbb{N}} \mathcal{A}_n / \bigoplus_{\mathcal{I}}
   \mathcal{A}_n$ where each $\mathcal{A}_n$ admits $2^{\aleph_0}$ pairwise orthogonal
   projections and $\wp(\mathbb{N}) / \mathcal{I}$ is infinite;
4. corona algebras $\mathcal{Q}(\mathcal{A} \otimes \mathcal{K}(\ell_2))$ of stabilizations of
   $C^*$-algebras $\mathcal{A}$ admitting $2^{\aleph_0}$ pairwise orthogonal projections. -/
theorem no_emb_products_and_coronas_calkin_main (hCohen : ZFClass.IsCohenModel.{w}) :
    (¬ ∃ T : lp (fun _ : ℕ ↦ c0 Cardinal.continuum.{0}.out) ⊤ →⋆ₙₐ[ℂ]
        ContinuousLinearMap.CalkinAlgebra ℂ L2, Function.Injective T) ∧
    (∀ (A : ℕ → Type u) [∀ n, NonUnitalCStarAlgebra (A n)],
      (∀ n, HasContinuumOrthogonalProjections (A n)) →
      ¬ ∃ Φ : lp A ⊤ →⋆ₙₐ[ℂ] ContinuousLinearMap.CalkinAlgebra ℂ L2,
        Function.Injective Φ) ∧
    (∀ (A : ℕ → Type u) [∀ n, NonUnitalCStarAlgebra (A n)],
      (∀ n, HasContinuumOrthogonalProjections (A n)) →
      ∀ (I : Order.Ideal (Set ℕ)) [Infinite I.BooleanQuotient],
      ¬ ∃ Φ : ((lp A ⊤) ⧸ reducedIdeal A I) →⋆ₙₐ[ℂ]
        ContinuousLinearMap.CalkinAlgebra ℂ L2, Function.Injective Φ) ∧
    (∀ (A : Type v) [NonUnitalCStarAlgebra A],
      HasContinuumOrthogonalProjections A →
      ¬ ∃ Φ : CoronaAlgebra (CompactStabilization A) →⋆ₙₐ[ℂ]
        ContinuousLinearMap.CalkinAlgebra ℂ L2, Function.Injective Φ) :=
  ⟨no_emb_c0ContinuumProd_calkin hCohen,
   fun A _ hA ↦ no_emb_product_calkin hCohen A hA,
   fun A _ hA I _ ↦ no_emb_reducedProduct_calkin hCohen A hA I,
   fun A _ hA ↦ no_emb_coronaStabilization_calkin hCohen A hA⟩

end ReducedProductAndCorona

/-! ### 2. Intended-Domain Joint Non-Vacuity Witnesses and Specialization Counterexample -/

section NonVacuityAndErrata

/-- Intended-domain witness for `no_emb_reducedProduct_calkin` and
`no_emb_coronaStabilization_calkin` on the non-commutative Calkin algebra
$\mathcal{Q}(\ell_2)$ and the Fréchet ideal `Order.Ideal.finiteIdeal ℕ` of finite subsets of
$\mathbb{N}$. -/
theorem joint_main_hypotheses_inhabited_on_calkin :
    Nontrivial (ContinuousLinearMap.CalkinAlgebra ℂ L2) ∧
      (∀ _ : ℕ, HasContinuumOrthogonalProjections (ContinuousLinearMap.CalkinAlgebra ℂ L2)) ∧
      Infinite (Order.Ideal.finiteIdeal ℕ).BooleanQuotient :=
  ⟨nontrivial_calkinAlgebra,
   fun _ ↦ hasContinuumOrthogonalProjections_calkin,
   BooleanAlgebra.infinite_pomegaFin⟩

/-- Intended-domain witness for `no_emb_reducedProduct_calkin` and `no_emb_product_calkin` on the
commutative continuum-dimensional algebra $c_0(2^{\aleph_0})$ and the bottom ideal `⊥ = {∅}`. -/
theorem joint_main_hypotheses_inhabited_on_c0Continuum :
    (∀ _ : ℕ, HasContinuumOrthogonalProjections (c0 Cardinal.continuum.{0}.out)) ∧
      Infinite (⊥ : Order.Ideal (Set ℕ)).BooleanQuotient :=
  ⟨fun _ ↦ hasContinuumOrthogonalProjections_c0Continuum,
   infinite_booleanQuotient_bot⟩

private lemma tailProj_notMem_compactTwoSidedIdeal (n : ℕ) :
    tailProj n ∉ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2 := by
  intro htail
  have hhead : headProj n ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2 := by
    rw [ContinuousLinearMap.mem_compactTwoSidedIdeal_iff]
    exact (hasFiniteRange_headProj n).isCompactOperator
  have h1 : (1 : L2 →L[ℂ] L2) = headProj n + tailProj n := by
    ext x k
    simp [headProj_apply, tailProj_apply]
    by_cases hk : k < n
    · have hn : ¬ n ≤ k := by omega
      simp [hk, hn]
    · have hn : n ≤ k := by omega
      simp [hk, hn]
  have h1mem : (1 : L2 →L[ℂ] L2) ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2 := by
    rw [h1]
    exact (ContinuousLinearMap.compactTwoSidedIdeal ℂ L2).add_mem hhead htail
  exact one_notMem_compactTwoSidedIdeal h1mem

/-- Intended-domain witness showing that the operator hypotheses of
`exists_disjoint_noncompact_prod` (`main.tex`, Proposition `\label{non-compact}`) are jointly
consistent on non-constant non-compact projections `E n _ = tailProj n` and
`B _ = 1 : L2 →L[ℂ] L2`. -/
theorem operator_hypotheses_inhabited_noncompact_prod
    (I : Type*) :
    ∃ (E : ℕ → I → L2 →L[ℂ] L2) (B : (ℕ → I) → L2 →L[ℂ] L2),
      (∀ n α, IsStarProjection (E n α)) ∧
      (∀ n α, E n α ∉ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2) ∧
      (∀ γ, IsStarProjection (B γ)) ∧
      (∀ γ n, E n (γ n) ≤^K B γ) := by
  refine ⟨fun n _ ↦ tailProj n, fun _ ↦ 1,
    fun n _ ↦ isStarProjection_tailProj n,
    fun n _ ↦ tailProj_notMem_compactTwoSidedIdeal n,
    fun _ ↦ by rw [isStarProjection_iff]; exact ⟨IsIdempotentElem.one, IsSelfAdjoint.one _⟩,
    fun _ n ↦ ?_⟩
  rw [essentialProjLe_iff, one_mul, sub_self]
  exact (ContinuousLinearMap.compactTwoSidedIdeal ℂ L2).zero_mem

/-- Erratum counterexample for the literal text `\I = \{\{0\}\}` (`main.tex:1075`): the literal
singleton family `{({0} : Set ℕ)}` omits `∅`, so it is not downward-closed and cannot be an ideal
of subsets of `ℕ`. -/
theorem notMem_empty_singleton_singleton_zero :
    (∅ : Set ℕ) ∉ ({({0} : Set ℕ)} : Set (Set ℕ)) := by
  simp [Set.ext_iff]

/-- Erratum counterexample for the principal ideal generated by `{0}` in `main.tex:1075`:
`lp.single ⊤ 0 (1 : ℂ)` is nonzero in `lp (fun _ : ℕ ↦ ℂ) ⊤` yet belongs to
`reducedIdeal _ (Order.Ideal.principal ({0} : Set ℕ))`, so quotienting by it annihilates
coordinate `0` instead of recovering the full product. -/
theorem single_mem_reducedIdeal_principal_singleton_zero :
    lp.single (E := fun _ : ℕ ↦ ℂ) ⊤ 0 (1 : ℂ) ≠ 0 ∧
      lp.single (E := fun _ : ℕ ↦ ℂ) ⊤ 0 (1 : ℂ) ∈
        reducedIdeal (fun _ : ℕ ↦ ℂ) (Order.Ideal.principal ({0} : Set ℕ)) := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) ⊤ ↦ x 0) h0
    simp at h
  · refine TwoSidedIdeal.le_topologicalClosure _ ?_
    rw [mem_reducedRawIdeal_iff, Order.Ideal.mem_principal]
    intro n hn
    by_contra hn0
    rw [Set.mem_singleton_iff] at hn0
    simp [lp.single_apply, hn0] at hn

end NonVacuityAndErrata

end Papers.arxiv_2412_11191
