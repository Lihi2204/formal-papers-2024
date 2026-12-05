module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quy Thuong Lê, Hoang Long Nguyen, "The
   Igusa local zeta function of certain Thom-Sebastiani type functions", arXiv:2412.08354v1,
   https://arxiv.org/abs/2412.08354. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Papers.arxiv_2412_08354.Defs
public import Papers.arxiv_2412_08354.ImportantLemma
public import Papers.arxiv_2412_08354.NewtonPolyhedron

import Papers.arxiv_2412_08354.ConsecutivePhase
import Papers.arxiv_2412_08354.FaceComputation
import Papers.arxiv_2412_08354.SimplicialCone
import Papers.arxiv_2412_08354.SingularityBounds
import Papers.arxiv_2412_08354.StationaryPhase

/-!
# Repaired Corollary `main-cor` and Main Theorem (`maintheorem`) in `arXiv:2412.08354`

This module formalizes the remaining headline results of Quy Thuong Lê and Hoang Long Nguyen,
*The Igusa local zeta function of certain Thom-Sebastiani type functions* (`arXiv:2412.08354`,
Section 4.2) under standard Lean axioms:

1. Repaired Corollary `main-cor` (`igusaZetaRegion_faceCone_prod_ratPoly_div`): for Newton
   non-critical `f, g` and proper faces `τ, γ` of `Γ_f, Γ_g`,
   `Z_{Δ_τ × Δ_γ}(f ⊕ g; s) = Q(q^{-s}) / ((1 - q^{-1-s}) ∏_{a,b} (1 - q^{c_{a,b}(s)}))`
   (with the repaired `+c_{a_i,b_j}(s)` sign in place of the literal printed `-c_{a_i,b_j}(s)`
   refuted in `Papers/arxiv_2412_08354/ErrataMainCor.lean`).
2. Main Theorem (`igusaZeta_thomSebastiani_eq_ratPoly_div`, `maintheorem`): for Newton
   non-critical `f, g`,
   `Z(f ⊕ g; s) = P(q^{-s}) / ((1 - q^{-1-s}) ∏_{a ∈ 𝒟_f, b ∈ 𝒟_g} (1 - q^{c_{a,b}(s)}))`.
3. Non-vacuity witnesses on `ℚ_[5]` (`cor_main_repaired_witness_hypotheses`,
   `cor_main_repaired_witness`, `main_theorem_witness_hypotheses`, `main_theorem_witness`)
   verifying joint satisfiability of all hypotheses on two-variable non-monomial
   Thom--Sebastiani polynomials.

## Main declarations

* `Papers.arxiv_2412_08354.igusaZetaRegion_faceCone_prod_ratPoly_div`
* `Papers.arxiv_2412_08354.igusaZeta_thomSebastiani_eq_ratPoly_div`
* `Papers.arxiv_2412_08354.cor_main_repaired_witness_hypotheses`
* `Papers.arxiv_2412_08354.cor_main_repaired_witness`
* `Papers.arxiv_2412_08354.main_theorem_witness_hypotheses`
* `Papers.arxiv_2412_08354.main_theorem_witness`

## Source correspondence

* `main.tex` (`arXiv:2412.08354`):
  - Introduction & Section 4.2 (L95--101, L674--680, L891--903):
    `igusaZeta_thomSebastiani_eq_ratPoly_div` (Theorem `maintheorem`).
  - Section 4.2 (L862--887): `igusaZetaRegion_faceCone_prod_ratPoly_div`
    (repaired Corollary `main-cor`).

## Formalization Notes

Corollary `main-cor` (`main.tex:862--868`) prints `1 - q^{-c_{a_i,b_j}(s)}` in its denominator
instead of `1 - q^{c_{a_i,b_j}(s)}` (refuted in `Papers/arxiv_2412_08354/ErrataMainCor.lean`).
Here `igusaZetaRegion_faceCone_prod_ratPoly_div` proves the repaired statement with
`1 - q^{c_{a_i,b_j}(s)}`.
-/

public section

open Filter MeasureTheory Set ValuativeRel
open scoped Polynomial

namespace Papers.arxiv_2412_08354

/-! ### Part 1: Lattice Grid, Cone Partitioning, and Repaired Corollary `main-cor` -/

section RepairedMainCor

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private def natGrid (ι : Type*) : Set (ι → ℝ) :=
  {y : ι → ℝ | ∃ k : ι → ℕ, y = fun r ↦ (k r : ℝ)}

private lemma valuationRegion_prodRegion_inter_natGrid {ι κ : Type*}
    (A : Set (ι → ℝ)) (B : Set (κ → ℝ)) :
    valuationRegion K (prodRegion A B) =
      valuationRegion K (prodRegion (A ∩ natGrid ι) (B ∩ natGrid κ)) := by
  ext z
  simp only [mem_valuationRegion_iff, mem_prodRegion_iff, Set.mem_inter_iff, natGrid,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨k, ⟨hA, hB⟩, hzk⟩ ↦ ⟨k, ⟨⟨hA, k ∘ Sum.inl, rfl⟩, ⟨hB, k ∘ Sum.inr, rfl⟩⟩, hzk⟩,
    fun ⟨k, ⟨⟨hA, _⟩, ⟨hB, _⟩⟩, hzk⟩ ↦ ⟨k, ⟨hA, hB⟩, hzk⟩⟩

private lemma support_monomialScale_eq {ι R : Type*} [Finite ι] [CommRing R] [IsDomain R]
    {π : R} (hπ : π ≠ 0) (k : ι → ℕ) (f : MvPolynomial ι R) :
    (monomialScale π k f).support = f.support := by
  let _ := Fintype.ofFinite ι
  ext ω
  simp only [MvPolynomial.mem_support_iff, coeff_monomialScale, ne_eq, mul_eq_zero,
    pow_ne_zero _ hπ, false_or]

private lemma faceCone_nat_partition {ι R : Type*} [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} (hf : f ≠ 0) {τ : Set (ι → ℝ)} (hτ : IsProperFace f τ) :
    ∃ (m : ℕ) (g : Fin m → Σ n : ℕ, Fin n → ι → ℕ)
      (P : Fin m → Finset (ι → ℕ)),
      (∀ i l, (g i).2 l ∈ facetNormalsOf f τ) ∧
      (∀ i, LinearIndependent ℝ (fun l r ↦ ((g i).2 l r : ℝ))) ∧
      (((Finset.univ : Finset (Fin m)).sigma P : Finset (Σ _ : Fin m, ι → ℕ)) :
          Set (Σ _ : Fin m, ι → ℕ)).PairwiseDisjoint
        (fun x ↦ (fun z ↦ (fun r ↦ (x.2 r : ℝ)) + z) '' natCone (g x.1).2) ∧
      faceCone f τ ∩ natGrid ι =
        ⋃ x ∈ (Finset.univ : Finset (Fin m)).sigma P,
          (fun z ↦ (fun r ↦ (x.2 r : ℝ)) + z) '' natCone (g x.1).2 := by
  classical
  let Df : Finset (ι → ℕ) := facetNormalsOf f τ
  have hDf_ne : Df.Nonempty := by
    obtain ⟨u, hu⟩ := exists_facetNormal_containing_properFace hf hτ
    exact ⟨u, mem_facetNormalsOf_iff.mpr hu⟩
  let eqvDf := Df.equivFin
  let e : ℕ := Df.card
  have he_pos : 0 < e := Finset.card_pos.mpr hDf_ne
  let af : Fin e → ι → ℕ := fun i ↦ (eqvDf.symm i).1
  have haf_mem : ∀ i, af i ∈ Df := fun i ↦ (eqvDf.symm i).2
  have haf_range :
      Set.range af = {u ∈ facetNormalSet f | τ ⊆ firstMeetLocus f (fun r ↦ (u r : ℝ))} := by
    ext u
    simp only [Set.mem_range, Set.mem_ofPred_eq, ← mem_facetNormalsOf_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ haf_mem i, fun hu ↦ ⟨eqvDf ⟨u, hu⟩, by simp [af]⟩⟩
  have haf_ne : ∀ i, af i ≠ 0 := fun i h0 ↦ by
    have hprim := (mem_facetNormalsOf_iff.mp (haf_mem i)).1
    rw [mem_facetNormalSet_iff, isPrimitiveNatVec_def, h0] at hprim
    have hgcd0 : Finset.univ.gcd (0 : ι → ℕ) = 0 := Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
    exact absurd (hgcd0.symm.trans hprim.1) zero_ne_one
  obtain ⟨m, S, _, hli, _, hdisj, hcov⟩ :=
    exists_rationalSimplicialCone_partition_nat he_pos af haf_ne
  let eqvS : ∀ i : Fin m, Fin (S i).card ≃ S i := fun i ↦ (S i).equivFin.symm
  let g : Fin m → Σ n : ℕ, Fin n → ι → ℕ :=
    fun i ↦ ⟨(S i).card, fun l r ↦ af ((eqvS i l).1) r⟩
  let P : Fin m → Finset (ι → ℕ) := fun i ↦ (finite_fundamentalParallelepiped (g i).2).toFinset
  have hcone_eq : ∀ i : Fin m,
      strictPosCone (fun l r ↦ ((g i).2 l r : ℝ)) =
        strictPosCone (fun j : S i ↦ fun r ↦ (af j.1 r : ℝ)) := fun i ↦
    strictPosCone_comp_equiv (fun j : S i ↦ fun r ↦ (af j.1 r : ℝ)) (eqvS i)
  have hli_g : ∀ i : Fin m, LinearIndependent ℝ (fun l r ↦ ((g i).2 l r : ℝ)) := fun i ↦
    (hli i).comp (eqvS i) (eqvS i).injective
  have hpar : ∀ i : Fin m,
      strictPosCone (fun l r ↦ ((g i).2 l r : ℝ)) ∩ natGrid ι =
        ⋃ p ∈ P i, (fun z ↦ (fun r ↦ (p r : ℝ)) + z) '' natCone (g i).2 := fun i ↦ by
    dsimp only [natGrid]
    rw [strictPosCone_inter_nat_eq_biUnion_translate_natCone (g i).2 (hli_g i)]
    ext y
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, P]
  refine ⟨m, g, P, fun i l ↦ haf_mem _, hli_g, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ hne
    change Disjoint _ _
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and, P,
      Set.Finite.mem_toFinset] at hx₁ hx₂
    by_cases hi : x₁.1 = x₂.1
    · rcases x₁ with ⟨i₁, p₁⟩
      rcases x₂ with ⟨i₂, p₂⟩
      dsimp only at hi
      subst hi
      have hp_ne : p₁ ≠ p₂ := fun hp ↦ hne (by subst hp; rfl)
      exact pairwiseDisjoint_translate_natCone (g i₁).2 (hli_g i₁) hx₁ hx₂ hp_ne
    · rw [Set.disjoint_left]
      intro y hy₁ hy₂
      have hy1_cone : y ∈ strictPosCone (fun j : S x₁.1 ↦ fun r ↦ (af j.1 r : ℝ)) := by
        rw [← hcone_eq x₁.1]
        have hmem : y ∈ ⋃ p ∈ P x₁.1,
            (fun z ↦ (fun r ↦ (p r : ℝ)) + z) '' natCone (g x₁.1).2 :=
          Set.mem_iUnion₂.mpr ⟨x₁.2, (Set.Finite.mem_toFinset _).mpr hx₁, hy₁⟩
        rw [← hpar x₁.1] at hmem
        exact hmem.1
      have hy2_cone : y ∈ strictPosCone (fun j : S x₂.1 ↦ fun r ↦ (af j.1 r : ℝ)) := by
        rw [← hcone_eq x₂.1]
        have hmem : y ∈ ⋃ p ∈ P x₂.1,
            (fun z ↦ (fun r ↦ (p r : ℝ)) + z) '' natCone (g x₂.1).2 :=
          Set.mem_iUnion₂.mpr ⟨x₂.2, (Set.Finite.mem_toFinset _).mpr hx₂, hy₂⟩
        rw [← hpar x₂.1] at hmem
        exact hmem.1
      exact Set.disjoint_left.mp (hdisj hi) hy1_cone hy2_cone
  · rw [faceCone_eq_strictPosCone hf hτ af haf_range, hcov, Set.iUnion_inter]
    ext y
    simp only [Set.mem_iUnion, Finset.mem_sigma, Finset.mem_univ, true_and, exists_prop,
      Sigma.exists]
    constructor
    · rintro ⟨i, hy⟩
      rw [← hcone_eq i, hpar i] at hy
      rcases Set.mem_iUnion₂.mp hy with ⟨p, hp, hyp⟩
      exact ⟨i, p, hp, hyp⟩
    · rintro ⟨i, p, hp, hyp⟩
      refine ⟨i, ?_⟩
      rw [← hcone_eq i, hpar i]
      exact Set.mem_iUnion₂.mpr ⟨p, hp, hyp⟩

/-- **Repaired Corollary `main-cor`** (`arXiv:2412.08354`, Section 4.2, L862--868):
for Newton non-critical `f, g` and proper faces `τ, γ` of `Γ_f, Γ_g`,
`Z_{Δ_τ × Δ_γ}(f ⊕ g; s) = Q(q^{-s}) / ((1 - q^{-1-s}) ∏_{a ∈ 𝒟_{f,τ}, b ∈ 𝒟_{g,γ}}
(1 - q^{c_{a,b}(s)}))` for some `Q : ℚ[X]` and all `0 < s.re`.
(Repairs the printed sign `-c_{a_i,b_j}(s)` refuted in `cor_main_printed_false`.) -/
theorem igusaZetaRegion_faceCone_prod_ratPoly_div
    [MeasurableSpace K] [BorelSpace K] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : MvPolynomial ι 𝒪[K]} {g : MvPolynomial κ 𝒪[K]}
    (hf : IsNewtonNonCritical K f) (hg : IsNewtonNonCritical K g)
    {τ : Set (ι → ℝ)} {γ : Set (κ → ℝ)} (hτ : IsProperFace f τ) (hγ : IsProperFace g γ) :
    ∃ Q : ℚ[X], ∀ s : ℂ, 0 < s.re →
      igusaZetaRegion K (prodRegion (faceCone f τ) (faceCone g γ)) (thomSebastiani f g) s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) Q /
          ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
            ∏ a ∈ facetNormalsOf f τ, ∏ b ∈ facetNormalsOf g γ,
              poleFactor K f g a b s) := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hf0 : f ≠ 0 := isNewtonNonCritical_ne_zero hf
  have hg0 : g ≠ 0 := isNewtonNonCritical_ne_zero hg
  obtain ⟨mf, gf, Pf, hgf_mem, hgf_li, hdisj_f, hcov_f⟩ := faceCone_nat_partition hf0 hτ
  obtain ⟨mg, gg, Pg, hgg_mem, hgg_li, hdisj_g, hcov_g⟩ := faceCone_nat_partition hg0 hγ
  let If : Finset (Σ i : Fin mf, ι → ℕ) := Finset.univ.sigma Pf
  let Ig : Finset (Σ j : Fin mg, κ → ℕ) := Finset.univ.sigma Pg
  let partf : (Σ i : Fin mf, ι → ℕ) → Set (ι → ℝ) :=
    fun x ↦ (fun z ↦ (fun r ↦ (x.2 r : ℝ)) + z) '' natCone (gf x.1).2
  let partg : (Σ j : Fin mg, κ → ℕ) → Set (κ → ℝ) :=
    fun y ↦ (fun z ↦ (fun t ↦ (y.2 t : ℝ)) + z) '' natCone (gg y.1).2
  have hprod_cov :
      prodRegion (faceCone f τ ∩ natGrid ι) (faceCone g γ ∩ natGrid κ) =
        ⋃ p ∈ If ×ˢ Ig, prodRegion (partf p.1) (partg p.2) := by
    rw [hcov_f, hcov_g, prodRegion_iUnion_left]
    simp_rw [prodRegion_iUnion_right]
    ext z
    simp only [Set.mem_iUnion, Finset.mem_product, Prod.exists, exists_prop]
    exact ⟨fun ⟨x, hx, y, hy, hz⟩ ↦ ⟨x, y, ⟨hx, hy⟩, hz⟩,
      fun ⟨x, y, ⟨hx, hy⟩, hz⟩ ↦ ⟨x, hx, y, hy, hz⟩⟩
  have hprod_disj :
      ((If ×ˢ Ig : Finset ((Σ i : Fin mf, ι → ℕ) × (Σ j : Fin mg, κ → ℕ))) :
          Set ((Σ i : Fin mf, ι → ℕ) × (Σ j : Fin mg, κ → ℕ))).PairwiseDisjoint
        (fun p ↦ prodRegion (partf p.1) (partg p.2)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    simp only [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    change Disjoint (prodRegion (partf p₁.1) (partg p₁.2))
      (prodRegion (partf p₂.1) (partg p₂.2))
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rw [mem_prodRegion_iff] at hz₁ hz₂
    by_cases h1 : p₁.1 = p₂.1
    · have h2 : p₁.2 ≠ p₂.2 := fun h2 ↦ hne (Prod.ext h1 h2)
      exact Set.disjoint_left.mp (hdisj_g hp₁.2 hp₂.2 h2) hz₁.2 hz₂.2
    · exact Set.disjoint_left.mp (hdisj_f hp₁.1 hp₂.1 h1) hz₁.1 hz₂.1
  let S_of : (Σ i : Fin mf, ι → ℕ) × (Σ j : Fin mg, κ → ℕ) →
      Finset ((ι → ℕ) × (κ → ℕ)) :=
    fun p ↦ (Finset.univ.image (gf p.1.1).2) ×ˢ (Finset.univ.image (gg p.2.1).2)
  have hS_sub : ∀ p ∈ If ×ˢ Ig, S_of p ⊆ facetNormalsOf f τ ×ˢ facetNormalsOf g γ := by
    intro p _ uv huv
    rcases uv with ⟨u, v⟩
    rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
    rcases Finset.mem_image.mp hu with ⟨l, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨m, _, rfl⟩
    exact Finset.mem_product.mpr ⟨hgf_mem p.1.1 l, hgg_mem p.2.1 m⟩
  have hpiece : ∀ p ∈ If ×ˢ Ig,
      ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
        igusaZetaRegion K (prodRegion (partf p.1) (partg p.2)) (thomSebastiani f g) s =
          Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
            ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
              ∏ uv ∈ S_of p, poleFactor K f g uv.1 uv.2 s) := by
    intro p _
    let f' := monomialScale π p.1.2 f
    let g' := monomialScale π p.2.2 g
    have hsf : f'.support = f.support := support_monomialScale_eq hπ.ne_zero p.1.2 f
    have hsg : g'.support = g.support := support_monomialScale_eq hπ.ne_zero p.2.2 g
    have hf' : IsNewtonNonCritical K f' := isNewtonNonCritical_monomialScale hπ.ne_zero p.1.2 hf
    have hg' : IsNewtonNonCritical K g' := isNewtonNonCritical_monomialScale hπ.ne_zero p.2.2 hg
    have hτ' : IsProperFace f' τ := (isProperFace_iff_of_support_eq hsf τ).mpr hτ
    have hγ' : IsProperFace g' γ := (isProperFace_iff_of_support_eq hsg γ).mpr hγ
    have ha_mem' : ∀ l, (gf p.1.1).2 l ∈ facetNormalsOf f' τ := fun l ↦ by
      rw [mem_facetNormalsOf_iff, facetNormalSet_eq_of_support_eq hsf,
        firstMeetLocus_eq_of_support_eq hsf, ← mem_facetNormalsOf_iff]
      exact hgf_mem p.1.1 l
    have hb_mem' : ∀ m, (gg p.2.1).2 m ∈ facetNormalsOf g' γ := fun m ↦ by
      rw [mem_facetNormalsOf_iff, facetNormalSet_eq_of_support_eq hsg,
        firstMeetLocus_eq_of_support_eq hsg, ← mem_facetNormalsOf_iff]
      exact hgg_mem p.2.1 m
    obtain ⟨P₀, hP₀⟩ := important_lemma hf' hg' hτ' hγ' (gf p.1.1).2 (gg p.2.1).2
      ha_mem' hb_mem' (hgf_li p.1.1) (hgg_li p.2.1)
    refine ⟨Polynomial.C (((Nat.card 𝓀[K] : ℚ)⁻¹) ^ (vecWeight p.1.2 + vecWeight p.2.2)) * P₀,
      fun s hs ↦ ?_⟩
    have htr := igusaZetaRegion_prodRegion_translate_nat hπ p.1.2 p.2.2
      (natCone_subset_nonnegOrthant (gf p.1.1).2)
      (natCone_subset_nonnegOrthant (gg p.2.1).2) f g hs
    have hinj_a : Function.Injective (gf p.1.1).2 := fun l₁ l₂ heq ↦
      (hgf_li p.1.1).injective (funext fun r ↦ by rw [heq])
    have hinj_b : Function.Injective (gg p.2.1).2 := fun m₁ m₂ heq ↦
      (hgg_li p.2.1).injective (funext fun t ↦ by rw [heq])
    have hprod_eq :
        (∏ l, ∏ m, poleFactor K f' g' ((gf p.1.1).2 l) ((gg p.2.1).2 m) s) =
          ∏ uv ∈ S_of p, poleFactor K f g uv.1 uv.2 s := by
      calc (∏ l, ∏ m, poleFactor K f' g' ((gf p.1.1).2 l) ((gg p.2.1).2 m) s)
          = ∏ l, ∏ m, poleFactor K f g ((gf p.1.1).2 l) ((gg p.2.1).2 m) s := by
              refine Finset.prod_congr rfl fun l _ ↦ Finset.prod_congr rfl fun m _ ↦ ?_
              simp only [poleFactor_def, qPowPoleExponent_def, poleExponent_def,
                supportMinNat_eq_of_support_eq hsf, supportMinNat_eq_of_support_eq hsg]
        _ = ∏ a ∈ Finset.univ.image (gf p.1.1).2,
              ∏ b ∈ Finset.univ.image (gg p.2.1).2, poleFactor K f g a b s := by
              symm
              rw [Finset.prod_image (fun x _ y _ h ↦ hinj_a h)]
              refine Finset.prod_congr rfl fun l _ ↦ ?_
              exact Finset.prod_image (fun x _ y _ h ↦ hinj_b h)
        _ = ∏ uv ∈ S_of p, poleFactor K f g uv.1 uv.2 s := by
              symm
              dsimp only [S_of]
              rw [Finset.prod_product]
    have hc0 : (Nat.card 𝓀[K] : ℂ) ^ (-((vecWeight p.1.2 + vecWeight p.2.2 : ℕ) : ℂ)) =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s))
          (Polynomial.C (((Nat.card 𝓀[K] : ℚ)⁻¹) ^ (vecWeight p.1.2 + vecWeight p.2.2))) := by
      simpa using cpow_neg_mul_sub_natCast (K := K) 0 (vecWeight p.1.2 + vecWeight p.2.2) s
    change igusaZetaRegion K (prodRegion (partf p.1) (partg p.2)) (thomSebastiani f g) s = _
    rw [show partf p.1 =
        (fun z ↦ (fun r ↦ (p.1.2 r : ℝ)) + z) '' natCone (gf p.1.1).2 from rfl,
      show partg p.2 =
        (fun z ↦ (fun t ↦ (p.2.2 t : ℝ)) + z) '' natCone (gg p.2.1).2 from rfl,
      htr, show monomialScale π p.1.2 f = f' from rfl,
      show monomialScale π p.2.2 g = g' from rfl, hP₀ s hs, hprod_eq, hc0,
      mul_div_assoc', ← map_mul]
  obtain ⟨Q, hQ⟩ := poleFactorProd_ratPoly_sum f g id (If ×ˢ Ig) S_of
    (facetNormalsOf f τ ×ˢ facetNormalsOf g γ) hS_sub
    (fun p s ↦ igusaZetaRegion K (prodRegion (partf p.1) (partg p.2)) (thomSebastiani f g) s)
    hpiece
  refine ⟨Q, fun s hs ↦ ?_⟩
  have hreg_eq : igusaZetaRegion K (prodRegion (faceCone f τ) (faceCone g γ))
      (thomSebastiani f g) s =
      igusaZetaRegion K (prodRegion (faceCone f τ ∩ natGrid ι) (faceCone g γ ∩ natGrid κ))
        (thomSebastiani f g) s := by
    rw [igusaZetaRegion_def, igusaZetaRegion_def, valuationRegion_prodRegion_inter_natGrid]
  rw [hreg_eq, hprod_cov, igusaZetaRegion_biUnion_finset (If ×ˢ Ig) hprod_disj _ hs, hQ s hs]
  simp only [id_eq, Finset.prod_product]

end RepairedMainCor

/-! ### Part 2: Axis Face-Cone Integrals and Main Theorem (`maintheorem`) -/

section MainTheoremProof

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma mem_valuationSphere_zero_iff {x : K} :
    x ∈ TauCeti.valuationSphere K 0 ↔
      ∃ y : 𝒪[K], (y : K) = x ∧ IsLocalRing.residue 𝒪[K] y ≠ 0 := by
  rw [TauCeti.mem_valuationSphere_iff, WithZero.exp_zero]
  constructor
  · intro hx
    let y : 𝒪[K] := ⟨x, (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one x).mpr (by
      rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp
        (TauCeti.mem_valuationSphere_iff.mpr hx), neg_zero, zpow_zero])⟩
    exact ⟨y, rfl, fun h0 ↦ (IsLocalRing.notMem_maximalIdeal.mpr
      (TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one.mpr hx))
      ((IsLocalRing.residue_eq_zero_iff y).mp h0)⟩
  · rintro ⟨y, rfl, hy⟩
    exact TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one.mp
      (IsLocalRing.notMem_maximalIdeal.mp fun hm ↦ hy ((IsLocalRing.residue_eq_zero_iff y).mpr hm))

private lemma exists_valuationSphere_nat {x : K}
    (hx : x ∈ (𝒪[K] : Set K)) (hx0 : x ≠ 0) :
    ∃ k : ℕ, x ∈ TauCeti.valuationSphere K (k : ℤ) := by
  let u := Units.mk0 x hx0
  have hnn : 0 ≤ (TauCeti.normalizedValuation K u).toAdd :=
    (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg u).mp (by simpa [u] using hx)
  refine ⟨(TauCeti.normalizedValuation K u).toAdd.toNat, ?_⟩
  rw [TauCeti.mem_valuationSphere_iff, show TauCeti.normalizedValuationWithZero K x =
      ((TauCeti.normalizedValuation K u : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
    from by simpa [u] using TauCeti.normalizedValuationWithZero_coe u,
    WithZero.exp_eq_coe_ofAdd, Int.toNat_of_nonneg hnn, ofAdd_toAdd]

private lemma biUnion_faceCone_eq_sdiff_zero {ι R : Type*} [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} (hf : f ≠ 0) :
    (⋃ τ ∈ (finite_properFaces f).toFinset, faceCone f τ) = nonnegOrthant ι \ {(0 : ι → ℝ)} := by
  ext a
  simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_sdiff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨τ, hτ, ha⟩
    have ha_nn : a ∈ nonnegOrthant ι := (mem_faceCone_iff.mp ha).1
    have ha0 : a ≠ 0 := fun h0 ↦ zero_notMem_faceCone_of_isProperFace hf hτ (h0 ▸ ha)
    exact ⟨ha_nn, ha0⟩
  · rintro ⟨ha_nn, ha0⟩
    have hmem : a ∈ nonnegOrthant ι := ha_nn
    rw [nonnegOrthant_eq_zero_union_biUnion_faceCone hf, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_iUnion₂] at hmem
    exact hmem.resolve_left ha0

private lemma igusaZetaRegion_zero_left_properFaces_ratPoly_div
    [MeasurableSpace K] [BorelSpace K] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : MvPolynomial ι 𝒪[K]} {g : MvPolynomial κ 𝒪[K]}
    (hf : IsNewtonNonCritical K f) (hg : IsNewtonNonCritical K g) :
    ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
      igusaZetaRegion K
          (prodRegion {(0 : ι → ℝ)} (⋃ γ ∈ (finite_properFaces g).toFinset, faceCone g γ))
          (thomSebastiani f g) s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
          (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) := by
  classical
  have hg0 : g ≠ 0 := isNewtonNonCritical_ne_zero hg
  let ConeU_g : Set (κ → ℝ) := ⋃ γ ∈ (finite_properFaces g).toFinset, faceCone g γ
  have hCone_eq : ConeU_g = nonnegOrthant κ \ {(0 : κ → ℝ)} :=
    biUnion_faceCone_eq_sdiff_zero hg0
  let Dbar₀₁ : Set (ι ⊕ κ → 𝓀[K]) :=
    {Pbar | (∀ i, Pbar (Sum.inl i) ≠ 0) ∧ ∃ j, Pbar (Sum.inr j) = 0}
  have hae : valuationRegion K (prodRegion {(0 : ι → ℝ)} ConeU_g) =ᵐ[localSpaceHaar K (ι ⊕ κ)]
      preimageResidue K Dbar₀₁ := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, ?_⟩
    · refine measure_mono_null (fun z hz ↦ ?_) measure_empty
      exfalso
      apply hz.2
      obtain ⟨k, hk_prod, hzk⟩ := (mem_valuationRegion_iff K).mp hz.1
      obtain ⟨hk_inl, hk_inr⟩ := mem_prodRegion_iff.mp hk_prod
      have hzbox := TauCeti.mem_integerBox.mp (valuationRegion_subset_integerBox _ hz.1)
      let y : ι ⊕ κ → 𝒪[K] := fun u ↦ ⟨z u, hzbox u⟩
      refine (mem_preimageResidue_iff).mpr ⟨y, rfl, ?_⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · have h0 : k (Sum.inl i) = 0 := by
          simpa using congr_fun (Set.mem_singleton_iff.mp hk_inl) i
        have hsp0 : z (Sum.inl i) ∈ TauCeti.valuationSphere K 0 := by
          simpa [h0] using hzk (Sum.inl i)
        obtain ⟨y₀, hy₀_coe, hy₀_res⟩ := mem_valuationSphere_zero_iff.mp hsp0
        have hy_eq : y₀ = y (Sum.inl i) := Subtype.ext hy₀_coe
        dsimp only
        exact hy_eq ▸ hy₀_res
      · rw [hCone_eq, Set.mem_sdiff, Set.mem_singleton_iff] at hk_inr
        have hne0 : ∃ j : κ, k (Sum.inr j) ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hk_inr.2
          funext j
          simp [Function.comp_apply, hall j]
        obtain ⟨j₀, hj₀⟩ := hne0
        refine ⟨j₀, ?_⟩
        by_contra hres
        have hsp0 : z (Sum.inr j₀) ∈ TauCeti.valuationSphere K 0 :=
          mem_valuationSphere_zero_iff.mpr ⟨y (Sum.inr j₀), rfl, hres⟩
        have hsp_k := hzk (Sum.inr j₀)
        rw [TauCeti.mem_valuationSphere_iff] at hsp0 hsp_k
        have h0 : (k (Sum.inr j₀) : ℤ) = 0 := WithZero.exp_injective (hsp_k.symm.trans hsp0)
        exact hj₀ (Int.ofNat.inj h0)
    · have hsub : preimageResidue K Dbar₀₁ \ valuationRegion K (prodRegion {(0 : ι → ℝ)} ConeU_g) ⊆
          ⋃ u : ι ⊕ κ, TauCeti.integerBox K (ι ⊕ κ) ∩ {z | z u = 0} := by
        intro z ⟨hz_pre, hz_nmem⟩
        have hzbox : z ∈ TauCeti.integerBox K (ι ⊕ κ) :=
          preimageResidue_subset_integerBox Dbar₀₁ hz_pre
        by_contra hnone
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, not_exists,
          not_and] at hnone
        obtain ⟨y, rfl, hy_inl, j₀, hj₀⟩ := (mem_preimageResidue_iff).mp hz_pre
        have hkz_inr : ∀ j : κ, ∃ k : ℕ, (y (Sum.inr j) : K) ∈
            TauCeti.valuationSphere K (k : ℤ) := fun j ↦
          exists_valuationSphere_nat (y (Sum.inr j)).2 (hnone (Sum.inr j) hzbox)
        choose k_inr hk_inr using hkz_inr
        let k : ι ⊕ κ → ℕ := Sum.elim (fun _ ↦ 0) k_inr
        have hk0_j₀ : k_inr j₀ ≠ 0 := by
          intro h0
          have hsp0 : (y (Sum.inr j₀) : K) ∈ TauCeti.valuationSphere K 0 := by
            simpa [h0] using hk_inr j₀
          obtain ⟨y₀, hy₀_coe, hy₀_res⟩ := mem_valuationSphere_zero_iff.mp hsp0
          have hy_eq : y₀ = y (Sum.inr j₀) := Subtype.ext hy₀_coe
          exact hy₀_res (hy_eq ▸ hj₀)
        have hkin_cone : (fun j ↦ (k (Sum.inr j) : ℝ)) ∈ ConeU_g := by
          rw [hCone_eq, Set.mem_sdiff, Set.mem_singleton_iff]
          refine ⟨mem_nonnegOrthant_iff.mpr fun _ ↦ Nat.cast_nonneg _, fun h0 ↦ ?_⟩
          have hj := congr_fun h0 j₀
          simp only [k, Sum.elim_inr, Pi.zero_apply, Nat.cast_eq_zero] at hj
          exact hk0_j₀ hj
        apply hz_nmem
        refine (mem_valuationRegion_iff K).mpr
          ⟨k, mem_prodRegion_iff.mpr ⟨Set.mem_singleton_iff.mpr (funext fun i ↦ by simp [k]),
            hkin_cone⟩, fun u ↦ ?_⟩
        · cases u with
          | inl i =>
            simpa [k] using mem_valuationSphere_zero_iff.mpr ⟨y (Sum.inl i), rfl, hy_inl i⟩
          | inr j => simpa [k] using hk_inr j
      have hhaar : (localSpaceHaar K (ι ⊕ κ)).IsAddHaarMeasure :=
        isAddHaarMeasure_localSpaceHaar (ι ⊕ κ)
      exact measure_mono_null hsub (measure_iUnion_null fun u ↦
        MeasureTheory.Measure.measure_integerBox_inter_coord_eq_zero (localSpaceHaar K (ι ⊕ κ))
          (by rw [localSpaceHaar_integerBox]; exact ENNReal.one_ne_top) u)
  obtain ⟨P, hP⟩ := igusaZetaSet_preimageResidue_eq_ratPoly_div Dbar₀₁ (thomSebastiani f g)
    fun P hP hs ↦ by
      rw [mem_preimageResidueInt_iff] at hP
      have hsplit : P = Sum.elim (P ∘ Sum.inl) (P ∘ Sum.inr) :=
        funext fun u ↦ by cases u <;> rfl
      have hcrit := (isSingularPoint_def _ _).mp hs |>.2
      rw [hsplit, isCriticalPoint_thomSebastiani_iff] at hcrit
      exact not_isCriticalPoint_on_units hf
        (mem_preimageResidueInt_iff.mpr hP.1) hcrit.1
  refine ⟨P, fun s hs ↦ ?_⟩
  rw [igusaZetaRegion_def, igusaZetaSet_def, MeasureTheory.setIntegral_congr_set hae,
    ← igusaZetaSet_def, hP s hs]

/-- **Theorem `maintheorem`** (`arXiv:2412.08354`, Main Theorem / Section 4.2, L95--101,
L674--680, L891--903): for Newton non-critical polynomials `f ∈ 𝒪[K][x]` and `g ∈ 𝒪[K][y]`,
`Z(f ⊕ g; s) = P(q^{-s}) / ((1 - q^{-1-s}) ∏_{a ∈ 𝒟_f} ∏_{b ∈ 𝒟_g} (1 - q^{c_{a,b}(s)}))`
for some `P : ℚ[X]` and all `0 < s.re`. -/
theorem igusaZeta_thomSebastiani_eq_ratPoly_div
    [MeasurableSpace K] [BorelSpace K] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : MvPolynomial ι 𝒪[K]} {g : MvPolynomial κ 𝒪[K]}
    (hf : IsNewtonNonCritical K f) (hg : IsNewtonNonCritical K g) :
    ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
      igusaZeta K (thomSebastiani f g) s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
          ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
            ∏ a ∈ (facetNormalSet_finite f).toFinset,
              ∏ b ∈ (facetNormalSet_finite g).toFinset, poleFactor K f g a b s) := by
  classical
  have hf0 : f ≠ 0 := isNewtonNonCritical_ne_zero hf
  have hg0 : g ≠ 0 := isNewtonNonCritical_ne_zero hg
  let Ff : Finset (Set (ι → ℝ)) := (finite_properFaces f).toFinset
  let Fg : Finset (Set (κ → ℝ)) := (finite_properFaces g).toFinset
  let ConeU_f : Set (ι → ℝ) := ⋃ τ ∈ Ff, faceCone f τ
  let ConeU_g : Set (κ → ℝ) := ⋃ γ ∈ Fg, faceCone g γ
  have hCone_f : nonnegOrthant ι = {(0 : ι → ℝ)} ∪ ConeU_f := by
    rw [nonnegOrthant_eq_zero_union_biUnion_faceCone hf0]
    congr 1
    ext x
    simp [ConeU_f, Ff]
  have hCone_g : nonnegOrthant κ = {(0 : κ → ℝ)} ∪ ConeU_g := by
    rw [nonnegOrthant_eq_zero_union_biUnion_faceCone hg0]
    congr 1
    ext y
    simp [ConeU_g, Fg]
  have hdisj_f0 : Disjoint {(0 : ι → ℝ)} ConeU_f := by
    rw [Set.disjoint_left]
    intro x hx0 hxU
    rw [Set.mem_singleton_iff] at hx0
    subst hx0
    rcases Set.mem_iUnion₂.mp hxU with ⟨τ, hτ, hmem⟩
    exact zero_notMem_faceCone_of_isProperFace hf0 ((finite_properFaces f).mem_toFinset.mp hτ) hmem
  have hdisj_g0 : Disjoint {(0 : κ → ℝ)} ConeU_g := by
    rw [Set.disjoint_left]
    intro y hy0 hyU
    rw [Set.mem_singleton_iff] at hy0
    subst hy0
    rcases Set.mem_iUnion₂.mp hyU with ⟨γ, hγ, hmem⟩
    exact zero_notMem_faceCone_of_isProperFace hg0 ((finite_properFaces g).mem_toFinset.mp hγ) hmem
  let A00 := prodRegion {(0 : ι → ℝ)} {(0 : κ → ℝ)}
  let A01 := prodRegion {(0 : ι → ℝ)} ConeU_g
  let A10 := prodRegion ConeU_f {(0 : κ → ℝ)}
  let A11 := prodRegion ConeU_f ConeU_g
  have horth : nonnegOrthant (ι ⊕ κ) = (A00 ∪ A01) ∪ (A10 ∪ A11) := by
    have hprod_nn : nonnegOrthant (ι ⊕ κ) = prodRegion (nonnegOrthant ι) (nonnegOrthant κ) := by
      ext z
      simp only [mem_nonnegOrthant_iff, mem_prodRegion_iff, Function.comp_apply, Sum.forall]
    rw [hprod_nn, hCone_f, hCone_g, prodRegion_left_union, prodRegion_right_union,
      prodRegion_right_union]
  have hdisj_LR : Disjoint (A00 ∪ A01) (A10 ∪ A11) := by
    rw [Set.disjoint_left]
    intro z hzL hzR
    have hzl : (z ∘ Sum.inl) = 0 := by
      rcases hzL with h | h <;> exact Set.mem_singleton_iff.mp (mem_prodRegion_iff.mp h).1
    have hzr : (z ∘ Sum.inl) ∈ ConeU_f := by
      rcases hzR with h | h <;> exact (mem_prodRegion_iff.mp h).1
    exact Set.disjoint_left.mp hdisj_f0 (Set.mem_singleton_iff.mpr hzl) hzr
  have hdisj_0 : Disjoint A00 A01 := disjoint_prodRegion_right _ hdisj_g0
  have hdisj_1 : Disjoint A10 A11 := disjoint_prodRegion_right _ hdisj_g0
  obtain ⟨P00, hP00⟩ := igusaZetaRegion_singleton_zero_thomSebastiani_ratPoly_div f g
    (Or.inl fun P hP ↦ not_isCriticalPoint_on_units hf hP)
  obtain ⟨P01, hP01⟩ := igusaZetaRegion_zero_left_properFaces_ratPoly_div hf hg
  obtain ⟨P10, hP10⟩ := igusaZetaRegion_zero_left_properFaces_ratPoly_div hg hf
  have hA11_cov : A11 = ⋃ p ∈ Ff ×ˢ Fg, prodRegion (faceCone f p.1) (faceCone g p.2) := by
    change prodRegion ConeU_f ConeU_g = _
    dsimp only [ConeU_f, ConeU_g]
    rw [prodRegion_iUnion_left]
    simp_rw [prodRegion_iUnion_right]
    ext z
    simp only [Set.mem_iUnion, Finset.mem_product, Prod.exists, exists_prop]
    exact ⟨fun ⟨τ, hτ, γ, hγ, hz⟩ ↦ ⟨τ, γ, ⟨hτ, hγ⟩, hz⟩,
      fun ⟨τ, γ, ⟨hτ, hγ⟩, hz⟩ ↦ ⟨τ, hτ, γ, hγ, hz⟩⟩
  have hA11_disj :
      ((Ff ×ˢ Fg : Finset (Set (ι → ℝ) × Set (κ → ℝ))) :
          Set (Set (ι → ℝ) × Set (κ → ℝ))).PairwiseDisjoint
        (fun p ↦ prodRegion (faceCone f p.1) (faceCone g p.2)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    simp only [Finset.mem_coe, Finset.mem_product, Ff, Fg, Set.Finite.mem_toFinset] at hp₁ hp₂
    change Disjoint (prodRegion (faceCone f p₁.1) (faceCone g p₁.2))
      (prodRegion (faceCone f p₂.1) (faceCone g p₂.2))
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rw [mem_prodRegion_iff] at hz₁ hz₂
    by_cases h1 : p₁.1 = p₂.1
    · have h2 : p₁.2 ≠ p₂.2 := fun h2 ↦ hne (Prod.ext h1 h2)
      have hdisj : Disjoint (faceCone g (⟨p₁.2, hp₁.2⟩ : {γ // IsProperFace g γ}).1)
          (faceCone g (⟨p₂.2, hp₂.2⟩ : {γ // IsProperFace g γ}).1) :=
        pairwise_disjoint_faceCone g fun h ↦ h2 (congrArg Subtype.val h)
      exact Set.disjoint_left.mp hdisj hz₁.2 hz₂.2
    · have hdisj : Disjoint (faceCone f (⟨p₁.1, hp₁.1⟩ : {τ // IsProperFace f τ}).1)
          (faceCone f (⟨p₂.1, hp₂.1⟩ : {τ // IsProperFace f τ}).1) :=
        pairwise_disjoint_faceCone f fun h ↦ h1 (congrArg Subtype.val h)
      exact Set.disjoint_left.mp hdisj hz₁.1 hz₂.1
  let DfAll : Finset (ι → ℕ) := (facetNormalSet_finite f).toFinset
  let DgAll : Finset (κ → ℕ) := (facetNormalSet_finite g).toFinset
  let S_face : Set (ι → ℝ) × Set (κ → ℝ) → Finset ((ι → ℕ) × (κ → ℕ)) :=
    fun p ↦ facetNormalsOf f p.1 ×ˢ facetNormalsOf g p.2
  have hS_sub : ∀ p ∈ Ff ×ˢ Fg, S_face p ⊆ DfAll ×ˢ DgAll := fun p _ uv huv ↦ by
    rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
    rw [mem_facetNormalsOf_iff] at hu hv
    exact Finset.mem_product.mpr ⟨(facetNormalSet_finite f).mem_toFinset.mpr hu.1,
      (facetNormalSet_finite g).mem_toFinset.mpr hv.1⟩
  have hface_piece : ∀ p ∈ Ff ×ˢ Fg,
      ∃ Q : ℚ[X], ∀ s : ℂ, 0 < s.re →
        igusaZetaRegion K (prodRegion (faceCone f p.1) (faceCone g p.2))
            (thomSebastiani f g) s =
          Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) Q /
            ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
              ∏ uv ∈ S_face p, poleFactor K f g uv.1 uv.2 s) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    obtain ⟨Q, hQ⟩ := igusaZetaRegion_faceCone_prod_ratPoly_div hf hg
      ((finite_properFaces f).mem_toFinset.mp hp1)
      ((finite_properFaces g).mem_toFinset.mp hp2)
    refine ⟨Q, fun s hs ↦ ?_⟩
    rw [hQ s hs]
    congr 2
    dsimp only [S_face]
    rw [Finset.prod_product]
  obtain ⟨P11, hP11⟩ := poleFactorProd_ratPoly_sum f g id (Ff ×ˢ Fg) S_face (DfAll ×ˢ DgAll)
    hS_sub (fun p s ↦ igusaZetaRegion K (prodRegion (faceCone f p.1) (faceCone g p.2))
      (thomSebastiani f g) s) hface_piece
  obtain ⟨P, hP⟩ := poleFactorProd_ratPoly_add f g id (Finset.empty_subset (DfAll ×ˢ DgAll))
    le_rfl (P00 + P01 + P10) P11
  refine ⟨P, fun s hs ↦ ?_⟩
  have h10 : igusaZetaRegion K A10 (thomSebastiani f g) s =
      Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P10 /
        (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) := by
    dsimp only [A10]
    rw [igusaZetaRegion_prodRegion_thomSebastiani_symm]
    exact hP10 s hs
  have h11 : igusaZetaRegion K A11 (thomSebastiani f g) s =
      Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P11 /
        ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
          ∏ uv ∈ DfAll ×ˢ DgAll, poleFactor K f g uv.1 uv.2 s) := by
    rw [hA11_cov, igusaZetaRegion_biUnion_finset (Ff ×ˢ Fg) hA11_disj _ hs, hP11 s hs]
    rfl
  rw [← igusaZetaRegion_nonnegOrthant_eq_igusaZeta, horth,
    igusaZetaRegion_union_disjoint hdisj_LR _ hs,
    igusaZetaRegion_union_disjoint hdisj_0 _ hs,
    igusaZetaRegion_union_disjoint hdisj_1 _ hs,
    hP00 s hs, hP01 s hs, h10, h11]
  have hcomb :
      Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P00 / (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) +
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P01 / (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) +
        (Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P10 /
          (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) +
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P11 /
          ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
            ∏ uv ∈ DfAll ×ˢ DgAll, poleFactor K f g uv.1 uv.2 s)) =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) (P00 + P01 + P10) /
          ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
            ∏ uv ∈ (∅ : Finset ((ι → ℕ) × (κ → ℕ))), poleFactor K f g uv.1 uv.2 s) +
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P11 /
          ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) *
            ∏ uv ∈ DfAll ×ˢ DgAll, poleFactor K f g uv.1 uv.2 s) := by
    simp only [Finset.prod_empty, mul_one, map_add, add_div, add_assoc]
  have hPs := hP s hs
  simp only [id_eq] at hPs
  rw [hcomb, hPs]
  simp only [Finset.prod_product]
  rfl

end MainTheoremProof

/-! ### Part 3: Joint Non-Vacuity Witnesses on `ℚ_[5]` -/

section NonVacuityWitness

private lemma support_X0_pow_add_X1_pow {R : Type*} [CommRing R] [Nontrivial R]
    {a b : ℕ} (ha : 0 < a) :
    (MvPolynomial.X (0 : Fin 2) ^ a + MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) R).support =
      {Finsupp.single (0 : Fin 2) a, Finsupp.single (1 : Fin 2) b} := by
  classical
  have hne : Finsupp.single (0 : Fin 2) a ≠ Finsupp.single (1 : Fin 2) b := fun h ↦ by
    have h0 := DFunLike.congr_fun h 0
    simp at h0
    omega
  ext ω
  simp only [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases h0 : Finsupp.single (0 : Fin 2) a = ω
  · subst h0
    have h1 : Finsupp.single (1 : Fin 2) b ≠ Finsupp.single (0 : Fin 2) a := hne.symm
    simp [h1]
  · by_cases h1 : Finsupp.single (1 : Fin 2) b = ω
    · subst h1
      simp [h0]
    · simp [h0, h1, Ne.symm h0, Ne.symm h1]

private lemma facePoly_X0_pow_add_X1_pow {R : Type*} [CommRing R]
    {a b : ℕ} (ha : 0 < a) (τ : Set (Fin 2 → ℝ))
    [Decidable (MvPolynomial.exponentCast (Finsupp.single (0 : Fin 2) a) ∈ τ)]
    [Decidable (MvPolynomial.exponentCast (Finsupp.single (1 : Fin 2) b) ∈ τ)] :
    facePoly (MvPolynomial.X (0 : Fin 2) ^ a + MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) R) τ =
      (if MvPolynomial.exponentCast (Finsupp.single (0 : Fin 2) a) ∈ τ then
        MvPolynomial.X (0 : Fin 2) ^ a else 0) +
      (if MvPolynomial.exponentCast (Finsupp.single (1 : Fin 2) b) ∈ τ then
        MvPolynomial.X (1 : Fin 2) ^ b else 0) := by
  classical
  have hne : Finsupp.single (0 : Fin 2) a ≠ Finsupp.single (1 : Fin 2) b := fun h ↦ by
    have h0 := DFunLike.congr_fun h 0
    simp at h0
    omega
  ext ω
  rw [coeff_facePoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  simp only [apply_ite (fun p : MvPolynomial (Fin 2) R ↦ p.coeff ω), AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases h0 : Finsupp.single (0 : Fin 2) a = ω
  · subst h0
    by_cases hτ : MvPolynomial.exponentCast (Finsupp.single (0 : Fin 2) a) ∈ τ
    · simp [hτ, hne.symm]
    · simp [hτ, hne.symm]
  · by_cases h1 : Finsupp.single (1 : Fin 2) b = ω
    · subst h1
      by_cases hτ : MvPolynomial.exponentCast (Finsupp.single (1 : Fin 2) b) ∈ τ
      · simp [hτ, h0]
      · simp [hτ, h0]
    · by_cases hτ : MvPolynomial.exponentCast ω ∈ τ
      · simp [hτ, h0, h1]
      · simp [hτ, h0, h1]

private lemma isNewtonNonCritical_X0_pow_add_X1_pow (p a b : ℕ) [Fact p.Prime]
    (ha : 0 < a) (hb : 0 < b) :
    IsNewtonNonCritical ℚ_[p]
      (MvPolynomial.X (0 : Fin 2) ^ a + MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) 𝒪[ℚ_[p]]) := by
  classical
  let f : MvPolynomial (Fin 2) 𝒪[ℚ_[p]] := MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b
  have hsupp : f.support = {Finsupp.single 0 a, Finsupp.single 1 b} :=
    support_X0_pow_add_X1_pow ha
  have hf0 : f ≠ 0 := fun h0 ↦ by
    have : Finsupp.single (0 : Fin 2) a ∈ f.support := by rw [hsupp]; simp
    rw [h0, MvPolynomial.support_zero] at this
    exact Finset.notMem_empty _ this
  rw [isNewtonNonCritical_def]
  intro τ hτ x hcrit
  have hmem_one : MvPolynomial.exponentCast (Finsupp.single (0 : Fin 2) a) ∈ τ ∨
      MvPolynomial.exponentCast (Finsupp.single (1 : Fin 2) b) ∈ τ := by
    rcases (isFace_def f τ).mp hτ with hprop | rfl
    · obtain ⟨w, hw, _, rfl⟩ := (isProperFace_iff_exists_firstMeetLocus hf0).mp hprop
      have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf0
      obtain ⟨ω, hω, hωm⟩ :=
        Finset.exists_mem_eq_inf' hne (fun ω ↦ dotProduct w (MvPolynomial.exponentCast ω))
      have hωτ : MvPolynomial.exponentCast ω ∈ firstMeetLocus f w :=
        mem_firstMeetLocus_iff.mpr
          ⟨exponentCast_mem_newtonPolyhedron hω, by rw [supportMin_eq_inf' hne hw, hωm]⟩
      rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hω
      rcases hω with rfl | rfl
      · exact Or.inl hωτ
      · exact Or.inr hωτ
    · exact Or.inl (exponentCast_mem_newtonPolyhedron (by rw [hsupp]; simp))
  have hfp := facePoly_X0_pow_add_X1_pow (R := 𝒪[ℚ_[p]]) (b := b) ha τ
  rcases hmem_one with hm0 | hm1
  · have hi0 := (isCriticalPoint_def _ _).mp hcrit 0
    have hpd : MvPolynomial.pderiv (0 : Fin 2)
        ((facePoly f τ).map (algebraMap 𝒪[ℚ_[p]] ℚ_[p])) =
        (a : MvPolynomial (Fin 2) ℚ_[p]) * MvPolynomial.X 0 ^ (a - 1) := by
      rw [show facePoly f τ = _ from hfp]
      simp only [hm0, ↓reduceIte]
      rw [map_add]
      have h0 : MvPolynomial.pderiv (0 : Fin 2)
          ((MvPolynomial.X (0 : Fin 2) ^ a : MvPolynomial (Fin 2) 𝒪[ℚ_[p]]).map
            (algebraMap 𝒪[ℚ_[p]] ℚ_[p])) =
          (a : MvPolynomial (Fin 2) ℚ_[p]) * MvPolynomial.X 0 ^ (a - 1) := by
        rw [map_pow, MvPolynomial.map_X, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
          mul_one]
      have h1 : MvPolynomial.pderiv (0 : Fin 2)
          (((if MvPolynomial.exponentCast (Finsupp.single (1 : Fin 2) b) ∈ τ then
              MvPolynomial.X (1 : Fin 2) ^ b else 0 : MvPolynomial (Fin 2) 𝒪[ℚ_[p]]).map
            (algebraMap 𝒪[ℚ_[p]] ℚ_[p]))) = 0 := by
        split_ifs
        · rw [map_pow, MvPolynomial.map_X, MvPolynomial.pderiv_pow,
            MvPolynomial.pderiv_X_of_ne (by decide), mul_zero]
        · simp
      rw [map_add, h0, h1, add_zero]
    rw [hpd, map_mul, map_natCast, map_pow, MvPolynomial.aeval_X] at hi0
    exact mul_ne_zero (Nat.cast_ne_zero.mpr ha.ne') (pow_ne_zero _ (Units.ne_zero _)) hi0
  · have hi1 := (isCriticalPoint_def _ _).mp hcrit 1
    have hpd : MvPolynomial.pderiv (1 : Fin 2)
        ((facePoly f τ).map (algebraMap 𝒪[ℚ_[p]] ℚ_[p])) =
        (b : MvPolynomial (Fin 2) ℚ_[p]) * MvPolynomial.X 1 ^ (b - 1) := by
      rw [show facePoly f τ = _ from hfp]
      simp only [hm1, ↓reduceIte]
      rw [map_add]
      have h0 : MvPolynomial.pderiv (1 : Fin 2)
          (((if MvPolynomial.exponentCast (Finsupp.single (0 : Fin 2) a) ∈ τ then
              MvPolynomial.X (0 : Fin 2) ^ a else 0 : MvPolynomial (Fin 2) 𝒪[ℚ_[p]]).map
            (algebraMap 𝒪[ℚ_[p]] ℚ_[p]))) = 0 := by
        split_ifs
        · rw [map_pow, MvPolynomial.map_X, MvPolynomial.pderiv_pow,
            MvPolynomial.pderiv_X_of_ne (by decide), mul_zero]
        · simp
      have h1 : MvPolynomial.pderiv (1 : Fin 2)
          ((MvPolynomial.X (1 : Fin 2) ^ b : MvPolynomial (Fin 2) 𝒪[ℚ_[p]]).map
            (algebraMap 𝒪[ℚ_[p]] ℚ_[p])) =
          (b : MvPolynomial (Fin 2) ℚ_[p]) * MvPolynomial.X 1 ^ (b - 1) := by
        rw [map_pow, MvPolynomial.map_X, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
          mul_one]
      rw [map_add, h0, h1, zero_add]
    rw [hpd, map_mul, map_natCast, map_pow, MvPolynomial.aeval_X] at hi1
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hb.ne') (pow_ne_zero _ (Units.ne_zero _)) hi1

/-- Joint verification of all hypotheses of repaired Corollary `main-cor` on non-degenerate
2-variable polynomials `f(x₀, x₁) = x₀^2 + x₁^3` and `g(y₀, y₁) = y₀^3 + y₁^2` over `ℚ_[5]`,
with proper faces `τ = F_f(3, 2)` and `γ = F_g(2, 3)`. -/
theorem cor_main_repaired_witness_hypotheses :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let f : MvPolynomial (Fin 2) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 3
    let g : MvPolynomial (Fin 2) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 2
    let τ : Set (Fin 2 → ℝ) := firstMeetLocus f ![3, 2]
    let γ : Set (Fin 2 → ℝ) := firstMeetLocus g ![2, 3]
    IsNewtonNonCritical ℚ_[5] f ∧ IsNewtonNonCritical ℚ_[5] g ∧
      IsProperFace f τ ∧ IsProperFace g γ := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let f : MvPolynomial (Fin 2) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 3
  let g : MvPolynomial (Fin 2) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 2
  have hf := isNewtonNonCritical_X0_pow_add_X1_pow 5 2 3 (by norm_num) (by norm_num)
  have hg := isNewtonNonCritical_X0_pow_add_X1_pow 5 3 2 (by norm_num) (by norm_num)
  have hf0 : f ≠ 0 := isNewtonNonCritical_ne_zero hf
  have hg0 : g ≠ 0 := isNewtonNonCritical_ne_zero hg
  have hτ : IsProperFace f (firstMeetLocus f ![3, 2]) :=
    (isProperFace_iff_exists_firstMeetLocus hf0).mpr ⟨![3, 2],
      mem_nonnegOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
      fun h ↦ by have := congr_fun h 0; norm_num at this, rfl⟩
  have hγ : IsProperFace g (firstMeetLocus g ![2, 3]) :=
    (isProperFace_iff_exists_firstMeetLocus hg0).mpr ⟨![2, 3],
      mem_nonnegOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
      fun h ↦ by have := congr_fun h 0; norm_num at this, rfl⟩
  exact ⟨hf, hg, hτ, hγ⟩

/-- Joint non-vacuity witness for repaired Corollary `main-cor`
(`igusaZetaRegion_faceCone_prod_ratPoly_div`) on `ℚ_[5]`. -/
theorem cor_main_repaired_witness :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let _ : MeasurableSpace ℚ_[5] := borel ℚ_[5]
    have _ : BorelSpace ℚ_[5] := ⟨rfl⟩
    let f : MvPolynomial (Fin 2) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 3
    let g : MvPolynomial (Fin 2) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 2
    let τ : Set (Fin 2 → ℝ) := firstMeetLocus f ![3, 2]
    let γ : Set (Fin 2 → ℝ) := firstMeetLocus g ![2, 3]
    ∃ Q : ℚ[X], ∀ s : ℂ, 0 < s.re →
      igusaZetaRegion ℚ_[5] (prodRegion (faceCone f τ) (faceCone g γ))
          (thomSebastiani f g) s =
        Polynomial.aeval ((Nat.card 𝓀[ℚ_[5]] : ℂ) ^ (-s)) Q /
          ((1 - (Nat.card 𝓀[ℚ_[5]] : ℂ) ^ (-1 - s)) *
            ∏ a ∈ facetNormalsOf f τ, ∏ b ∈ facetNormalsOf g γ,
              poleFactor ℚ_[5] f g a b s) := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let _ : MeasurableSpace ℚ_[5] := borel ℚ_[5]
  have _ : BorelSpace ℚ_[5] := ⟨rfl⟩
  obtain ⟨hf, hg, hτ, hγ⟩ := cor_main_repaired_witness_hypotheses
  exact igusaZetaRegion_faceCone_prod_ratPoly_div hf hg hτ hγ

/-- Joint verification of all hypotheses of Theorem `maintheorem` on non-degenerate 2-variable
polynomials `f(x₀, x₁) = x₀^2 + x₁^3` and `g(y₀, y₁) = y₀^3 + y₁^2` over `ℚ_[5]`. -/
theorem main_theorem_witness_hypotheses :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let f : MvPolynomial (Fin 2) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 3
    let g : MvPolynomial (Fin 2) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 2
    IsNewtonNonCritical ℚ_[5] f ∧ IsNewtonNonCritical ℚ_[5] g :=
  ⟨cor_main_repaired_witness_hypotheses.1, cor_main_repaired_witness_hypotheses.2.1⟩

/-- Joint non-vacuity witness for Theorem `maintheorem` (`igusaZeta_thomSebastiani_eq_ratPoly_div`)
on `ℚ_[5]`. -/
theorem main_theorem_witness :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let _ : MeasurableSpace ℚ_[5] := borel ℚ_[5]
    have _ : BorelSpace ℚ_[5] := ⟨rfl⟩
    let f : MvPolynomial (Fin 2) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 3
    let g : MvPolynomial (Fin 2) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 2
    ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
      igusaZeta ℚ_[5] (thomSebastiani f g) s =
        Polynomial.aeval ((Nat.card 𝓀[ℚ_[5]] : ℂ) ^ (-s)) P /
          ((1 - (Nat.card 𝓀[ℚ_[5]] : ℂ) ^ (-1 - s)) *
            ∏ a ∈ (facetNormalSet_finite f).toFinset,
              ∏ b ∈ (facetNormalSet_finite g).toFinset, poleFactor ℚ_[5] f g a b s) := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let _ : MeasurableSpace ℚ_[5] := borel ℚ_[5]
  have _ : BorelSpace ℚ_[5] := ⟨rfl⟩
  obtain ⟨hf, hg⟩ := main_theorem_witness_hypotheses
  exact igusaZeta_thomSebastiani_eq_ratPoly_div hf hg

end NonVacuityWitness

end Papers.arxiv_2412_08354
