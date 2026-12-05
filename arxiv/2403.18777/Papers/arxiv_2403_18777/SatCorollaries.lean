module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Blais, Cameron Seth, "New Graph and
   Hypergraph Container Lemmas with Applications in Property Testing", arXiv:2403.18777,
   https://arxiv.org/abs/2403.18777. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2403_18777.Defs
public import Papers.arxiv_2403_18777.SatTesting
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample Complexity Corollaries: Hypergraph `k`-Colorability and `k`-SHPP

This module formalizes Section 3.5 (Corollaries 2 and 3, `cor:k-col` and `cor:01-partition`) of
Eric Blais and Cameron Seth, *New Graph and Hypergraph Container Lemmas with Applications in
Property Testing* (`arXiv:2403.18777`), together with the uniform-permutation prefix pushforward
lemma linking `Cslib.DenseGraphTesting.canonicalTester` to uniform `s`-subsets.

## Main definitions

* `Papers.arxiv_2403_18777.colorabilityCSP`: reduction of `q`-uniform hypergraph
  `k`-colorability to `(q,k)`-SAT (`main.tex:790-795`).
* `Papers.arxiv_2403_18777.shppCSP`: reduction of any semi-homogeneous `k`-partition graph
  property (`k`-SHPP) to `(2,k)`-SAT (`main.tex:809-826`).

## Main results

* `Papers.arxiv_2403_18777.uniformPerm_image_prob`: the image of the first `s` coordinates of
  a uniform permutation of `Fin n` is uniformly distributed over `Finset.univ.powersetCard s`.
* `Papers.arxiv_2403_18777.kCol_sample_complexity` (`cor:k-col`): the canonical sample
  complexity of `ε`-testing `k`-colorability of `q`-uniform hypergraphs is
  `O((k q^3 / ε) ln^2(k q / ε))`.
* `Papers.arxiv_2403_18777.shpp_sample_complexity` (`cor:01-partition`): for any
  `Φ : SemiHomogeneousPartitionProp k`, `Cslib.DenseGraphTesting.canonicalTester` with decision
  property `Φ.Satisfies` is a one-sided `ε`-tester of sample complexity
  `O((k / ε) ln^2(k / ε))`.

## References

* Eric Blais and Cameron Seth, *New Graph and Hypergraph Container Lemmas with Applications in
  Property Testing*, `arXiv:2403.18777`, 2024, Sections 1.1 & 3.5.
-/

public section

namespace Papers.arxiv_2403_18777

open Finset SimpleGraph TauCeti Cslib Cslib.Probability Cslib.DenseGraphTesting

/-! ### 1. Uniform Permutation Prefix Pushforward to Uniform `s`-Subsets -/

section UniformPermPrefix

/-- The `s`-element subset of `Fin n` formed by the first `s` images of a permutation `σ`. -/
def permPrefixSet {n s : ℕ} (hs : s ≤ n) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.image fun i : Fin s => σ (Fin.castLE hs i)

theorem card_permPrefixSet {n s : ℕ} (hs : s ≤ n) (σ : Equiv.Perm (Fin n)) :
    #(permPrefixSet hs σ) = s := by
  unfold permPrefixSet
  have hinj : Function.Injective (fun i : Fin s => σ (Fin.castLE hs i)) :=
    σ.injective.comp (Fin.castLE_injective hs)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

theorem permPrefixSet_mem_powersetCard {n s : ℕ} (hs : s ≤ n) (σ : Equiv.Perm (Fin n)) :
    permPrefixSet hs σ ∈ (Finset.univ : Finset (Fin n)).powersetCard s :=
  Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_permPrefixSet hs σ⟩

theorem mem_permPrefixSet_iff {n s : ℕ} (hs : s ≤ n) (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    v ∈ permPrefixSet hs σ ↔ (σ.symm v).val < s := by
  unfold permPrefixSet
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    simp
  · intro hlt
    refine ⟨⟨(σ.symm v).val, hlt⟩, ?_⟩
    have : Fin.castLE hs ⟨(σ.symm v).val, hlt⟩ = σ.symm v := by
      ext; rfl
    rw [this, σ.apply_symm_apply]

/-- Every `s`-subset `S ⊆ Fin n` has exactly `s! * (n - s)!` permutations mapping `{0, …, s-1}`
onto `S`. -/
theorem card_perm_prefixSet_eq {n s : ℕ} (hs : s ≤ n) {S : Finset (Fin n)} (hS : #S = s) :
    #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) => permPrefixSet hs σ = S) =
      s.factorial * (n - s).factorial := by
  classical
  let A := {x : Fin n // x.val < s}
  let B := {x : Fin n // ¬ x.val < s}
  let C := {v : Fin n // v ∈ S}
  let D := {v : Fin n // v ∉ S}
  have hcardA : Fintype.card A = s := by
    refine Fintype.card_congr
      ⟨fun x => ⟨x.1.val, x.2⟩, fun i => ⟨Fin.castLE hs i, i.2⟩,
        fun _ => rfl, fun _ => rfl⟩ |> fun h => h.trans (Fintype.card_fin s)
  have hcardB : Fintype.card B = n - s := by
    dsimp only [B]
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    exact congrArg (n - ·) hcardA
  have hcardC : Fintype.card C = s := by
    simpa [C] using hS
  have hcardD : Fintype.card D = n - s := by
    dsimp only [D]
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS]
  -- Equivalence between `{σ // permPrefixSet hs σ = S}` and `(A ≃ C) × (B ≃ D)`
  let fiber := {σ : Equiv.Perm (Fin n) // permPrefixSet hs σ = S}
  let mkPerm : (A ≃ C) → (B ≃ D) → Equiv.Perm (Fin n) := fun e₁ e₂ =>
    { toFun := fun x => if hx : x.val < s then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, hx⟩).1
      invFun := fun v => if hv : v ∈ S then (e₁.symm ⟨v, hv⟩).1 else (e₂.symm ⟨v, hv⟩).1
      left_inv := fun x => by
        by_cases hx : x.val < s
        · simp only [hx, ↓reduceDIte, (e₁ ⟨x, hx⟩).2]
          exact congrArg Subtype.val (e₁.symm_apply_apply ⟨x, hx⟩)
        · simp only [hx, ↓reduceDIte, (e₂ ⟨x, hx⟩).2]
          exact congrArg Subtype.val (e₂.symm_apply_apply ⟨x, hx⟩)
      right_inv := fun v => by
        by_cases hv : v ∈ S
        · simp only [hv, ↓reduceDIte, (e₁.symm ⟨v, hv⟩).2]
          exact congrArg Subtype.val (e₁.apply_symm_apply ⟨v, hv⟩)
        · simp only [hv, ↓reduceDIte, (e₂.symm ⟨v, hv⟩).2]
          exact congrArg Subtype.val (e₂.apply_symm_apply ⟨v, hv⟩) }
  let e : fiber ≃ (A ≃ C) × (B ≃ D) :=
    { toFun := fun ⟨σ, hσ⟩ =>
        ( { toFun := fun ⟨x, hx⟩ =>
              ⟨σ x, by
                rw [← hσ, mem_permPrefixSet_iff]
                simpa using hx⟩
            invFun := fun ⟨v, hv⟩ =>
              ⟨σ.symm v, by
                rw [← hσ, mem_permPrefixSet_iff] at hv
                exact hv⟩
            left_inv := fun ⟨x, _⟩ => Subtype.ext (σ.symm_apply_apply x)
            right_inv := fun ⟨v, _⟩ => Subtype.ext (σ.apply_symm_apply v) },
          { toFun := fun ⟨x, hx⟩ =>
              ⟨σ x, by
                rw [← hσ, mem_permPrefixSet_iff]
                simpa using hx⟩
            invFun := fun ⟨v, hv⟩ =>
              ⟨σ.symm v, by
                rw [← hσ, mem_permPrefixSet_iff] at hv
                exact hv⟩
            left_inv := fun ⟨x, _⟩ => Subtype.ext (σ.symm_apply_apply x)
            right_inv := fun ⟨v, _⟩ => Subtype.ext (σ.apply_symm_apply v) } )
      invFun := fun ⟨e₁, e₂⟩ =>
        ⟨ mkPerm e₁ e₂,
          by
            ext v
            rw [mem_permPrefixSet_iff]
            change (if hv : v ∈ S then (e₁.symm ⟨v, hv⟩).1 else (e₂.symm ⟨v, hv⟩).1).val < s ↔
              v ∈ S
            by_cases hv : v ∈ S
            · simp only [hv, ↓reduceDIte, iff_true]
              exact (e₁.symm ⟨v, hv⟩).2
            · simp only [hv, ↓reduceDIte, iff_false]
              exact (e₂.symm ⟨v, hv⟩).2 ⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext
        ext x
        simp [mkPerm]
      right_inv := fun ⟨e₁, e₂⟩ => by
        apply Prod.ext
        · ext ⟨x, hx⟩; simp [mkPerm, hx]
        · ext ⟨x, hx⟩; simp [mkPerm, hx] }
  have hcard_fiber :
      #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) => permPrefixSet hs σ = S) =
        Fintype.card fiber := by
    rw [Fintype.card_subtype]
  rw [hcard_fiber, Fintype.card_congr e, Fintype.card_prod]
  have eAC : (A ≃ C) ≃ Equiv.Perm A :=
    Equiv.equivCongr (Equiv.refl A) (Fintype.equivOfCardEq (hcardA.trans hcardC.symm)).symm
  have eBD : (B ≃ D) ≃ Equiv.Perm B :=
    Equiv.equivCongr (Equiv.refl B) (Fintype.equivOfCardEq (hcardB.trans hcardD.symm)).symm
  rw [Fintype.card_congr eAC, Fintype.card_congr eBD, Fintype.card_perm, Fintype.card_perm,
    hcardA, hcardB]

/-- Under a uniform permutation `σ : Equiv.Perm (Fin n)`, the `s`-element prefix set
`permPrefixSet hs σ` is uniformly distributed on `Finset.univ.powersetCard s`. -/
theorem uniformPerm_image_prob (n s : ℕ) (hs : s ≤ n) (P : Finset (Fin n) → Prop)
    [DecidablePred P] :
    ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
      {σ : Equiv.Perm (Fin n) | P (permPrefixSet hs σ)}).toReal =
      (#((Finset.univ.powersetCard s).filter P) : ℝ) / (n.choose s : ℝ) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hmaps : Set.MapsTo (permPrefixSet hs)
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        σ ∈ {σ : Equiv.Perm (Fin n) | P (permPrefixSet hs σ)}) : Set (Equiv.Perm (Fin n)))
      (((Finset.univ.powersetCard s).filter P) : Set (Finset (Fin n))) := by
    intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq,
      true_and] at hσ ⊢
    exact ⟨permPrefixSet_mem_powersetCard hs σ, hσ⟩
  have hcount :
      #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        σ ∈ {σ : Equiv.Perm (Fin n) | P (permPrefixSet hs σ)}) =
      #((Finset.univ.powersetCard s).filter P) * (s.factorial * (n - s).factorial) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ S ∈ (Finset.univ.powersetCard s).filter P,
        #((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          σ ∈ {σ : Equiv.Perm (Fin n) | P (permPrefixSet hs σ)}).filter
            fun σ => permPrefixSet hs σ = S) = s.factorial * (n - s).factorial := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSpow, hPS⟩
      have hScard : #S = s := (Finset.mem_powersetCard.mp hSpow).2
      rw [← card_perm_prefixSet_eq hs hScard]
      congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hPS, h⟩⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  rw [hcount, Fintype.card_perm, Fintype.card_fin]
  have hfact := Nat.choose_mul_factorial_mul_factorial hs
  have hfact_pos : (0 : ℝ) < ((s.factorial * (n - s).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos s) (Nat.factorial_pos (n - s))
  have hch_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs
  have hdenom : (n.factorial : ℝ) =
      (n.choose s : ℝ) * ((s.factorial * (n - s).factorial : ℕ) : ℝ) := by
    have : n.choose s * (s.factorial * (n - s).factorial) = n.factorial := by
      simpa [mul_assoc] using hfact
    exact_mod_cast this.symm
  rw [Nat.cast_mul, hdenom]
  field_simp [hfact_pos.ne', hch_pos.ne']

end UniformPermPrefix

/-! ### 2. Corollary 2 (`cor:k-col`): Sample Complexity of Hypergraph `k`-Colorability -/

section HypergraphColorability

variable {q : ℕ} {V : Type*}

/-- **Reduction (`main.tex:790-795`)**: the `q`-uniform CSP over alphabet `Fin k` associated to a
`q`-uniform hypergraph `H`. Each hyperedge `e ∈ H.edges` imposes the constraint that its vertices
are not all assigned the same color. -/
def colorabilityCSP (H : UniformHypergraph q V) (k : ℕ) : UniformCSP q V k where
  accepts e a := e ∈ H.edges → ∃ u ∈ e, ∃ v ∈ e, a u ≠ a v
  local_ext e a b hab := imp_congr_right fun _ => by
    constructor <;> rintro ⟨u, hu, v, hv, hne⟩
    · exact ⟨u, hu, v, hv, by rwa [← hab u hu, ← hab v hv]⟩
    · exact ⟨u, hu, v, hv, by rwa [hab u hu, hab v hv]⟩
  uniform e he _ hmem := absurd (H.edge_card e hmem) he

theorem colorabilityCSP_isSatisfiable_iff (H : UniformHypergraph q V) (k : ℕ) :
    (colorabilityCSP H k).IsSatisfiable ↔ IsHyperColorable H k := by
  rw [UniformCSP.isSatisfiable_iff, isHyperColorable_iff]
  simp only [UniformCSP.satisfies_iff]
  rfl

theorem colorabilityCSP_restrict (H : UniformHypergraph q V) (k : ℕ) (S : Finset V) :
    (colorabilityCSP H k).restrict S = colorabilityCSP (inducedSub H S) k := by
  ext e a
  simp only [UniformCSP.accepts_restrict, colorabilityCSP, edges_inducedSub, mem_inducedEdges]
  exact ⟨fun h ⟨heH, heS⟩ => h heS heH, fun h heS heH => h ⟨heH, heS⟩⟩

theorem colorabilityCSP_isFar_iff [Fintype V] (H : UniformHypergraph q V) (k : ℕ) (ε : ℝ) :
    (colorabilityCSP H k).IsFar ε ↔ IsHyperFar H (fun H' => IsHyperColorable H' k) ε := by
  classical
  rw [UniformCSP.isFar_iff, isHyperFar_iff]
  constructor
  · intro hfar H' hH'
    rw [isHyperColorable_iff] at hH'
    rcases hH' with ⟨c, hc⟩
    let D : Finset (Finset V) := H.edges \ H'.edges
    have hsatD : ((colorabilityCSP H k).removeConstraints D).IsSatisfiable := by
      rw [UniformCSP.isSatisfiable_iff]
      refine ⟨c, ?_⟩
      rw [UniformCSP.satisfies_iff]
      intro e
      rw [UniformCSP.accepts_removeConstraints]
      by_cases he : e ∈ H.edges
      · by_cases he' : e ∈ H'.edges
        · exact Or.inr fun _ => hc e he'
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨he, he'⟩)
      · exact Or.inr fun h => absurd h he
    have hD_le := hfar D hsatD
    have hD_sub : D ⊆ symmDiff H.edges H'.edges := by
      intro e he
      exact Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp he))
    have hcard_le : (D.card : ℝ) ≤ (hyperEditDist H H' : ℝ) := by
      rw [hyperEditDist_eq_card]
      exact_mod_cast Finset.card_le_card hD_sub
    exact hD_le.trans hcard_le
  · intro hfar D hsatD
    rw [UniformCSP.isSatisfiable_iff] at hsatD
    rcases hsatD with ⟨c, hc⟩
    rw [UniformCSP.satisfies_iff] at hc
    let H' : UniformHypergraph q V :=
      { edges := H.edges \ D
        edge_card := fun e he => H.edge_card e (Finset.mem_sdiff.mp he).1 }
    have hH'_col : IsHyperColorable H' k := by
      rw [isHyperColorable_iff]
      refine ⟨c, fun e he => ?_⟩
      rcases Finset.mem_sdiff.mp he with ⟨heH, henotD⟩
      have hacc := hc e
      rw [UniformCSP.accepts_removeConstraints] at hacc
      rcases hacc with hD | hacc
      · exact absurd hD henotD
      · exact hacc heH
    have hdist_le : (hyperEditDist H H' : ℝ) ≤ (D.card : ℝ) := by
      rw [hyperEditDist_eq_card]
      have hsub : symmDiff H.edges H'.edges ⊆ D := by
        intro e he
        rcases Finset.mem_symmDiff.mp he with ⟨heH, hnot⟩ | ⟨heH', hnotH⟩
        · by_contra henotD
          exact hnot (Finset.mem_sdiff.mpr ⟨heH, henotD⟩)
        · exact absurd (Finset.mem_sdiff.mp heH').1 hnotH
      exact_mod_cast Finset.card_le_card hsub
    exact (hfar H' hH'_col).trans hdist_le

/-- **Corollary 2 (`cor:k-col`, `main.tex:195-198` & `main.tex:782-799`)**:
the natural canonical tester for `k`-colorability of `q`-uniform hypergraphs (`2 ≤ q`, `q ≤ n`,
`1 ≤ k`, `0 < ε ≤ 1`) is a one-sided `(1/3, 1)` `ε`-tester with sample complexity
`O((k q^3 / ε) ln^2(k q / ε))`. -/
theorem kCol_sample_complexity :
    ∃ C : ℝ, 0 < C ∧ ∀ {q k n : ℕ} {ε : ℝ},
      2 ≤ q → q ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
      ∃ s : ℕ,
        IsCanonicalHyperTester q n s (fun H => IsHyperColorable H k) ε (1 / 3) 1
          (fun H => IsHyperColorable H k) ∧
        (hyperSampleComplexity q n (fun H => IsHyperColorable H k) ε : ℝ) ≤ (s : ℝ) ∧
        (s : ℝ) ≤ C * ((k : ℝ) * ((q : ℝ) ^ 3) / ε) *
          (Real.log ((k : ℝ) * (q : ℝ) / ε)) ^ 2 := by
  classical
  obtain ⟨C, hC, hsat⟩ := sat_sample_complexity
  refine ⟨C, hC, fun {q k n} {ε} hq hqn hk hε0 hε1 => ?_⟩
  obtain ⟨s, htester, _, hs_le⟩ := hsat hq hqn hk hε0 hε1
  have hprob_eq : ∀ H : UniformHypergraph q (Fin n),
      canonicalHyperAcceptProb q n s H (fun H' => IsHyperColorable H' k) =
        canonicalCSPAcceptProb q k n s (colorabilityCSP H k) UniformCSP.IsSatisfiable := by
    intro H
    rw [canonicalHyperAcceptProb_eq, canonicalCSPAcceptProb_eq]
    refine congrArg (fun X : Finset (Finset (Fin n)) => (#X : ℝ) / (n.choose s : ℝ)) ?_
    ext S
    simp only [Finset.mem_filter, colorabilityCSP_restrict, colorabilityCSP_isSatisfiable_iff]
  have hhyper : IsCanonicalHyperTester q n s (fun H => IsHyperColorable H k) ε (1 / 3) 1
      (fun H => IsHyperColorable H k) :=
    { sample_le := htester.sample_le
      zero_le_c0 := htester.zero_le_c0
      c0_lt_c1 := htester.c0_lt_c1
      c1_le_one := htester.c1_le_one
      accept := fun H hcol => by
        rw [hprob_eq H]
        exact htester.accept (colorabilityCSP H k)
          ((colorabilityCSP_isSatisfiable_iff H k).mpr hcol)
      reject := fun H hfar => by
        rw [hprob_eq H]
        exact htester.reject (colorabilityCSP H k)
          ((colorabilityCSP_isFar_iff H k ε).mpr hfar) }
  exact ⟨s, hhyper, by exact_mod_cast hyperSampleComplexity_le hhyper, hs_le⟩

end HypergraphColorability

/-! ### 3. Corollary 3 (`cor:01-partition`): Sample Complexity of `k`-SHPP -/

section SemiHomogeneousPartitionTesting

/-- **Reduction (`main.tex:809-826`)**: the `2`-uniform CSP over alphabet `Fin k` associated to a
semi-homogeneous `k`-partition property `Φ` and graph `G`. For each distinct pair `{u, v}`, an
edge imposes `Φ.upper (a u) (a v) = true` and a non-edge imposes `Φ.lower (a u) (a v) = false`. -/
def shppCSP {k : ℕ} (Φ : SemiHomogeneousPartitionProp k) {V : Type*} (G : SimpleGraph V) :
    UniformCSP 2 V k where
  accepts e a :=
    e.card = 2 → ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      (G.Adj u v → Φ.upper (a u) (a v) = true) ∧
      (¬ G.Adj u v → Φ.lower (a u) (a v) = false)
  local_ext e a b hab := imp_congr_right fun _ => by
    constructor <;> intro h u hu v hv hne
    · rw [← hab u hu, ← hab v hv]; exact h u hu v hv hne
    · rw [hab u hu, hab v hv]; exact h u hu v hv hne
  uniform e he _ h2 := absurd h2 he

theorem shppCSP_isSatisfiable_iff {k : ℕ} (Φ : SemiHomogeneousPartitionProp k)
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (shppCSP Φ G).IsSatisfiable ↔ Φ.Satisfies G := by
  classical
  rw [UniformCSP.isSatisfiable_iff, SemiHomogeneousPartitionProp.satisfies_iff_exists_coloring]
  simp only [UniformCSP.satisfies_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun u v huv => ?_⟩
    have h2 : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
    exact hc {u, v} h2 u (by simp) v (by simp) huv
  · rintro ⟨c, hc⟩
    exact ⟨c, fun e _ u _ v _ huv => hc u v huv⟩

theorem shppCSP_comap_eq {k : ℕ} (Φ : SemiHomogeneousPartitionProp k)
    {U V : Type*} [Fintype U] [Nonempty (Fin k)] (G : SimpleGraph V) (f : U ↪ V) :
    ((shppCSP Φ G).comap f).IsSatisfiable ↔ Φ.Satisfies (G.comap f) := by
  classical
  rw [← shppCSP_isSatisfiable_iff Φ (G.comap f), UniformCSP.isSatisfiable_iff,
    UniformCSP.isSatisfiable_iff]
  simp only [UniformCSP.satisfies_iff, UniformCSP.accepts_comap]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun e he2 u hu v hv huv => ?_⟩
    let d : Fin k := Classical.arbitrary (Fin k)
    let b : V → Fin k := fun x => if hx : ∃ y : U, f y = x then a hx.choose else d
    have hbf : ∀ y : U, b (f y) = a y := fun y => by
      have hex : ∃ y' : U, f y' = f y := ⟨y, rfl⟩
      simp only [b, hex, ↓reduceDIte]
      exact congrArg a (f.injective hex.choose_spec)
    have hacc := ha e b (fun y _ => hbf y) (by simpa using he2) (f u)
      (Finset.mem_map_of_mem f hu) (f v) (Finset.mem_map_of_mem f hv) (f.injective.ne huv)
    simpa [SimpleGraph.comap_adj, hbf u, hbf v] using hacc
  · rintro ⟨a, ha⟩
    refine ⟨a, fun e b hb hcard x hx y hy hxy => ?_⟩
    rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h => hxy (congrArg f h)
    have hcard' : e.card = 2 := by simpa using hcard
    have hacc := ha e hcard' u hu v hv huv
    simpa [SimpleGraph.comap_adj, hb u hu, hb v hv] using hacc

/-- If `G` is `ε`-far from `Φ.Satisfies`, then `shppCSP Φ G` is `ε`-far from satisfiable
(`main.tex:825-826`). -/
theorem shppCSP_isFar_of_isFar {k n : ℕ} (Φ : SemiHomogeneousPartitionProp k)
    {G : SimpleGraph (Fin n)} {ε : ℝ} (hε0 : 0 ≤ ε) (hfar : IsFar G Φ.Satisfies ε) :
    (shppCSP Φ G).IsFar ε := by
  classical
  rw [UniformCSP.isFar_iff_forall_falsified]
  intro a
  set F := (shppCSP Φ G).falsified a
  -- Flip adjacency on every falsified pair `{u, v} ∈ F` to obtain `H` satisfying `Φ`
  let H : SimpleGraph (Fin n) :=
    { Adj := fun u v => u ≠ v ∧ if ({u, v} : Finset (Fin n)) ∈ F then ¬ G.Adj u v else G.Adj u v
      symm := ⟨fun u v ⟨hne, hadj⟩ => by
        have hpair : ({v, u} : Finset (Fin n)) = {u, v} := Finset.pair_comm v u
        refine ⟨hne.symm, ?_⟩
        rw [hpair]
        split_ifs at hadj ⊢
        · exact fun h => hadj h.symm
        · exact hadj.symm⟩
      loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩ }
  have hH_sat : Φ.Satisfies H := by
    rw [SemiHomogeneousPartitionProp.satisfies_iff_exists_coloring]
    refine ⟨a, fun u v huv => ?_⟩
    by_cases hmem : ({u, v} : Finset (Fin n)) ∈ F
    · have hnotacc : ¬ (shppCSP Φ G).accepts {u, v} a := (UniformCSP.mem_falsified.mp hmem).2
      have h2 : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
      have hviol : ¬ ((G.Adj u v → Φ.upper (a u) (a v) = true) ∧
          (¬ G.Adj u v → Φ.lower (a u) (a v) = false)) := by
        intro hgood
        apply hnotacc
        intro _ x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact hgood
        · constructor
          · intro hadj; rw [Φ.upper_symm]; exact hgood.1 hadj.symm
          · intro hnadj; rw [Φ.lower_symm]; exact hgood.2 (fun h => hnadj h.symm)
        · exact absurd rfl hxy
      by_cases hG : G.Adj u v
      · have hup_false : Φ.upper (a u) (a v) = false := by
          cases h : Φ.upper (a u) (a v)
          · rfl
          · exfalso
            exact hviol ⟨fun _ => h, fun hn => absurd hG hn⟩
        have hlo_false : Φ.lower (a u) (a v) = false := by
          cases h : Φ.lower (a u) (a v)
          · rfl
          · have := Φ.le_upper (a u) (a v) h
            rw [hup_false] at this
            exact Bool.noConfusion this
        have hnotH : ¬ H.Adj u v := by simp [H, hmem, hG]
        exact ⟨fun h => absurd h hnotH, fun _ => hlo_false⟩
      · have hlo_true : Φ.lower (a u) (a v) = true := by
          cases h : Φ.lower (a u) (a v)
          · exfalso
            exact hviol ⟨fun h' => absurd h' hG, fun _ => h⟩
          · rfl
        have hup_true : Φ.upper (a u) (a v) = true := Φ.le_upper (a u) (a v) hlo_true
        have hH_uv : H.Adj u v := by simp [H, huv, hmem, hG]
        exact ⟨fun _ => hup_true, fun hn => absurd hH_uv hn⟩
    · have h2 : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
      have hacc : (shppCSP Φ G).accepts {u, v} a := by
        by_contra hna
        exact hmem (UniformCSP.mem_falsified.mpr ⟨h2, hna⟩)
      have hgood := hacc h2 u (by simp) v (by simp) huv
      have hiff : H.Adj u v ↔ G.Adj u v := by
        simp [H, huv, hmem]
      simpa [hiff] using hgood
  have hdist_le : editDist G H ≤ #F := by
    rw [editDist_eq_card]
    have himg : (symmDiff G.edgeFinset H.edgeFinset).image Sym2.toFinset ⊆ F := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hpair : s(u, v).toFinset = {u, v} := by ext x; simp [Sym2.mem_toFinset]
        rw [hpair]
        rcases Finset.mem_symmDiff.mp he with ⟨hG, hnotH⟩ | ⟨hH, hnotG⟩
        · rw [SimpleGraph.mem_edgeFinset] at hG hnotH
          have huv : u ≠ v := G.ne_of_adj hG
          by_contra hnotF
          exact hnotH ⟨huv, by simp only [hnotF, ↓reduceIte]; exact hG⟩
        · rw [SimpleGraph.mem_edgeFinset] at hH hnotG
          rcases hH with ⟨huv, hadj⟩
          by_contra hnotF
          simp only [hnotF, ↓reduceIte] at hadj
          exact hnotG hadj
    have hinj : Set.InjOn Sym2.toFinset
        ((symmDiff G.edgeFinset H.edgeFinset : Finset _) : Set (Sym2 (Fin n))) := by
      intro e₁ he₁ e₂ he₂ heq
      have hne : ∀ e ∈ symmDiff G.edgeFinset H.edgeFinset, ¬ e.IsDiag := by
        intro e he
        rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp h1)
        · exact H.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp h2)
      have h1 := hne e₁ he₁
      have h2 := hne e₂ he₂
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have hne1 : u₁ ≠ v₁ := by simpa using h1
          have hs1 : s(u₁, v₁).toFinset = {u₁, v₁} := by ext x; simp [Sym2.mem_toFinset]
          have hs2 : s(u₂, v₂).toFinset = {u₂, v₂} := by ext x; simp [Sym2.mem_toFinset]
          rw [hs1, hs2] at heq
          have hu1 : u₁ ∈ ({u₂, v₂} : Finset (Fin n)) := by rw [← heq]; simp
          have hv1 : v₁ ∈ ({u₂, v₂} : Finset (Fin n)) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1
          rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
          · exact absurd rfl hne1
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hne1
    calc #(symmDiff G.edgeFinset H.edgeFinset)
        = #((symmDiff G.edgeFinset H.edgeFinset).image Sym2.toFinset) :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ #F := Finset.card_le_card himg
  have hfar_le := isFar_imp_le_editDist hfar H hH_sat
  have hch_le : ((Fintype.card (Fin n)).choose 2 : ℝ) ≤ ((Fintype.card (Fin n) : ℝ) ^ 2) := by
    have hnat : n.choose 2 ≤ n * n := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    rw [Fintype.card_fin, sq]
    exact_mod_cast hnat
  calc ε * ((Fintype.card (Fin n)).choose 2 : ℝ)
      ≤ ε * ((Fintype.card (Fin n) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hch_le hε0
    _ ≤ (editDist G H : ℝ) := hfar_le
    _ ≤ (#F : ℝ) := by exact_mod_cast hdist_le

/-- No graph on `Fin n` is `ε`-far from `Φ.Satisfies` when `1 ≤ k` and `1 / 2 ≤ ε`. -/
private lemma not_isFar_shpp_of_half_le {k n : ℕ} (hk : 1 ≤ k)
    (Φ : SemiHomogeneousPartitionProp k) {G : SimpleGraph (Fin n)} {ε : ℝ} (hε : 1 / 2 ≤ ε) :
    ¬ IsFar G Φ.Satisfies ε := by
  classical
  intro hfar
  let c0 : Fin k := ⟨0, hk⟩
  -- Build a graph `H₀` satisfying `Φ` using the constant partition `c0`
  have hex : ∃ H₀ : SimpleGraph (Fin n), Φ.Satisfies H₀ := by
    cases hlo : Φ.lower c0 c0
    · refine ⟨⊥, ?_⟩
      rw [SemiHomogeneousPartitionProp.satisfies_iff_exists_coloring]
      exact ⟨fun _ => c0, fun u v _ => ⟨fun h => absurd h (by simp), fun _ => hlo⟩⟩
    · refine ⟨⊤, ?_⟩
      rw [SemiHomogeneousPartitionProp.satisfies_iff_exists_coloring]
      exact ⟨fun _ => c0, fun u v huv =>
        ⟨fun _ => Φ.le_upper c0 c0 hlo, fun h => absurd huv h⟩⟩
  rcases hex with ⟨H₀, hH₀⟩
  have hlt := (isFar_iff.mp hfar) H₀ hH₀
  have hdist_le : editDist G H₀ ≤ n.choose 2 := by
    rw [editDist_eq_card]
    have hsub : symmDiff G.edgeFinset H₀.edgeFinset ⊆
        (Finset.univ : Finset (Sym2 (Fin n))).filter fun e => ¬ e.IsDiag := by
      intro e he
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp h1)
      · exact H₀.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp h2)
    have hcard_nondiag :
        #((Finset.univ : Finset (Sym2 (Fin n))).filter fun e => ¬ e.IsDiag) = n.choose 2 := by
      have hrhs : n.choose 2 = #((Finset.univ : Finset (Fin n)).powersetCard 2) := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hrhs]
      refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
      · intro e he
        have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by simpa using hnd
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have : s(u, v).toFinset = {u, v} := by ext x; simp [Sym2.mem_toFinset]
          rw [this, Finset.card_pair huv]
      · intro e₁ he₁ e₂ he₂ heq
        have h1 : ¬ e₁.IsDiag := (Finset.mem_filter.mp he₁).2
        have h2 : ¬ e₂.IsDiag := (Finset.mem_filter.mp he₂).2
        induction e₁ using Sym2.ind with
        | _ u₁ v₁ =>
          induction e₂ using Sym2.ind with
          | _ u₂ v₂ =>
            have hne1 : u₁ ≠ v₁ := by simpa using h1
            have hs1 : s(u₁, v₁).toFinset = {u₁, v₁} := by ext x; simp [Sym2.mem_toFinset]
            have hs2 : s(u₂, v₂).toFinset = {u₂, v₂} := by ext x; simp [Sym2.mem_toFinset]
            rw [hs1, hs2] at heq
            have hu1 : u₁ ∈ ({u₂, v₂} : Finset (Fin n)) := by rw [← heq]; simp
            have hv1 : v₁ ∈ ({u₂, v₂} : Finset (Fin n)) := by rw [← heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1
            rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
            · exact absurd rfl hne1
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hne1
      · intro s hs
        rcases Finset.mem_powersetCard.mp hs with ⟨_, hsc⟩
        rcases Finset.card_eq_two.mp hsc with ⟨u, v, huv, rfl⟩
        refine ⟨s(u, v), ?_, by ext x; simp [Sym2.mem_toFinset]⟩
        simp [huv]
    calc #(symmDiff G.edgeFinset H₀.edgeFinset)
        ≤ #((Finset.univ : Finset (Sym2 (Fin n))).filter fun e => ¬ e.IsDiag) :=
          Finset.card_le_card hsub
      _ = n.choose 2 := hcard_nondiag
  have h2choose : (n.choose 2 : ℝ) ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ 2) := by
    have hnat : 2 * n.choose 2 ≤ n * n := by
      rw [Nat.choose_two_right]
      calc 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ 2
        _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have hr : 2 * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast hnat
    linarith
  have hdist_r : (editDist G H₀ : ℝ) ≤ (n.choose 2 : ℝ) := by exact_mod_cast hdist_le
  have hε_le : (1 / 2 : ℝ) * ((n : ℝ) ^ 2) ≤ ε * ((n : ℝ) ^ 2) := by
    nlinarith [sq_nonneg (n : ℝ)]
  rw [Fintype.card_fin] at hlt
  push_cast at hlt
  linarith

/-- **Corollary 3 (`cor:01-partition`, `main.tex:214-217` & `main.tex:801-830`)**:
for any semi-homogeneous `k`-partition graph property `Φ` (`1 ≤ k`), the canonical one-sided
tester `Cslib.DenseGraphTesting.canonicalTester` with decision property `Φ.Satisfies` is an
`ε`-tester (`0 < ε ≤ 1`) with sample complexity `O((k / ε) ln^2(k / ε))`. -/
theorem shpp_sample_complexity :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n : ℕ} {ε : ℝ} (Φ : SemiHomogeneousPartitionProp k),
      1 ≤ k → 0 < ε → ε ≤ 1 →
      ∃ (s : ℕ) (hs : s ≤ n) (_ : DecidablePred (Φ.Satisfies (V := Fin s))),
        IsOneSidedTester (canonicalTester n s hs Φ.Satisfies) Φ.Satisfies ε (s.choose 2) ∧
        (graphSampleComplexity n Φ.Satisfies ε : ℝ) ≤ (s : ℝ) ∧
        (s : ℝ) ≤ C * ((k : ℝ) / ε) * (Real.log ((k : ℝ) / ε)) ^ 2 := by
  classical
  obtain ⟨C₀, hC₀, hsat⟩ := sat_sample_complexity
  refine ⟨32 * C₀, by positivity, fun {k n} {ε} Φ hk hε0 hε1 => ?_⟩
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  by_cases htriv : 1 / 2 ≤ ε ∨ n < 2
  · -- Either `ε ≥ 1/2` (no graph is `ε`-far) or `n < 2` (every graph satisfies `Φ`, so none is far)
    have hno_far : ∀ G : SimpleGraph (Fin n), ¬ IsFar G Φ.Satisfies ε := by
      intro G
      rcases htriv with hhalf | hn2
      · exact not_isFar_shpp_of_half_le hk Φ hhalf
      · intro hfar
        have hGsat : Φ.Satisfies G := by
          rw [SemiHomogeneousPartitionProp.satisfies_iff_exists_coloring]
          refine ⟨fun _ => ⟨0, hk⟩, fun u v huv => ?_⟩
          omega
        have hlt := (isFar_iff.mp hfar) G hGsat
        have h0 : editDist G G = 0 := by simp [editDist_self]
        rw [h0, Nat.cast_zero] at hlt
        push_cast at hlt
        have : 0 ≤ ε * ((Fintype.card (Fin n) : ℝ) ^ 2) := by positivity
        linarith
    have hacc0 : ∀ G : SimpleGraph (Fin n), Φ.Satisfies G →
        acceptProb (canonicalTester n 0 (Nat.zero_le n) Φ.Satisfies) G = 1 :=
      (acceptProb_canonicalTester_eq_one_iff (Nat.zero_le n) Φ.Satisfies Φ.Satisfies).mpr
        fun K _ => by
          rw [SemiHomogeneousPartitionProp.satisfies_iff_exists_coloring]
          exact ⟨fun i => i.elim0, fun u => u.elim0⟩
    have hone :
        IsOneSidedTester (canonicalTester n 0 (Nat.zero_le n) Φ.Satisfies) Φ.Satisfies ε
          ((0 : ℕ).choose 2) :=
      { queryBounded := isQueryBounded_canonicalTester n 0 (Nat.zero_le n) Φ.Satisfies
        accept := hacc0
        reject := fun G hfar => absurd hfar (hno_far G) }
    have hsc : graphSampleComplexity n Φ.Satisfies ε ≤ 0 :=
      graphSampleComplexity_le (Nat.zero_le n) Φ.Satisfies hone
    refine ⟨0, Nat.zero_le n, inferInstance, hone, by exact_mod_cast hsc, ?_⟩
    simp only [Nat.cast_zero]
    positivity
  · push Not at htriv
    rcases htriv with ⟨hε_lt_half, hn2⟩
    obtain ⟨s, htester, _, hs_le⟩ := hsat (q := 2) (k := k) (n := n) (ε := ε)
      le_rfl hn2 hk hε0 hε1
    have hs_le_n : s ≤ n := htester.sample_le
    -- Bridge `acceptProb (canonicalTester n s hs Φ.Satisfies) G` to `canonicalCSPAcceptProb`
    have hprob_eq : ∀ G : SimpleGraph (Fin n),
        acceptProb (canonicalTester n s hs_le_n Φ.Satisfies) G =
          canonicalCSPAcceptProb 2 k n s (shppCSP Φ G) UniformCSP.IsSatisfiable := by
      intro G
      rw [acceptProb_canonicalTester]
      have hset_eq :
          {σ : Equiv.Perm (Fin n) |
            Φ.Satisfies (G.comap fun i : Fin s => σ (Fin.castLE hs_le_n i))} =
          {σ : Equiv.Perm (Fin n) |
            ((shppCSP Φ G).restrict (permPrefixSet hs_le_n σ)).IsSatisfiable} := by
        ext σ
        change Φ.Satisfies (G.comap fun i : Fin s => σ (Fin.castLE hs_le_n i)) ↔
          ((shppCSP Φ G).restrict (permPrefixSet hs_le_n σ)).IsSatisfiable
        let f : Fin s ↪ Fin n := (Fin.castLEEmb hs_le_n).trans σ.toEmbedding
        have hmap : Finset.univ.map f = permPrefixSet hs_le_n σ := by
          ext v
          simp [f, permPrefixSet]
        rw [← hmap, ← UniformCSP.isSatisfiable_comap_iff_restrict (shppCSP Φ G) f,
          shppCSP_comap_eq Φ G f]
        rfl
      rw [hset_eq, uniformPerm_image_prob n s hs_le_n
        (fun S => ((shppCSP Φ G).restrict S).IsSatisfiable), canonicalCSPAcceptProb_eq]
    have hone :
        IsOneSidedTester (canonicalTester n s hs_le_n Φ.Satisfies) Φ.Satisfies ε (s.choose 2) :=
      { queryBounded := isQueryBounded_canonicalTester n s hs_le_n Φ.Satisfies
        accept := fun G hG => by
          have hge := htester.accept (shppCSP Φ G) ((shppCSP_isSatisfiable_iff Φ G).mpr hG)
          have hle1 :
              canonicalCSPAcceptProb 2 k n s (shppCSP Φ G) UniformCSP.IsSatisfiable ≤ 1 := by
            rw [canonicalCSPAcceptProb_eq]
            have hch_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs_le_n
            rw [div_le_one hch_pos]
            have hle : #((Finset.univ.powersetCard s).filter
                fun S => ((shppCSP Φ G).restrict S).IsSatisfiable) ≤ n.choose s := by
              calc _ ≤ #((Finset.univ : Finset (Fin n)).powersetCard s) := Finset.card_filter_le _ _
                _ = n.choose s := by simp
            exact_mod_cast hle
          rw [hprob_eq G]
          linarith
        reject := fun G hfar => by
          rw [hprob_eq G]
          exact htester.reject (shppCSP Φ G) (shppCSP_isFar_of_isFar Φ hε0.le hfar) }
    have hsc : graphSampleComplexity n Φ.Satisfies ε ≤ s :=
      graphSampleComplexity_le hs_le_n Φ.Satisfies hone
    -- Convert `ln(2 k / ε) ≤ 2 ln(k / ε)` since `k / ε > 2`
    have hk_div_gt2 : (2 : ℝ) < (k : ℝ) / ε := by
      rw [lt_div_iff₀ hε0]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hlog_le : Real.log ((k : ℝ) * (2 : ℝ) / ε) ≤ 2 * Real.log ((k : ℝ) / ε) := by
      have hrew : (k : ℝ) * (2 : ℝ) / ε = 2 * ((k : ℝ) / ε) := by ring
      rw [hrew, Real.log_mul (by norm_num) (by positivity)]
      have hlog2_le : Real.log 2 ≤ Real.log ((k : ℝ) / ε) :=
        Real.log_le_log (by norm_num) hk_div_gt2.le
      linarith
    have hlog_nn : 0 ≤ Real.log ((k : ℝ) * (2 : ℝ) / ε) := by
      have hrew : (k : ℝ) * (2 : ℝ) / ε = 2 * ((k : ℝ) / ε) := by ring
      exact Real.log_nonneg (by linarith)
    have hlog2 : (Real.log ((k : ℝ) * (2 : ℝ) / ε)) ^ 2 ≤
        4 * (Real.log ((k : ℝ) / ε)) ^ 2 := by
      have hsq := pow_le_pow_left₀ hlog_nn hlog_le 2
      nlinarith
    have hs_bound : (s : ℝ) ≤ 32 * C₀ * ((k : ℝ) / ε) * (Real.log ((k : ℝ) / ε)) ^ 2 := by
      have hrew :
          C₀ * ((k : ℝ) * ((2 : ℕ) : ℝ) ^ 3 / ε) *
            (Real.log ((k : ℝ) * ((2 : ℕ) : ℝ) / ε)) ^ 2 =
          8 * C₀ * ((k : ℝ) / ε) * (Real.log ((k : ℝ) * 2 / ε)) ^ 2 := by
        push_cast; ring
      rw [hrew] at hs_le
      have hpos : (0 : ℝ) ≤ 8 * C₀ * ((k : ℝ) / ε) := by positivity
      calc (s : ℝ) ≤ 8 * C₀ * ((k : ℝ) / ε) * (Real.log ((k : ℝ) * 2 / ε)) ^ 2 := hs_le
        _ ≤ 8 * C₀ * ((k : ℝ) / ε) * (4 * (Real.log ((k : ℝ) / ε)) ^ 2) :=
            mul_le_mul_of_nonneg_left hlog2 hpos
        _ = 32 * C₀ * ((k : ℝ) / ε) * (Real.log ((k : ℝ) / ε)) ^ 2 := by ring
    exact ⟨s, hs_le_n, inferInstance, hone, by exact_mod_cast hsc, hs_bound⟩

end SemiHomogeneousPartitionTesting

end Papers.arxiv_2403_18777
