module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Falvey, Heewon Hah, William
   Sheppard, Brian Sittinger, Rico Vicente, "Enumerating Diagonalizable Matrices over
   $\mathbb{Z}_{p^k}$", arXiv:2412.11358v1, https://arxiv.org/abs/2412.11358. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11358.Multiplicity

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.OfMap
import Mathlib.Tactic.FinCases

/-!
# Valuation Graph Equivalence Classes and Exact Class Counts

Formalization of the Section 9 valuation-graph class enumeration problem (as well as the
$n = 3$ and $n = 4$ classifications from Sections 6–7) of Falvey, Hah, Sheppard, Sittinger,
and Vicente, *Enumerating Diagonalizable Matrices over $\mathbb{Z}_{p^k}$*
(`arXiv:2412.11358v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Equivalence classes of valuation graphs**: `SameValuationGraphClass`,
  `sameValuationGraphClass_def`, `sameValuationGraphClass_equivalence`,
  `sameValuationGraphClassSetoid`, `sameValuationGraphClassSetoid_def`, `ValuationGraphClass`,
  `valuationGraphClass_def`, `valuationGraphClassMk`, `valuationGraphClassMk_def`,
  `valuationGraphClassMk_eq_iff`.
* **Rank normalization, finiteness, and diagonal realizability**: `normalizeValuationGraph`,
  `normalizeValuationGraph_def`, `normalizeValuationGraph_weight`,
  `normalizeValuationGraph_weight_lt`, `normalizeValuationGraph_weight_lt_max`,
  `sameValuationGraphClass_normalize`, `sameValuationGraphClass_iff_perm_normalize`,
  `instFintypeValuationGraphClass`, `valuationGraphClassCount`, `valuationGraphClassCount_def`,
  `exists_diagonalValuationGraph_in_class`.
* **Degree-weight multiset invariant**: `vertexWeightMultiset`, `vertexWeightMultiset_def`,
  `vertexWeightMultiset_eq_of_sameValuationGraphClass`.
* **Graph combinators and canonical representatives**: `constZeroGraph`, `constZeroGraph_def`,
  `joinShift`, `joinShift_def`, `repThree`, `repThree_def`, `repFour`, `repFour_def`, `repFive`,
  `repFive_def`, `vertexWeightMultiset_repFour_injective`,
  `exists_sameValuationGraphClass_repThree`, `exists_sameValuationGraphClass_repFour`,
  `vertexWeightMultiset_repFive_injective`, `exists_sameValuationGraphClass_repFive`.
* **Exact evaluations $a_2, a_3, a_4, a_5$**: `valuationGraphClassCount_two`,
  `valuationGraphClassCount_two_ne_three`, `valuationGraphClassCount_three`,
  `valuationGraphClassCount_four`, `valuationGraphClassCount_five`.

## Source correspondence

* Section 6 (`arXiv:2412.11358v1`, line 747): the two valuation graph classes for $3 \times 3$
  diagonal matrices with distinct diagonal entries (`repThree`, `valuationGraphClassCount_three`).
* Section 7 (`arXiv:2412.11358v1`, line 877, Table 3): the six valuation graph classes for
  $4 \times 4$ diagonal matrices with distinct diagonal entries (`repFour`,
  `valuationGraphClassCount_four`).
* Section 9 (`arXiv:2412.11358v1`, line 1005, Figure 4): equivalence classes of valuation graphs
  modulo automorphisms and order-preserving weight relabeling (`SameValuationGraphClass`,
  `ValuationGraphClass`, `normalizeValuationGraph`, `valuationGraphClassCount`,
  `exists_diagonalValuationGraph_in_class`), exact counts $a_2 = 1$, $a_4 = 6$, and $a_5 = 20$
  (`valuationGraphClassCount_two`, `valuationGraphClassCount_four`,
  `valuationGraphClassCount_five`).

## Formalization Notes

* Section 9 (`arXiv:2412.11358v1`, line 1005): asserts $a_2 = 3$ for the number of valuation
  graph classes corresponding to $2 \times 2$ diagonal matrices with distinct diagonal entries,
  whereas $a_2 = 1$ (`valuationGraphClassCount_two`, `valuationGraphClassCount_two_ne_three`),
  and $a_3 = 2$ (`valuationGraphClassCount_three`).
-/

@[expose] public section

namespace Papers.arxiv_2412_11358

/-! ### 1. Equivalence of Valuation Graphs, Normalization, and Realizability -/

section ClassDefinition

/-- Two valuation graphs `G₁, G₂ : ValuationGraph (Fin n)` belong to the same valuation graph
class if there exist a vertex permutation `σ` and a map `f : ℕ → ℕ` strictly increasing on
`distinctWeights G₁` such that `G₂.weight (σ u) (σ v) = f (G₁.weight u v)` for all `u ≠ v`. -/
def SameValuationGraphClass {n : ℕ} (G₁ G₂ : ValuationGraph (Fin n)) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (f : ℕ → ℕ),
    (∀ w₁ ∈ distinctWeights G₁, ∀ w₂ ∈ distinctWeights G₁, w₁ < w₂ → f w₁ < f w₂) ∧
      ∀ u v : Fin n, u ≠ v → G₂.weight (σ u) (σ v) = f (G₁.weight u v)

/-- Definitional unfolding of `SameValuationGraphClass`. -/
theorem sameValuationGraphClass_def {n : ℕ} (G₁ G₂ : ValuationGraph (Fin n)) :
    SameValuationGraphClass G₁ G₂ ↔
      ∃ (σ : Equiv.Perm (Fin n)) (f : ℕ → ℕ),
        (∀ w₁ ∈ distinctWeights G₁, ∀ w₂ ∈ distinctWeights G₁, w₁ < w₂ → f w₁ < f w₂) ∧
          ∀ u v : Fin n, u ≠ v → G₂.weight (σ u) (σ v) = f (G₁.weight u v) := Iff.rfl

private theorem distinctWeights_eq_image_of_perm {n : ℕ} {G₁ G₂ : ValuationGraph (Fin n)}
    {σ : Equiv.Perm (Fin n)} {f : ℕ → ℕ}
    (hw : ∀ u v : Fin n, u ≠ v → G₂.weight (σ u) (σ v) = f (G₁.weight u v)) :
    distinctWeights G₂ = (distinctWeights G₁).image f := by
  ext w; simp only [mem_distinctWeights_iff, Finset.mem_image]
  constructor
  · rintro ⟨u', v', huv', rfl⟩
    refine ⟨G₁.weight (σ⁻¹ u') (σ⁻¹ v'), ⟨σ⁻¹ u', σ⁻¹ v', σ⁻¹.injective.ne huv', rfl⟩, ?_⟩
    simpa [Equiv.Perm.inv_def] using (hw (σ⁻¹ u') (σ⁻¹ v') (σ⁻¹.injective.ne huv')).symm
  · rintro ⟨w', ⟨u, v, huv, rfl⟩, rfl⟩
    exact ⟨σ u, σ v, σ.injective.ne huv, hw u v huv⟩

private theorem injOn_of_strictMonoOn_distinctWeights {n : ℕ} {G : ValuationGraph (Fin n)}
    {f : ℕ → ℕ}
    (hf : ∀ w₁ ∈ distinctWeights G, ∀ w₂ ∈ distinctWeights G, w₁ < w₂ → f w₁ < f w₂) :
    Set.InjOn f (distinctWeights G) := by
  intro w₁ hw₁ w₂ hw₂ hfeq
  rcases lt_trichotomy w₁ w₂ with hlt | rfl | hgt
  · exact absurd hfeq (hf w₁ hw₁ w₂ hw₂ hlt).ne
  · rfl
  · exact absurd hfeq.symm (hf w₂ hw₂ w₁ hw₁ hgt).ne

/-- `SameValuationGraphClass` is an equivalence relation on `ValuationGraph (Fin n)`. -/
theorem sameValuationGraphClass_equivalence (n : ℕ) :
    Equivalence (@SameValuationGraphClass n) where
  refl _ := ⟨1, id, fun _ _ _ _ h ↦ h, fun _ _ _ ↦ rfl⟩
  symm := by
    rintro G₁ G₂ ⟨σ, f, hf, hw⟩
    classical
    have hdw := distinctWeights_eq_image_of_perm hw
    let g : ℕ → ℕ := fun w' ↦ if h : ∃ w ∈ distinctWeights G₁, f w = w' then h.choose else 0
    have hinj := injOn_of_strictMonoOn_distinctWeights hf
    have hg_cancel : ∀ w ∈ distinctWeights G₁, g (f w) = w := fun w hw_mem ↦ by
      change (if h : ∃ w₀ ∈ distinctWeights G₁, f w₀ = f w then h.choose else 0) = w
      split_ifs with h
      · exact hinj h.choose_spec.1 hw_mem h.choose_spec.2
      · exact absurd ⟨w, hw_mem, rfl⟩ h
    refine ⟨σ⁻¹, g, fun w₁' hw₁' w₂' hw₂' hlt' ↦ ?_, fun u' v' huv' ↦ ?_⟩
    · rw [hdw, Finset.mem_image] at hw₁' hw₂'
      rcases hw₁' with ⟨w₁, hw₁, rfl⟩; rcases hw₂' with ⟨w₂, hw₂, rfl⟩
      rw [hg_cancel w₁ hw₁, hg_cancel w₂ hw₂]
      rcases lt_trichotomy w₁ w₂ with hlt | rfl | hgt
      · exact hlt
      · exact absurd hlt' (lt_irrefl _)
      · exact absurd hlt' (not_lt_of_gt (hf w₂ hw₂ w₁ hw₁ hgt))
    · have hmem : G₁.weight (σ⁻¹ u') (σ⁻¹ v') ∈ distinctWeights G₁ :=
        (mem_distinctWeights_iff G₁).mpr ⟨σ⁻¹ u', σ⁻¹ v', σ⁻¹.injective.ne huv', rfl⟩
      have heq := hw (σ⁻¹ u') (σ⁻¹ v') (σ⁻¹.injective.ne huv')
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at heq
      rw [heq]; exact (hg_cancel _ hmem).symm
  trans := by
    rintro G₁ G₂ G₃ ⟨σ₁, f₁, hf₁, hw₁⟩ ⟨σ₂, f₂, hf₂, hw₂⟩
    have hdw := distinctWeights_eq_image_of_perm hw₁
    refine ⟨σ₂ * σ₁, f₂ ∘ f₁, fun w₁ hw₁_mem w₂ hw₂_mem hlt ↦ ?_, fun u v huv ↦ ?_⟩
    · exact hf₂ (f₁ w₁) (hdw ▸ Finset.mem_image_of_mem f₁ hw₁_mem)
        (f₁ w₂) (hdw ▸ Finset.mem_image_of_mem f₁ hw₂_mem) (hf₁ w₁ hw₁_mem w₂ hw₂_mem hlt)
    · simp only [Equiv.Perm.mul_apply, Function.comp_apply]
      rw [hw₂ (σ₁ u) (σ₁ v) (σ₁.injective.ne huv), hw₁ u v huv]

/-- Setoid on `ValuationGraph (Fin n)` induced by `SameValuationGraphClass`. -/
def sameValuationGraphClassSetoid (n : ℕ) : Setoid (ValuationGraph (Fin n)) :=
  ⟨SameValuationGraphClass, sameValuationGraphClass_equivalence n⟩

/-- Definitional unfolding of `(sameValuationGraphClassSetoid n).r`. -/
theorem sameValuationGraphClassSetoid_def (n : ℕ) :
    (sameValuationGraphClassSetoid n).r = SameValuationGraphClass := rfl

/-- Equivalence classes of valuation graphs on `Fin n` modulo vertex permutations and
strictly order-preserving weight relabelings. -/
def ValuationGraphClass (n : ℕ) : Type := Quotient (sameValuationGraphClassSetoid n)

/-- Definitional unfolding of `ValuationGraphClass`. -/
theorem valuationGraphClass_def (n : ℕ) :
    ValuationGraphClass n = Quotient (sameValuationGraphClassSetoid n) := rfl

/-- Canonical quotient projection into `ValuationGraphClass n`. -/
def valuationGraphClassMk {n : ℕ} (G : ValuationGraph (Fin n)) : ValuationGraphClass n :=
  Quotient.mk (sameValuationGraphClassSetoid n) G

/-- Definitional unfolding of `valuationGraphClassMk`. -/
theorem valuationGraphClassMk_def {n : ℕ} (G : ValuationGraph (Fin n)) :
    valuationGraphClassMk G = Quotient.mk (sameValuationGraphClassSetoid n) G := rfl

/-- Equality in `ValuationGraphClass n` via `SameValuationGraphClass`. -/
@[simp] theorem valuationGraphClassMk_eq_iff {n : ℕ} (G₁ G₂ : ValuationGraph (Fin n)) :
    valuationGraphClassMk G₁ = valuationGraphClassMk G₂ ↔ SameValuationGraphClass G₁ G₂ :=
  Quotient.eq (r := sameValuationGraphClassSetoid n)

private theorem rankWeight_monotone {n : ℕ} (G : ValuationGraph (Fin n)) :
    Monotone (fun w ↦ ((distinctWeights G).filter (· < w)).card) := fun _ _ hab ↦
  Finset.card_le_card fun _ hx ↦ by
    rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_of_lt_of_le hx.2 hab⟩

/-- Canonical weight-rank normalization of `G : ValuationGraph (Fin n)`, mapping each weight
`w` to `((distinctWeights G).filter (· < w)).card`. -/
def normalizeValuationGraph {n : ℕ} (G : ValuationGraph (Fin n)) : ValuationGraph (Fin n) where
  weight u v := ((distinctWeights G).filter (· < G.weight u v)).card
  weight_diag v := by rw [G.weight_diag]; simp
  weight_symm u v := by rw [G.weight_symm]
  ultrametric a b c hab hac hbc := by
    have hmono := rankWeight_monotone G
    rw [← hmono.map_min]; exact hmono (G.ultrametric hab hac hbc)

/-- Definitional unfolding of `normalizeValuationGraph`. -/
theorem normalizeValuationGraph_def {n : ℕ} (G : ValuationGraph (Fin n)) :
    (normalizeValuationGraph G).weight =
      fun u v ↦ ((distinctWeights G).filter (· < G.weight u v)).card := rfl

/-- Evaluation of `(normalizeValuationGraph G).weight`. -/
@[simp, grind =] theorem normalizeValuationGraph_weight {n : ℕ} (G : ValuationGraph (Fin n))
    (u v : Fin n) :
    (normalizeValuationGraph G).weight u v =
      ((distinctWeights G).filter (· < G.weight u v)).card := rfl

/-- Every off-diagonal weight of `normalizeValuationGraph G` is strictly less than `n - 1`. -/
theorem normalizeValuationGraph_weight_lt {n : ℕ} (G : ValuationGraph (Fin n))
    {u v : Fin n} (huv : u ≠ v) :
    (normalizeValuationGraph G).weight u v < n - 1 := by
  rw [normalizeValuationGraph_weight]
  have hmem : G.weight u v ∈ distinctWeights G :=
    (mem_distinctWeights_iff G).mpr ⟨u, v, huv, rfl⟩
  have hss : (distinctWeights G).filter (· < G.weight u v) ⊂ distinctWeights G :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ by
      have hmem' := heq ▸ hmem; rw [Finset.mem_filter] at hmem'; exact (lt_irrefl _) hmem'.2⟩
  have hle := card_distinctWeights_le G; rw [Fintype.card_fin] at hle
  exact lt_of_lt_of_le (Finset.card_lt_card hss) hle

/-- Every entry of `(normalizeValuationGraph G).weight` is strictly less than `max 1 (n - 1)`. -/
theorem normalizeValuationGraph_weight_lt_max {n : ℕ} (G : ValuationGraph (Fin n))
    (u v : Fin n) :
    (normalizeValuationGraph G).weight u v < max 1 (n - 1) := by
  by_cases huv : u = v
  · subst huv; rw [ValuationGraph.weight_self]
    exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (n - 1))
  · exact lt_of_lt_of_le (normalizeValuationGraph_weight_lt G huv) (le_max_right 1 (n - 1))

/-- Every valuation graph `G` lies in the same class as `normalizeValuationGraph G`. -/
theorem sameValuationGraphClass_normalize {n : ℕ} (G : ValuationGraph (Fin n)) :
    SameValuationGraphClass G (normalizeValuationGraph G) := by
  refine ⟨1, fun w ↦ ((distinctWeights G).filter (· < w)).card, fun w₁ hw₁ w₂ hw₂ hlt ↦ ?_,
    fun _ _ _ ↦ rfl⟩
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hlt⟩, fun heq ↦ ?_⟩)
  have hmem : w₁ ∈ (distinctWeights G).filter (· < w₂) := Finset.mem_filter.mpr ⟨hw₁, hlt⟩
  rw [← heq, Finset.mem_filter] at hmem; exact (lt_irrefl _) hmem.2

/-- Two valuation graphs lie in the same class if and only if their weight-rank normalizations
are isomorphic via a vertex permutation. -/
theorem sameValuationGraphClass_iff_perm_normalize {n : ℕ} (G₁ G₂ : ValuationGraph (Fin n)) :
    SameValuationGraphClass G₁ G₂ ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ u v : Fin n, u ≠ v →
        (normalizeValuationGraph G₂).weight (σ u) (σ v) =
          (normalizeValuationGraph G₁).weight u v := by
  constructor
  · rintro ⟨σ, f, hf, hw⟩
    refine ⟨σ, fun u v huv ↦ ?_⟩
    have hdw := distinctWeights_eq_image_of_perm hw
    have hinj := injOn_of_strictMonoOn_distinctWeights hf
    rw [normalizeValuationGraph_weight, normalizeValuationGraph_weight, hw u v huv, hdw]
    have hmem_uv : G₁.weight u v ∈ distinctWeights G₁ :=
      (mem_distinctWeights_iff G₁).mpr ⟨u, v, huv, rfl⟩
    have hfilt : ((distinctWeights G₁).image f).filter (· < f (G₁.weight u v)) =
        ((distinctWeights G₁).filter (· < G₁.weight u v)).image f := by
      ext y; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨w, hw_mem, rfl⟩, hlt⟩
        refine ⟨w, ⟨hw_mem, ?_⟩, rfl⟩
        rcases lt_trichotomy w (G₁.weight u v) with h | heq | hgt
        · exact h
        · rw [heq] at hlt; exact absurd hlt (lt_irrefl _)
        · exact absurd hlt (not_lt_of_gt (hf _ hmem_uv _ hw_mem hgt))
      · rintro ⟨w, ⟨hw_mem, hlt⟩, rfl⟩
        exact ⟨⟨w, hw_mem, rfl⟩, hf w hw_mem _ hmem_uv hlt⟩
    rw [hfilt]; exact Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))
  · rintro ⟨σ, hσ⟩
    exact (sameValuationGraphClass_equivalence n).trans
      ((sameValuationGraphClass_equivalence n).trans (sameValuationGraphClass_normalize G₁)
        ⟨σ, id, fun _ _ _ _ h ↦ h, hσ⟩)
      ((sameValuationGraphClass_equivalence n).symm (sameValuationGraphClass_normalize G₂))

/-- `ValuationGraphClass n` is finite for every `n : ℕ`. -/
noncomputable instance instFintypeValuationGraphClass (n : ℕ) :
    Fintype (ValuationGraphClass n) := by
  classical
  let W :=
    {w : Fin n → Fin n → Fin (max 1 (n - 1)) //
      (∀ v, (w v v : ℕ) = 0) ∧ (∀ u v, w u v = w v u) ∧
      (∀ a b c, a ≠ b → a ≠ c → b ≠ c → min (w a b : ℕ) (w a c : ℕ) ≤ (w b c : ℕ))}
  let toGraph : W → ValuationGraph (Fin n) := fun w ↦
    { weight := fun u v ↦ (w.1 u v : ℕ), weight_diag := w.2.1
      weight_symm := fun u v ↦ congrArg Fin.val (w.2.2.1 u v)
      ultrametric := fun _ _ _ hab hac hbc ↦ w.2.2.2 _ _ _ hab hac hbc }
  let φ : W → ValuationGraphClass n :=
    fun w ↦ Quotient.mk (sameValuationGraphClassSetoid n) (toGraph w)
  refine Fintype.ofSurjective φ fun c ↦ ?_
  obtain ⟨G, rfl⟩ := Quotient.exists_rep c
  let N := normalizeValuationGraph G
  let w : W := ⟨fun u v ↦ ⟨N.weight u v, normalizeValuationGraph_weight_lt_max G u v⟩,
    fun v ↦ N.weight_diag v, fun u v ↦ Fin.ext (N.weight_symm u v),
    fun _ _ _ hab hac hbc ↦ N.ultrametric hab hac hbc⟩
  refine ⟨w, ?_⟩
  have hNw : toGraph w = N := by ext u v; rfl
  change Quotient.mk (sameValuationGraphClassSetoid n) (toGraph w) =
    Quotient.mk (sameValuationGraphClassSetoid n) G
  rw [hNw]; exact (Quotient.sound (sameValuationGraphClass_normalize G)).symm

/-- Number `a_n` of equivalence classes of valuation graphs on `Fin n`. -/
noncomputable def valuationGraphClassCount (n : ℕ) : ℕ := Fintype.card (ValuationGraphClass n)

/-- Definitional unfolding of `valuationGraphClassCount`. -/
theorem valuationGraphClassCount_def (n : ℕ) :
    valuationGraphClassCount n = Fintype.card (ValuationGraphClass n) := rfl

/-- Realizability bridge: whenever `p` is prime with `n ≤ p` and `max 1 (n - 1) ≤ k`, every
valuation graph `G : ValuationGraph (Fin n)` lies in the same class as
`diagonalValuationGraph lam hlam` for some injective tuple `lam : Fin n → ZMod (p ^ k)`. -/
theorem exists_diagonalValuationGraph_in_class (n p k : ℕ) [Fact p.Prime]
    (hn : n ≤ p) (hk : max 1 (n - 1) ≤ k) (G : ValuationGraph (Fin n)) :
    ∃ (lam : Fin n → ZMod (p ^ k)) (hlam : Function.Injective lam),
      SameValuationGraphClass G (diagonalValuationGraph lam hlam) ∧
        (Quotient.mk (sameValuationGraphClassSetoid n) G : ValuationGraphClass n) =
          Quotient.mk (sameValuationGraphClassSetoid n) (diagonalValuationGraph lam hlam) := by
  let N := normalizeValuationGraph G
  obtain ⟨lam, hlam, hreal⟩ := nonempty_valuationRealizations_of_card_le_prime N p k
    (by simpa using hn) fun u v _ ↦ lt_of_lt_of_le (normalizeValuationGraph_weight_lt_max G u v) hk
  have hdiag : diagonalValuationGraph lam hlam = N := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · rw [diagonalValuationGraph_weight_of_ne hlam huv, hreal u v huv]
  have hsame : SameValuationGraphClass G (diagonalValuationGraph lam hlam) := by
    rw [hdiag]; exact sameValuationGraphClass_normalize G
  exact ⟨lam, hlam, hsame, Quotient.sound hsame⟩

end ClassDefinition

/-! ### 2. Vertex Degree-Weight Multiset Invariant -/

section VertexWeightMultiset

/-- The `SameValuationGraphClass`-invariant multiset of vertex degree-weight multisets of
`normalizeValuationGraph G`. -/
def vertexWeightMultiset {n : ℕ} (G : ValuationGraph (Fin n)) : Multiset (Multiset ℕ) :=
  (Finset.univ : Finset (Fin n)).val.map fun u ↦
    ((Finset.univ : Finset (Fin n)).erase u).val.map fun v ↦
      (normalizeValuationGraph G).weight u v

/-- Definitional unfolding of `vertexWeightMultiset`. -/
theorem vertexWeightMultiset_def {n : ℕ} (G : ValuationGraph (Fin n)) :
    vertexWeightMultiset G =
      (Finset.univ : Finset (Fin n)).val.map fun u ↦
        ((Finset.univ : Finset (Fin n)).erase u).val.map fun v ↦
          (normalizeValuationGraph G).weight u v := rfl

/-- `vertexWeightMultiset` is invariant under `SameValuationGraphClass`. -/
theorem vertexWeightMultiset_eq_of_sameValuationGraphClass {n : ℕ}
    {G₁ G₂ : ValuationGraph (Fin n)} (h : SameValuationGraphClass G₁ G₂) :
    vertexWeightMultiset G₁ = vertexWeightMultiset G₂ := by
  obtain ⟨σ, hσ⟩ := (sameValuationGraphClass_iff_perm_normalize G₁ G₂).mp h
  rw [vertexWeightMultiset_def, vertexWeightMultiset_def]
  have hinner : ∀ u : Fin n,
      ((Finset.univ : Finset (Fin n)).erase u).val.map
          (fun v ↦ (normalizeValuationGraph G₁).weight u v) =
        ((Finset.univ : Finset (Fin n)).erase (σ u)).val.map
          (fun v' ↦ (normalizeValuationGraph G₂).weight (σ u) v') := fun u ↦ by
    refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.nodup _) (Finset.nodup _)
      (fun v _ ↦ σ v) (fun v hv ↦ by
        rw [Finset.mem_val, Finset.mem_erase] at hv ⊢
        exact ⟨σ.injective.ne hv.1, Finset.mem_univ _⟩)
      (fun _ _ _ _ heq ↦ σ.injective heq)
      (fun v' hv' ↦ by
        rw [Finset.mem_val, Finset.mem_erase] at hv'
        refine ⟨σ⁻¹ v', ?_, by simp⟩
        rw [Finset.mem_val, Finset.mem_erase]
        exact ⟨fun heq ↦ hv'.1 (by rw [← heq]; simp [Equiv.Perm.inv_def]), Finset.mem_univ _⟩)
      (fun v hv ↦ by
        rw [Finset.mem_val, Finset.mem_erase] at hv; exact (hσ u v hv.1.symm).symm)
  refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.nodup _) (Finset.nodup _)
    (fun u _ ↦ σ u) (fun _ _ ↦ Finset.mem_val.mpr (Finset.mem_univ _))
    (fun _ _ _ _ heq ↦ σ.injective heq)
    (fun u' _ ↦ ⟨σ⁻¹ u', Finset.mem_val.mpr (Finset.mem_univ _), by simp⟩)
    (fun u _ ↦ hinner u)

end VertexWeightMultiset

/-! ### 3. Graph Combinators and Canonical Representatives -/

section CanonicalReps

/-- All-zero valuation graph on `Fin n`. -/
def constZeroGraph (n : ℕ) : ValuationGraph (Fin n) where
  weight _ _ := 0
  weight_diag _ := rfl
  weight_symm _ _ := rfl
  ultrametric _ _ _ _ _ _ := le_rfl

/-- Definitional unfolding of `constZeroGraph`. -/
theorem constZeroGraph_def (n : ℕ) : (constZeroGraph n).weight = fun _ _ ↦ 0 := rfl

private theorem distinctWeights_constZeroGraph_one : distinctWeights (constZeroGraph 1) = ∅ := by
  ext w; simp only [mem_distinctWeights_iff, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro u v huv; exact absurd (Subsingleton.elim u v) huv

private theorem distinctWeights_constZeroGraph {n : ℕ} (hn : 2 ≤ n) :
    distinctWeights (constZeroGraph n) = {0} := by
  ext w; rw [mem_distinctWeights_iff, Finset.mem_singleton]
  exact ⟨fun ⟨_, _, _, h⟩ ↦ h.symm,
    fun h ↦ h ▸ ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], rfl⟩⟩

/-- Disjoint union of `G₁` and `G₂` on `Fin (n₁ + n₂)` with affine weight maps
`w ↦ a₁ * w + b₁` on `G₁`, `w ↦ a₂ * w + b₂` on `G₂`, and `0` on cross edges. -/
def joinShift {n₁ n₂ : ℕ} (G₁ : ValuationGraph (Fin n₁))
    (G₂ : ValuationGraph (Fin n₂)) (a₁ b₁ a₂ b₂ : ℕ) : ValuationGraph (Fin (n₁ + n₂)) where
  weight u v :=
    if u = v then 0
    else if hu : u.1 < n₁ then
      if hv : v.1 < n₁ then a₁ * G₁.weight ⟨u.1, hu⟩ ⟨v.1, hv⟩ + b₁ else 0
    else if hv : v.1 < n₁ then 0
      else a₂ * G₂.weight ⟨u.1 - n₁, by omega⟩ ⟨v.1 - n₁, by omega⟩ + b₂
  weight_diag v := by simp
  weight_symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, Ne.symm huv, ↓reduceIte]
      by_cases hu : u.1 < n₁ <;> by_cases hv : v.1 < n₁ <;> simp only [hu, hv, ↓reduceDIte]
      · rw [G₁.weight_symm]
      · rw [G₂.weight_symm]
  ultrametric a b c hab hac hbc := by
    simp only [hab, hac, hbc, ↓reduceIte]
    by_cases ha : a.1 < n₁ <;> by_cases hb : b.1 < n₁ <;> by_cases hc : c.1 < n₁ <;>
      simp only [ha, hb, hc, ↓reduceDIte, min_zero, zero_min, zero_le]
    · have hab' : (⟨a.1, ha⟩ : Fin n₁) ≠ ⟨b.1, hb⟩ := fun h ↦ hab (Fin.ext (by simp_all))
      have hac' : (⟨a.1, ha⟩ : Fin n₁) ≠ ⟨c.1, hc⟩ := fun h ↦ hac (Fin.ext (by simp_all))
      have hbc' : (⟨b.1, hb⟩ : Fin n₁) ≠ ⟨c.1, hc⟩ := fun h ↦ hbc (Fin.ext (by simp_all))
      have hm : Monotone (fun w ↦ a₁ * w + b₁) :=
        fun _ _ h ↦ Nat.add_le_add_right (Nat.mul_le_mul_left a₁ h) b₁
      rw [← hm.map_min]; exact hm (G₁.ultrametric hab' hac' hbc')
    · have hab' : (⟨a.1 - n₁, by omega⟩ : Fin n₂) ≠ ⟨b.1 - n₁, by omega⟩ := fun h ↦ by
        have : a.1 - n₁ = b.1 - n₁ := by simpa [Fin.ext_iff] using h
        exact hab (Fin.ext (by omega))
      have hac' : (⟨a.1 - n₁, by omega⟩ : Fin n₂) ≠ ⟨c.1 - n₁, by omega⟩ := fun h ↦ by
        have : a.1 - n₁ = c.1 - n₁ := by simpa [Fin.ext_iff] using h
        exact hac (Fin.ext (by omega))
      have hbc' : (⟨b.1 - n₁, by omega⟩ : Fin n₂) ≠ ⟨c.1 - n₁, by omega⟩ := fun h ↦ by
        have : b.1 - n₁ = c.1 - n₁ := by simpa [Fin.ext_iff] using h
        exact hbc (Fin.ext (by omega))
      have hm : Monotone (fun w ↦ a₂ * w + b₂) :=
        fun _ _ h ↦ Nat.add_le_add_right (Nat.mul_le_mul_left a₂ h) b₂
      rw [← hm.map_min]; exact hm (G₂.ultrametric hab' hac' hbc')

/-- Definitional unfolding of `joinShift`. -/
theorem joinShift_def {n₁ n₂ : ℕ} (G₁ : ValuationGraph (Fin n₁))
    (G₂ : ValuationGraph (Fin n₂)) (a₁ b₁ a₂ b₂ : ℕ) :
    (joinShift G₁ G₂ a₁ b₁ a₂ b₂).weight = fun u v ↦
      if u = v then 0
      else if hu : u.1 < n₁ then
        if hv : v.1 < n₁ then a₁ * G₁.weight ⟨u.1, hu⟩ ⟨v.1, hv⟩ + b₁ else 0
      else if hv : v.1 < n₁ then 0
        else a₂ * G₂.weight ⟨u.1 - n₁, by omega⟩ ⟨v.1 - n₁, by omega⟩ + b₂ := rfl

private theorem distinctWeights_joinShift {n₁ n₂ : ℕ}
    (G₁ : ValuationGraph (Fin n₁)) (G₂ : ValuationGraph (Fin n₂))
    (a₁ b₁ a₂ b₂ : ℕ) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    distinctWeights (joinShift G₁ G₂ a₁ b₁ a₂ b₂) =
      insert 0 ((distinctWeights G₁).image (fun w ↦ a₁ * w + b₁) ∪
        (distinctWeights G₂).image (fun w ↦ a₂ * w + b₂)) := by
  ext w; simp only [mem_distinctWeights_iff, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    by_cases hu : u.1 < n₁ <;> by_cases hv : v.1 < n₁
    · right; left; exact ⟨G₁.weight ⟨u.1, hu⟩ ⟨v.1, hv⟩,
        ⟨⟨u.1, hu⟩, ⟨v.1, hv⟩, fun h ↦ huv (Fin.ext (by simp_all)), rfl⟩,
        by simp [joinShift_def, huv, hu, hv]⟩
    · left; simp [joinShift_def, huv, hu, hv]
    · left; simp [joinShift_def, huv, hu, hv]
    · right; right; have : n₁ ≤ u.1 := not_lt.mp hu; have : n₁ ≤ v.1 := not_lt.mp hv
      refine ⟨G₂.weight ⟨u.1 - n₁, by omega⟩ ⟨v.1 - n₁, by omega⟩,
        ⟨⟨u.1 - n₁, by omega⟩, ⟨v.1 - n₁, by omega⟩, fun h ↦ by
          have : u.1 - n₁ = v.1 - n₁ := by simpa [Fin.ext_iff] using h
          exact huv (Fin.ext (by omega)), rfl⟩, by simp [joinShift_def, huv, hu, hv]⟩
  · rintro (rfl | ⟨w₀, ⟨a, b, hab, rfl⟩, rfl⟩ | ⟨w₀, ⟨a, b, hab, rfl⟩, rfl⟩)
    · have huv : (⟨0, by omega⟩ : Fin (n₁ + n₂)) ≠ ⟨n₁, by omega⟩ := by simp [Fin.ext_iff]; omega
      have h0 : (⟨0, by omega⟩ : Fin (n₁ + n₂)).1 < n₁ := by dsimp; omega
      have h1 : ¬ (⟨n₁, by omega⟩ : Fin (n₁ + n₂)).1 < n₁ := by dsimp; omega
      exact ⟨⟨0, by omega⟩, ⟨n₁, by omega⟩, huv, by simp [joinShift_def, huv, h0]⟩
    · have huv : (⟨a.1, by omega⟩ : Fin (n₁ + n₂)) ≠ ⟨b.1, by omega⟩ := fun h ↦
        hab (Fin.ext (by simp_all))
      exact ⟨⟨a.1, by omega⟩, ⟨b.1, by omega⟩, huv, by simp [joinShift_def, huv, a.2, b.2]⟩
    · have huv : (⟨n₁ + a.1, by omega⟩ : Fin (n₁ + n₂)) ≠ ⟨n₁ + b.1, by omega⟩ := fun h ↦ by
        have : n₁ + a.1 = n₁ + b.1 := by simpa [Fin.ext_iff] using h
        exact hab (Fin.ext (by omega))
      have hge1 : ¬ (⟨n₁ + a.1, by omega⟩ : Fin (n₁ + n₂)).1 < n₁ := by dsimp; omega
      have hge2 : ¬ (⟨n₁ + b.1, by omega⟩ : Fin (n₁ + n₂)).1 < n₁ := by dsimp; omega
      exact ⟨⟨n₁ + a.1, by omega⟩, ⟨n₁ + b.1, by omega⟩, huv,
        by simp [joinShift_def, huv, hge1, hge2]⟩

private theorem normalizeValuationGraph_eq_self_of_distinctWeights_eq_range {n m : ℕ}
    (G : ValuationGraph (Fin n)) (hdw : distinctWeights G = Finset.range m) :
    normalizeValuationGraph G = G := by
  ext u v; by_cases huv : u = v
  · subst huv; simp
  · have hmem : G.weight u v ∈ distinctWeights G :=
      (mem_distinctWeights_iff G).mpr ⟨u, v, huv, rfl⟩
    rw [hdw, Finset.mem_range] at hmem; rw [normalizeValuationGraph_weight, hdw]
    have hfilt : (Finset.range m).filter (· < G.weight u v) = Finset.range (G.weight u v) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, Finset.card_range]

/-- Canonical representatives for the `2` valuation graph classes on `Fin 3`. -/
def repThree (i : Fin 2) : ValuationGraph (Fin 3) :=
  match i.1 with
  | 0 => constZeroGraph 3
  | _ => joinShift (constZeroGraph 2) (constZeroGraph 1) 1 1 0 0

/-- Definitional unfolding of `repThree`. -/
theorem repThree_def (i : Fin 2) :
    repThree i = match i.1 with
      | 0 => constZeroGraph 3
      | _ => joinShift (constZeroGraph 2) (constZeroGraph 1) 1 1 0 0 := rfl

/-- Canonical representatives for the `6` valuation graph classes on `Fin 4`. -/
def repFour (i : Fin 6) : ValuationGraph (Fin 4) :=
  match i.1 with
  | 0 => constZeroGraph 4
  | 1 => joinShift (constZeroGraph 2) (constZeroGraph 2) 1 1 0 0
  | 2 => joinShift (constZeroGraph 2) (constZeroGraph 2) 1 1 1 1
  | 3 => joinShift (constZeroGraph 2) (constZeroGraph 2) 1 1 1 2
  | 4 => joinShift (repThree 0) (constZeroGraph 1) 1 1 0 0
  | _ => joinShift (repThree 1) (constZeroGraph 1) 1 1 0 0

/-- Definitional unfolding of `repFour`. -/
theorem repFour_def (i : Fin 6) :
    repFour i = match i.1 with
      | 0 => constZeroGraph 4
      | 1 => joinShift (constZeroGraph 2) (constZeroGraph 2) 1 1 0 0
      | 2 => joinShift (constZeroGraph 2) (constZeroGraph 2) 1 1 1 1
      | 3 => joinShift (constZeroGraph 2) (constZeroGraph 2) 1 1 1 2
      | 4 => joinShift (repThree 0) (constZeroGraph 1) 1 1 0 0
      | _ => joinShift (repThree 1) (constZeroGraph 1) 1 1 0 0 := rfl

/-- Canonical representatives for the `20` valuation graph classes on `Fin 5`. -/
def repFive (i : Fin 20) : ValuationGraph (Fin 5) :=
  match i.1 with
  | 0 => constZeroGraph 5
  | 1 => joinShift (constZeroGraph 2) (constZeroGraph 3) 1 1 0 0
  | 2 => joinShift (constZeroGraph 2) (repThree 1) 1 1 1 0
  | 3 => joinShift (constZeroGraph 2) (repThree 1) 1 1 2 0
  | 4 => joinShift (repThree 0) (constZeroGraph 2) 1 1 0 0
  | 5 => joinShift (repThree 1) (constZeroGraph 2) 1 1 0 0
  | 6 => joinShift (repFour 0) (constZeroGraph 1) 1 1 0 0
  | 7 => joinShift (repFour 1) (constZeroGraph 1) 1 1 0 0
  | 8 => joinShift (repFour 2) (constZeroGraph 1) 1 1 0 0
  | 9 => joinShift (repFour 3) (constZeroGraph 1) 1 1 0 0
  | 10 => joinShift (repFour 4) (constZeroGraph 1) 1 1 0 0
  | 11 => joinShift (repFour 5) (constZeroGraph 1) 1 1 0 0
  | 12 => joinShift (repThree 0) (constZeroGraph 2) 1 2 1 1
  | 13 => joinShift (repThree 0) (constZeroGraph 2) 1 1 1 1
  | 14 => joinShift (repThree 0) (constZeroGraph 2) 1 1 1 2
  | 15 => joinShift (repThree 1) (constZeroGraph 2) 1 2 1 1
  | 16 => joinShift (repThree 1) (constZeroGraph 2) 1 1 1 1
  | 17 => joinShift (repThree 1) (constZeroGraph 2) 2 1 1 2
  | 18 => joinShift (repThree 1) (constZeroGraph 2) 1 1 1 2
  | _ => joinShift (repThree 1) (constZeroGraph 2) 1 1 1 3

/-- Definitional unfolding of `repFive`. -/
theorem repFive_def (i : Fin 20) :
    repFive i = match i.1 with
      | 0 => constZeroGraph 5
      | 1 => joinShift (constZeroGraph 2) (constZeroGraph 3) 1 1 0 0
      | 2 => joinShift (constZeroGraph 2) (repThree 1) 1 1 1 0
      | 3 => joinShift (constZeroGraph 2) (repThree 1) 1 1 2 0
      | 4 => joinShift (repThree 0) (constZeroGraph 2) 1 1 0 0
      | 5 => joinShift (repThree 1) (constZeroGraph 2) 1 1 0 0
      | 6 => joinShift (repFour 0) (constZeroGraph 1) 1 1 0 0
      | 7 => joinShift (repFour 1) (constZeroGraph 1) 1 1 0 0
      | 8 => joinShift (repFour 2) (constZeroGraph 1) 1 1 0 0
      | 9 => joinShift (repFour 3) (constZeroGraph 1) 1 1 0 0
      | 10 => joinShift (repFour 4) (constZeroGraph 1) 1 1 0 0
      | 11 => joinShift (repFour 5) (constZeroGraph 1) 1 1 0 0
      | 12 => joinShift (repThree 0) (constZeroGraph 2) 1 2 1 1
      | 13 => joinShift (repThree 0) (constZeroGraph 2) 1 1 1 1
      | 14 => joinShift (repThree 0) (constZeroGraph 2) 1 1 1 2
      | 15 => joinShift (repThree 1) (constZeroGraph 2) 1 2 1 1
      | 16 => joinShift (repThree 1) (constZeroGraph 2) 1 1 1 1
      | 17 => joinShift (repThree 1) (constZeroGraph 2) 2 1 1 2
      | 18 => joinShift (repThree 1) (constZeroGraph 2) 1 1 1 2
      | _ => joinShift (repThree 1) (constZeroGraph 2) 1 1 1 3 := rfl

end CanonicalReps

/-! ### 4. Distinctness of Canonical Representatives via `vertexWeightMultiset` -/

section Distinctness

private theorem distinctWeights_repThree (i : Fin 2) :
    distinctWeights (repThree i) =
      match i.1 with | 0 => Finset.range 1 | _ => Finset.range 2 := by
  fin_cases i <;> simp only [repThree]
  · rw [distinctWeights_constZeroGraph (n := 3) (by decide)]; rfl
  · rw [distinctWeights_joinShift (n₁ := 2) (n₂ := 1) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_constZeroGraph (by decide), distinctWeights_constZeroGraph_one]; decide

private theorem distinctWeights_repFour (i : Fin 6) :
    distinctWeights (repFour i) =
      match i.1 with
      | 0 => Finset.range 1 | 1 => Finset.range 2 | 2 => Finset.range 2
      | 3 => Finset.range 3 | 4 => Finset.range 2 | _ => Finset.range 3 := by
  fin_cases i <;> simp only [repFour]
  · rw [distinctWeights_constZeroGraph (n := 4) (by decide)]; rfl
  · rw [distinctWeights_joinShift (n₁ := 2) (n₂ := 2) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_constZeroGraph (by decide)]; decide
  · rw [distinctWeights_joinShift (n₁ := 2) (n₂ := 2) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_constZeroGraph (by decide)]; decide
  · rw [distinctWeights_joinShift (n₁ := 2) (n₂ := 2) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_constZeroGraph (by decide)]; decide
  · rw [distinctWeights_joinShift (n₁ := 3) (n₂ := 1) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_repThree, distinctWeights_constZeroGraph_one]; decide
  · rw [distinctWeights_joinShift (n₁ := 3) (n₂ := 1) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_repThree, distinctWeights_constZeroGraph_one]; decide

private theorem distinctWeights_repFive (i : Fin 20) :
    distinctWeights (repFive i) =
      match i.1 with
      | 0 => Finset.range 1 | 1 => Finset.range 2 | 2 => Finset.range 2
      | 3 => Finset.range 3 | 4 => Finset.range 2 | 5 => Finset.range 3
      | 6 => Finset.range 2 | 7 => Finset.range 3 | 8 => Finset.range 3
      | 9 => Finset.range 4 | 10 => Finset.range 3 | 11 => Finset.range 4
      | 12 => Finset.range 3 | 13 => Finset.range 2 | 14 => Finset.range 3
      | 15 => Finset.range 4 | 16 => Finset.range 3 | 17 => Finset.range 4
      | 18 => Finset.range 3 | _ => Finset.range 4 := by
  fin_cases i <;> simp only [repFive]
  · rw [distinctWeights_constZeroGraph (n := 5) (by decide)]; rfl
  · rw [distinctWeights_joinShift (n₁ := 2) (n₂ := 3) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_constZeroGraph (by decide), distinctWeights_constZeroGraph (by decide)]
    decide
  · rw [distinctWeights_joinShift (n₁ := 2) (n₂ := 3) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_constZeroGraph (by decide), distinctWeights_repThree]; decide
  · rw [distinctWeights_joinShift (n₁ := 2) (n₂ := 3) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_constZeroGraph (by decide), distinctWeights_repThree]; decide
  · rw [distinctWeights_joinShift (n₁ := 3) (n₂ := 2) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_repThree, distinctWeights_constZeroGraph (by decide)]; decide
  · rw [distinctWeights_joinShift (n₁ := 3) (n₂ := 2) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_repThree, distinctWeights_constZeroGraph (by decide)]; decide
  · rw [distinctWeights_joinShift (n₁ := 4) (n₂ := 1) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_repFour, distinctWeights_constZeroGraph_one]; decide
  · rw [distinctWeights_joinShift (n₁ := 4) (n₂ := 1) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_repFour, distinctWeights_constZeroGraph_one]; decide
  · rw [distinctWeights_joinShift (n₁ := 4) (n₂ := 1) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_repFour, distinctWeights_constZeroGraph_one]; decide
  · rw [distinctWeights_joinShift (n₁ := 4) (n₂ := 1) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_repFour, distinctWeights_constZeroGraph_one]; decide
  · rw [distinctWeights_joinShift (n₁ := 4) (n₂ := 1) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_repFour, distinctWeights_constZeroGraph_one]; decide
  · rw [distinctWeights_joinShift (n₁ := 4) (n₂ := 1) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_repFour, distinctWeights_constZeroGraph_one]; decide
  · rw [distinctWeights_joinShift (n₁ := 3) (n₂ := 2) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_repThree, distinctWeights_constZeroGraph (by decide)]; decide
  · rw [distinctWeights_joinShift (n₁ := 3) (n₂ := 2) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_repThree, distinctWeights_constZeroGraph (by decide)]; decide
  · rw [distinctWeights_joinShift (n₁ := 3) (n₂ := 2) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_repThree, distinctWeights_constZeroGraph (by decide)]; decide
  · rw [distinctWeights_joinShift (n₁ := 3) (n₂ := 2) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_repThree, distinctWeights_constZeroGraph (by decide)]; decide
  · rw [distinctWeights_joinShift (n₁ := 3) (n₂ := 2) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_repThree, distinctWeights_constZeroGraph (by decide)]; decide
  · rw [distinctWeights_joinShift (n₁ := 3) (n₂ := 2) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_repThree, distinctWeights_constZeroGraph (by decide)]; decide
  · rw [distinctWeights_joinShift (n₁ := 3) (n₂ := 2) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_repThree, distinctWeights_constZeroGraph (by decide)]; decide
  · rw [distinctWeights_joinShift (n₁ := 3) (n₂ := 2) _ _ _ _ _ _ (by decide) (by decide),
      distinctWeights_repThree, distinctWeights_constZeroGraph (by decide)]; decide

private theorem normalize_repThree (i : Fin 2) :
    normalizeValuationGraph (repThree i) = repThree i := by
  fin_cases i <;>
    exact normalizeValuationGraph_eq_self_of_distinctWeights_eq_range _ (distinctWeights_repThree _)

private theorem normalize_repFour (i : Fin 6) :
    normalizeValuationGraph (repFour i) = repFour i := by
  fin_cases i <;>
    exact normalizeValuationGraph_eq_self_of_distinctWeights_eq_range _ (distinctWeights_repFour _)

private theorem normalize_repFive (i : Fin 20) :
    normalizeValuationGraph (repFive i) = repFive i := by
  fin_cases i <;>
    exact normalizeValuationGraph_eq_self_of_distinctWeights_eq_range _ (distinctWeights_repFive _)

private def degCode (m : Multiset ℕ) : ℕ := (m.map (fun w ↦ 10 ^ w)).sum

private theorem count_degCode_vertexWeightMultiset {n : ℕ} (G : ValuationGraph (Fin n))
    (hnorm : normalizeValuationGraph G = G) (k : ℕ) :
    ((vertexWeightMultiset G).map degCode).count k =
      ((Finset.univ : Finset (Fin n)).filter fun u ↦
        k = ∑ v ∈ (Finset.univ : Finset (Fin n)).erase u, 10 ^ G.weight u v).card := by
  rw [vertexWeightMultiset_def, hnorm, Multiset.map_map, Multiset.count_map,
    Finset.card_def, Finset.filter_val]
  congr 2; ext u; simp only [Function.comp_apply, degCode, Multiset.map_map]; rfl

private def sigList {n : ℕ} (keys : List ℕ) (G : ValuationGraph (Fin n)) : List ℕ :=
  keys.map fun k ↦ ((vertexWeightMultiset G).map degCode).count k

private theorem sigList_eq_of_sameValuationGraphClass {n : ℕ} (keys : List ℕ)
    {G₁ G₂ : ValuationGraph (Fin n)} (h : SameValuationGraphClass G₁ G₂) :
    sigList keys G₁ = sigList keys G₂ := by
  simp only [sigList, vertexWeightMultiset_eq_of_sameValuationGraphClass h]

private theorem sigThree_eval (i : Fin 2) :
    sigList [2] (repThree i) = match i.1 with | 0 => [3] | _ => [1] := by
  simp only [sigList, List.map_cons, List.map_nil,
    count_degCode_vertexWeightMultiset (repThree i) (normalize_repThree i)]
  fin_cases i <;> decide

private def targetFour (i : Fin 6) : List ℕ :=
  match i.1 with
  | 0 => [4, 0, 0] | 1 => [2, 2, 0] | 2 => [0, 4, 0]
  | 3 => [0, 2, 0] | 4 => [1, 0, 3] | _ => [1, 0, 1]

private theorem sigFour_eval (i : Fin 6) :
    sigList [3, 12, 21] (repFour i) = targetFour i := by
  simp only [sigList, List.map_cons, List.map_nil,
    count_degCode_vertexWeightMultiset (repFour i) (normalize_repFour i)]
  fin_cases i <;> decide

private def targetFive (i : Fin 20) : List ℕ :=
  match i.1 with
  | 0 => [5, 0, 0, 0, 0, 0, 0, 0, 0, 0] | 1 => [3, 2, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2 => [1, 4, 0, 0, 0, 0, 0, 0, 0, 0] | 3 => [1, 2, 2, 0, 0, 0, 0, 0, 0, 0]
  | 4 => [2, 0, 0, 0, 3, 0, 0, 0, 0, 0] | 5 => [2, 0, 0, 0, 1, 2, 0, 0, 0, 0]
  | 6 => [1, 0, 0, 0, 0, 0, 0, 4, 0, 0] | 7 => [1, 0, 0, 0, 0, 0, 0, 2, 2, 0]
  | 8 => [1, 0, 0, 0, 0, 0, 0, 0, 4, 0] | 9 => [1, 0, 0, 0, 0, 0, 0, 0, 2, 0]
  | 10 => [1, 0, 0, 0, 0, 0, 0, 1, 0, 3] | 11 => [1, 0, 0, 0, 0, 0, 0, 1, 0, 1]
  | 12 => [0, 2, 0, 0, 0, 0, 3, 0, 0, 0] | 13 => [0, 2, 0, 0, 3, 0, 0, 0, 0, 0]
  | 14 => [0, 0, 2, 0, 3, 0, 0, 0, 0, 0] | 15 => [0, 2, 0, 0, 0, 0, 1, 0, 0, 0]
  | 16 => [0, 2, 0, 0, 1, 2, 0, 0, 0, 0] | 17 => [0, 0, 2, 0, 1, 0, 0, 0, 0, 0]
  | 18 => [0, 0, 2, 0, 1, 2, 0, 0, 0, 0] | _ => [0, 0, 0, 2, 1, 2, 0, 0, 0, 0]

private theorem sigFive_eval (i : Fin 20) :
    sigList [4, 13, 103, 1003, 22, 112, 202, 31, 121, 211] (repFive i) = targetFive i := by
  simp only [sigList, List.map_cons, List.map_nil,
    count_degCode_vertexWeightMultiset (repFive i) (normalize_repFive i)]
  fin_cases i <;> decide

/-- The `2` canonical representatives on `Fin 3` have pairwise distinct `vertexWeightMultiset`
invariants. -/
theorem vertexWeightMultiset_repThree_injective :
    Function.Injective (fun i : Fin 2 ↦ vertexWeightMultiset (repThree i)) := by
  intro i j hij
  have hsig := sigThree_eval i |>.symm.trans (by
    simp only [sigList, hij]; exact sigThree_eval j)
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hsig (by decide)

/-- The `6` canonical representatives on `Fin 4` have pairwise distinct `vertexWeightMultiset`
invariants. -/
theorem vertexWeightMultiset_repFour_injective :
    Function.Injective (fun i : Fin 6 ↦ vertexWeightMultiset (repFour i)) := by
  intro i j hij
  have hsig : targetFour i = targetFour j := by
    rw [← sigFour_eval i, ← sigFour_eval j]; simp only [sigList, hij]
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hsig (by decide)

/-- The `20` canonical representatives on `Fin 5` have pairwise distinct `vertexWeightMultiset`
invariants. -/
theorem vertexWeightMultiset_repFive_injective :
    Function.Injective (fun i : Fin 20 ↦ vertexWeightMultiset (repFive i)) := by
  intro i j hij
  have hsig : targetFive i = targetFive j := by
    rw [← sigFive_eval i, ← sigFive_eval j]; simp only [sigList, hij]
  have hnodup : ((List.finRange 20).map targetFive).Nodup := by decide
  exact (List.nodup_map_iff_inj_on (List.nodup_finRange 20)).mp hnodup
    i (List.mem_finRange i) j (List.mem_finRange j) hsig

end Distinctness

end Papers.arxiv_2412_11358
