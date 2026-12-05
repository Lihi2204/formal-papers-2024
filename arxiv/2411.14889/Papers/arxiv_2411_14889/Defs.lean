module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boštjan Brešar, Jaka Hedžet, Michael A.
   Henning, "Spreading in claw-free cubic graphs", arXiv:2411.14889,
   https://arxiv.org/abs/2411.14889. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.KForcing
public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

/-!
# Dynamic Graph Colorings: Forcing, Bootstrap Percolation, and Spreading

Definitions, closure properties, isomorphism invariance, process equivalences, monotonicity in
parameters, and elementary cubic-graph evaluations for `r`-neighbor bootstrap percolation and
`(p, q)`-spreading on simple graphs, together with equivalences to canonical `k`-forcing and zero
forcing carriers (`arXiv:2411.14889`, Section 1).

All results in this module are proved under standard Lean axioms.

## Main declarations

- **Canonical `k`-forcing / zero forcing equivalence**: bridges at `(1, k)` to
  `SimpleGraph.kForcingStep`, `SimpleGraph.kForcingClosure`, `SimpleGraph.IsKForcingSet`, and
  `SimpleGraph.kForcingNumber` (`PaperLib.Combinatorics.GrundyDomination.KForcing`), and at
  `(1, 1)` to `SimpleGraph.zeroForcingStep`, `SimpleGraph.zeroForcingClosure`,
  `SimpleGraph.IsZeroForcingSet`, and `SimpleGraph.zeroForcingNumber`.
- **Bootstrap percolation**: `Papers.arxiv_2411_14889.percolationStep`,
  `Papers.arxiv_2411_14889.percolationClosure`, `Papers.arxiv_2411_14889.IsPercolatingSet`,
  `Papers.arxiv_2411_14889.percolationNumber`, bridges on finite graphs to
  `SimpleGraph.neighborBootstrapStep`, `SimpleGraph.neighborBootstrapSet`,
  `SimpleGraph.IsNeighborPercolating`, and `SimpleGraph.neighborPercolationNum`, and
  `Papers.arxiv_2411_14889.percolationNumber_completeGraph_fin_four_two`.
- **Spreading**: `Papers.arxiv_2411_14889.spreadingStep`,
  `Papers.arxiv_2411_14889.spreadingClosure`, `Papers.arxiv_2411_14889.IsSpreadingSet`,
  `Papers.arxiv_2411_14889.spreadingNumber`, equivalences with `k`-forcing, zero forcing, and
  bootstrap percolation, `Papers.arxiv_2411_14889.obs_basic`, and elementary cubic / `K_4`
  evaluations.

## Source correspondence

- `revised.tex`, lines 163–232, line 938, line 1011, line 1331, and line 1353.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_14889

open SimpleGraph

section Helpers

variable {V W : Type*}

private lemma iUnion_iterate_mono {step : Set V → Set V}
    (hm : ∀ ⦃B C : Set V⦄, B ⊆ C → step B ⊆ step C) {B C : Set V} (hBC : B ⊆ C) :
    (⋃ n : ℕ, step^[n] B) ⊆ ⋃ n : ℕ, step^[n] C :=
  Set.iUnion_mono fun n ↦ Nat.rec hBC (fun _ ih ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hm ih) n

private lemma step_iterate_natCard_eq_iUnion [Finite V] {step : Set V → Set V}
    (hs : ∀ S : Set V, S ⊆ step S) (B : Set V) :
    step^[Nat.card V] B = ⋃ n : ℕ, step^[n] B := by
  have hmono : ∀ {m n : ℕ}, m ≤ n → step^[m] B ⊆ step^[n] B := by
    intro m n hmn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact ih.trans (hs _)
  refine Set.Subset.antisymm (Set.subset_iUnion (fun n ↦ step^[n] B) (Nat.card V)) ?_
  by_cases hstab : ∃ k < Nat.card V, step^[k + 1] B = step^[k] B
  · obtain ⟨k, hklt, hk⟩ := hstab
    have hconst : ∀ {m : ℕ}, k ≤ m → step^[m] B = step^[k] B := by
      intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
        simpa [Function.iterate_succ_apply'] using hk
    rw [hconst hklt.le]
    exact Set.iUnion_subset fun n ↦ (le_total n k).elim hmono fun hkn ↦ (hconst hkn).subset
  · push Not at hstab
    have hgrow : ∀ k ≤ Nat.card V, k ≤ (step^[k] B).ncard := by
      intro k hk; induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hsub : step^[k] B ⊆ step^[k + 1] B :=
          (Function.iterate_succ_apply' step k B).symm ▸ hs _
        have hlt := Set.ncard_lt_ncard (hsub.ssubset_of_ne (Ne.symm (hstab k hk))) (Set.toFinite _)
        exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hk)).trans_lt hlt)
    rw [Set.eq_of_subset_of_ncard_le (s := step^[Nat.card V] B) (Set.subset_univ _)
      ((Set.ncard_univ V).symm ▸ hgrow (Nat.card V) le_rfl) (Set.toFinite _)]
    exact Set.subset_univ _

private lemma step_iUnion_iterate [Finite V] {step : Set V → Set V}
    (hs : ∀ S : Set V, S ⊆ step S) (B : Set V) :
    step (⋃ n : ℕ, step^[n] B) = ⋃ n : ℕ, step^[n] B := by
  refine Set.Subset.antisymm ?_ (hs _)
  conv_lhs => rw [← step_iterate_natCard_eq_iUnion hs B,
    ← Function.iterate_succ_apply' step (Nat.card V) B]
  exact Set.subset_iUnion (fun n ↦ step^[n] B) (Nat.card V + 1)

private lemma iUnion_iterate_idem [Finite V] {step : Set V → Set V}
    (hs : ∀ S : Set V, S ⊆ step S) (B : Set V) :
    (⋃ n : ℕ, step^[n] (⋃ m : ℕ, step^[m] B)) = ⋃ n : ℕ, step^[n] B := by
  have hiter : ∀ n : ℕ, step^[n] (⋃ m : ℕ, step^[m] B) = ⋃ m : ℕ, step^[m] B := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, step_iUnion_iterate hs B]
  ext v; simp [hiter]

private lemma image_iUnion_iterate {f : V → W} {stepV : Set V → Set V} {stepW : Set W → Set W}
    (hf : ∀ S : Set V, f '' stepV S = stepW (f '' S)) (B : Set V) :
    f '' (⋃ n : ℕ, stepV^[n] B) = ⋃ n : ℕ, stepW^[n] (f '' B) := by
  have hiter : ∀ n : ℕ, f '' (stepV^[n] B) = stepW^[n] (f '' B) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]
  simp [Set.image_iUnion, hiter]

private lemma iso_encard_neighborSet_sdiff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B : Set V) (u : V) :
    (H.neighborSet (e u) \ (e '' B)).encard = (G.neighborSet u \ B).encard := by
  have himg : e '' (G.neighborSet u \ B) = H.neighborSet (e u) \ (e '' B) := by
    ext y; obtain ⟨x, rfl⟩ := e.surjective y
    simp [e.injective.mem_set_image, e.map_adj_iff]
  rw [← himg, e.injective.encard_image]

private lemma iso_encard_neighborSet_inter {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B : Set V) (w : V) :
    (H.neighborSet (e w) ∩ (e '' B)).encard = (G.neighborSet w ∩ B).encard := by
  have himg : e '' (G.neighborSet w ∩ B) = H.neighborSet (e w) ∩ (e '' B) := by
    ext y; obtain ⟨x, rfl⟩ := e.surjective y
    simp [e.injective.mem_set_image, e.map_adj_iff]
  rw [← himg, e.injective.encard_image]

private lemma encard_neighborSet_of_isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (u : V) :
    (G.neighborSet u).encard = (d : ℕ∞) := by
  rw [← G.coe_neighborFinset u, Set.encard_coe_eq_coe_finsetCard,
    G.card_neighborFinset_eq_degree, hreg u]

private lemma ncard_neighborSet_of_isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (u : V) :
    (G.neighborSet u).ncard = d := by
  rw [← G.coe_neighborFinset u, Set.ncard_coe_finset,
    G.card_neighborFinset_eq_degree, hreg u]

end Helpers

/-! ### 1. `r`-Neighbor Bootstrap Percolation -/

section Percolation

variable {V W : Type*}

/-- One synchronous round of `r`-neighbor bootstrap percolation from `B` in `G`: an uninfected
vertex `u` becomes infected if it has at least `r` infected neighbors. -/
def percolationStep (G : SimpleGraph V) (r : ℕ) (B : Set V) : Set V :=
  B ∪ {u : V | u ∉ B ∧ (r : ℕ∞) ≤ (G.neighborSet u ∩ B).encard}

lemma percolationStep_def (G : SimpleGraph V) (r : ℕ) (B : Set V) :
    percolationStep G r B =
      B ∪ {u : V | u ∉ B ∧ (r : ℕ∞) ≤ (G.neighborSet u ∩ B).encard} := by rfl

@[simp, grind =]
lemma mem_percolationStep (G : SimpleGraph V) (r : ℕ) (B : Set V) (u : V) :
    u ∈ percolationStep G r B ↔ u ∈ B ∨ (r : ℕ∞) ≤ (G.neighborSet u ∩ B).encard := by
  rw [percolationStep_def]
  by_cases hu : u ∈ B <;> simp [hu]

lemma subset_percolationStep (G : SimpleGraph V) (r : ℕ) (B : Set V) :
    B ⊆ percolationStep G r B :=
  fun _ hu ↦ (mem_percolationStep G r B _).mpr (Or.inl hu)

lemma percolationStep_mono {G : SimpleGraph V} {r : ℕ} {B C : Set V} (hBC : B ⊆ C) :
    percolationStep G r B ⊆ percolationStep G r C := by
  intro u hu
  rcases (mem_percolationStep G r B u).mp hu with huB | hcard
  · exact (mem_percolationStep G r C u).mpr (Or.inl (hBC huB))
  · exact (mem_percolationStep G r C u).mpr (Or.inr
      (hcard.trans (Set.encard_le_encard (Set.inter_subset_inter_right _ hBC))))

/-- The **`r`-percolation closure** of `B` in `G`: the union of all finite iterates of
`percolationStep G r`. -/
def percolationClosure (G : SimpleGraph V) (r : ℕ) (B : Set V) : Set V :=
  ⋃ n : ℕ, (percolationStep G r)^[n] B

lemma percolationClosure_def (G : SimpleGraph V) (r : ℕ) (B : Set V) :
    percolationClosure G r B = ⋃ n : ℕ, (percolationStep G r)^[n] B := by rfl

@[simp, grind =]
lemma mem_percolationClosure (G : SimpleGraph V) (r : ℕ) (B : Set V) (u : V) :
    u ∈ percolationClosure G r B ↔ ∃ n : ℕ, u ∈ (percolationStep G r)^[n] B := by
  rw [percolationClosure_def]
  exact Set.mem_iUnion

lemma subset_percolationClosure (G : SimpleGraph V) (r : ℕ) (B : Set V) :
    B ⊆ percolationClosure G r B := by
  rw [percolationClosure_def]
  exact Set.subset_iUnion (fun n ↦ (percolationStep G r)^[n] B) 0

lemma percolationClosure_mono {G : SimpleGraph V} {r : ℕ} {B C : Set V} (hBC : B ⊆ C) :
    percolationClosure G r B ⊆ percolationClosure G r C := by
  rw [percolationClosure_def, percolationClosure_def]
  exact iUnion_iterate_mono (fun _ _ h ↦ percolationStep_mono h) hBC

/-- On a finite graph, `percolationClosure G r B` is a fixed point of `percolationStep G r`. -/
theorem percolationStep_percolationClosure [Finite V] (G : SimpleGraph V) (r : ℕ) (B : Set V) :
    percolationStep G r (percolationClosure G r B) = percolationClosure G r B := by
  rw [percolationClosure_def]
  exact step_iUnion_iterate (subset_percolationStep G r) B

/-- On a finite graph, `percolationClosure G r` is idempotent. -/
theorem percolationClosure_idem [Finite V] (G : SimpleGraph V) (r : ℕ) (B : Set V) :
    percolationClosure G r (percolationClosure G r B) = percolationClosure G r B := by
  simp only [percolationClosure_def]
  exact iUnion_iterate_idem (subset_percolationStep G r) B

lemma mem_percolationClosure_of_encard_le [Finite V] {G : SimpleGraph V} {r : ℕ} {B : Set V}
    {u : V} (h : (r : ℕ∞) ≤ (G.neighborSet u ∩ percolationClosure G r B).encard) :
    u ∈ percolationClosure G r B := by
  rw [← percolationStep_percolationClosure G r B, mem_percolationStep]
  exact Or.inr h

/-- A vertex subset `B` is an **`r`-percolating set** of `G` if its `r`-percolation closure is
`Set.univ`. -/
def IsPercolatingSet (G : SimpleGraph V) (r : ℕ) (B : Set V) : Prop :=
  percolationClosure G r B = Set.univ

lemma isPercolatingSet_def (G : SimpleGraph V) (r : ℕ) (B : Set V) :
    IsPercolatingSet G r B = (percolationClosure G r B = Set.univ) := by rfl

@[simp, grind =]
lemma isPercolatingSet_iff (G : SimpleGraph V) (r : ℕ) (B : Set V) :
    IsPercolatingSet G r B ↔ percolationClosure G r B = Set.univ := by rfl

lemma isPercolatingSet_univ (G : SimpleGraph V) (r : ℕ) : IsPercolatingSet G r Set.univ :=
  (isPercolatingSet_iff G r Set.univ).mpr
    (Set.eq_univ_of_univ_subset (subset_percolationClosure G r Set.univ))

lemma IsPercolatingSet.mono {G : SimpleGraph V} {r : ℕ} {B C : Set V}
    (hB : IsPercolatingSet G r B) (hBC : B ⊆ C) : IsPercolatingSet G r C := by
  rw [isPercolatingSet_iff] at hB ⊢
  exact Set.eq_univ_of_univ_subset (hB ▸ percolationClosure_mono hBC)

/-- The **`r`-percolation number** $m(G, r)$: the minimum cardinality of an `r`-percolating set in
`G`. -/
noncomputable def percolationNumber (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ B : Set V, IsPercolatingSet G r B ∧ B.ncard = m}

lemma percolationNumber_def (G : SimpleGraph V) (r : ℕ) :
    percolationNumber G r = sInf {m : ℕ | ∃ B : Set V, IsPercolatingSet G r B ∧ B.ncard = m} := by
  rfl

/-- Every graph admits an `r`-percolating set attaining `percolationNumber G r`. -/
theorem exists_isPercolatingSet_ncard_eq (G : SimpleGraph V) (r : ℕ) :
    ∃ B : Set V, IsPercolatingSet G r B ∧ B.ncard = percolationNumber G r := by
  rw [percolationNumber_def]
  exact Nat.sInf_mem (s := {m : ℕ | ∃ B : Set V, IsPercolatingSet G r B ∧ B.ncard = m})
    ⟨Nat.card V, Set.univ, isPercolatingSet_univ G r, Set.ncard_univ V⟩

lemma percolationNumber_le_of_isPercolatingSet {G : SimpleGraph V} {r : ℕ} {B : Set V}
    (hB : IsPercolatingSet G r B) : percolationNumber G r ≤ B.ncard := by
  rw [percolationNumber_def]
  exact Nat.sInf_le ⟨B, hB, rfl⟩

lemma le_percolationNumber_iff {G : SimpleGraph V} {r m : ℕ} :
    m ≤ percolationNumber G r ↔ ∀ B : Set V, IsPercolatingSet G r B → m ≤ B.ncard := by
  refine ⟨fun hm B hB ↦ hm.trans (percolationNumber_le_of_isPercolatingSet hB), fun h ↦ ?_⟩
  obtain ⟨B, hB, hcard⟩ := exists_isPercolatingSet_ncard_eq G r
  exact hcard ▸ h B hB

lemma Iso.image_percolationStep {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) (B : Set V) :
    e '' percolationStep G r B = percolationStep H r (e '' B) := by
  ext y; obtain ⟨u, rfl⟩ := e.surjective y
  simp only [e.injective.mem_set_image, mem_percolationStep,
    iso_encard_neighborSet_inter e B u]

lemma Iso.image_percolationClosure {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) (B : Set V) :
    e '' percolationClosure G r B = percolationClosure H r (e '' B) := by
  rw [percolationClosure_def, percolationClosure_def]
  exact image_iUnion_iterate (Iso.image_percolationStep e r) B

lemma Iso.isPercolatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) (B : Set V) :
    IsPercolatingSet H r (e '' B) ↔ IsPercolatingSet G r B := by
  rw [isPercolatingSet_iff, isPercolatingSet_iff, ← Iso.image_percolationClosure e r B]
  refine ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun v ↦
    e.injective.mem_set_image.mp (h ▸ Set.mem_univ (e v)),
    fun h ↦ by rw [h, Set.image_univ, e.surjective.range_eq]⟩

lemma Iso.percolationNumber_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) : percolationNumber G r = percolationNumber H r := by
  rw [percolationNumber_def, percolationNumber_def]; congr 1; ext m
  refine ⟨fun ⟨B, hB, hm⟩ ↦ ⟨e '' B, (Iso.isPercolatingSet_image_iff e r B).mpr hB,
      by rw [Set.ncard_image_of_injective B e.injective, hm]⟩,
    fun ⟨C, hC, hm⟩ ↦ ⟨e.symm '' C, (Iso.isPercolatingSet_image_iff e.symm r C).mpr hC,
      by rw [Set.ncard_image_of_injective C e.symm.injective, hm]⟩⟩

/-- The `2`-percolation number of the complete graph $K_4$ equals `2`. -/
theorem percolationNumber_completeGraph_fin_four_two :
    percolationNumber (completeGraph (Fin 4)) 2 = 2 := by
  refine le_antisymm ?_ ?_
  · let B : Set (Fin 4) := {0, 1}
    have hstep : percolationStep (completeGraph (Fin 4)) 2 B = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun u ↦ (mem_percolationStep _ 2 B u).mpr ?_
      fin_cases u
      · exact Or.inl (by simp [B])
      · exact Or.inl (by simp [B])
      · refine Or.inr ?_
        change (2 : ℕ∞) ≤ ((completeGraph (Fin 4)).neighborSet 2 ∩ B).encard
        have heq : (completeGraph (Fin 4)).neighborSet 2 ∩ B = B := by
          ext x; fin_cases x <;> simp [B]
        rw [heq, Set.encard_pair (by decide : (0 : Fin 4) ≠ 1)]
      · refine Or.inr ?_
        change (2 : ℕ∞) ≤ ((completeGraph (Fin 4)).neighborSet 3 ∩ B).encard
        have heq : (completeGraph (Fin 4)).neighborSet 3 ∩ B = B := by
          ext x; fin_cases x <;> simp [B]
        rw [heq, Set.encard_pair (by decide : (0 : Fin 4) ≠ 1)]
    have hperc : IsPercolatingSet (completeGraph (Fin 4)) 2 B := by
      rw [isPercolatingSet_iff, percolationClosure_def]
      exact Set.eq_univ_of_univ_subset (hstep ▸ Set.subset_iUnion
        (fun n ↦ (percolationStep (completeGraph (Fin 4)) 2)^[n] B) 1)
    exact (percolationNumber_le_of_isPercolatingSet hperc).trans_eq
      (Set.ncard_pair (by decide : (0 : Fin 4) ≠ 1))
  · refine le_percolationNumber_iff.mpr fun B hB ↦ ?_
    by_contra hlt
    have hstep : percolationStep (completeGraph (Fin 4)) 2 B = B := by
      refine Set.Subset.antisymm (fun u hu ↦ ?_) (subset_percolationStep _ 2 B)
      rcases (mem_percolationStep _ 2 B u).mp hu with huB | hcard
      · exact huB
      · exfalso
        have hle : ((completeGraph (Fin 4)).neighborSet u ∩ B).encard ≤ B.encard :=
          Set.encard_le_encard Set.inter_subset_right
        rw [← (Set.toFinite B).cast_ncard_eq] at hle
        have h2 : (2 : ℕ∞) ≤ (B.ncard : ℕ∞) := hcard.trans hle
        exact hlt (Nat.cast_le.mp h2)
    have hiter : ∀ n : ℕ, (percolationStep (completeGraph (Fin 4)) 2)^[n] B = B := fun n ↦
      Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, hstep]) n
    have hcl : percolationClosure (completeGraph (Fin 4)) 2 B = B := by
      ext u; simp [mem_percolationClosure, hiter]
    have huniv : B = Set.univ := ((isPercolatingSet_iff _ _ _).mp hB).symm.trans hcl |>.symm
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hlt
    omega

/-- On finite graphs, `percolationStep` on a coerced `Finset` agrees with
`SimpleGraph.neighborBootstrapStep`. -/
theorem percolationStep_coe [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ)
    (S : Finset V) : percolationStep G r (S : Set V) = (G.neighborBootstrapStep r S : Set V) := by
  classical
  ext u
  rw [Finset.mem_coe, SimpleGraph.mem_neighborBootstrapStep, mem_percolationStep, Finset.mem_coe]
  refine or_congr_right ?_
  have hset : G.neighborSet u ∩ (S : Set V) = ((S.filter fun w ↦ G.Adj u w) : Set V) := by
    ext x; simp [and_comm]
  rw [hset, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

/-- On finite graphs, the `t`-th iterate of `percolationStep` agrees with
`SimpleGraph.neighborBootstrapSet`. -/
theorem percolationStep_iterate_coe [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ)
    (S : Finset V) (t : ℕ) :
    (percolationStep G r)^[t] (S : Set V) = (G.neighborBootstrapSet r S t : Set V) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, SimpleGraph.neighborBootstrapSet_succ,
      percolationStep_coe]

/-- On finite graphs, `IsPercolatingSet` on a coerced `Finset` is equivalent to
`SimpleGraph.IsNeighborPercolating`. -/
theorem isPercolatingSet_coe_iff_isNeighborPercolating [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (S : Finset V) :
    IsPercolatingSet G r (S : Set V) ↔ G.IsNeighborPercolating r S := by
  rw [isPercolatingSet_iff, SimpleGraph.isNeighborPercolating_iff]
  constructor
  · intro h
    refine ⟨Nat.card V, ?_⟩
    rw [← Finset.coe_inj, Finset.coe_univ, ← percolationStep_iterate_coe,
      step_iterate_natCard_eq_iUnion (subset_percolationStep G r) (S : Set V),
      ← percolationClosure_def, h]
  · rintro ⟨t, ht⟩
    rw [percolationClosure_def]
    refine Set.eq_univ_of_univ_subset ?_
    have huniv : (percolationStep G r)^[t] (S : Set V) = Set.univ := by
      rw [percolationStep_iterate_coe, ht, Finset.coe_univ]
    exact huniv ▸ Set.subset_iUnion (fun n ↦ (percolationStep G r)^[n] (S : Set V)) t

/-- On finite graphs, `IsPercolatingSet` is equivalent to `SimpleGraph.IsNeighborPercolating` on
`(Set.toFinite B).toFinset`. -/
theorem isPercolatingSet_iff_isNeighborPercolating [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (B : Set V) :
    IsPercolatingSet G r B ↔ G.IsNeighborPercolating r (Set.toFinite B).toFinset := by
  simpa using isPercolatingSet_coe_iff_isNeighborPercolating G r (Set.toFinite B).toFinset

/-- On finite graphs, `percolationNumber` agrees with `SimpleGraph.neighborPercolationNum`. -/
theorem percolationNumber_eq_neighborPercolationNum [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) : percolationNumber G r = G.neighborPercolationNum r := by
  rw [percolationNumber_def, SimpleGraph.neighborPercolationNum_def]
  congr 1; ext n
  constructor
  · rintro ⟨B, hB, rfl⟩
    let S : Finset V := (Set.toFinite B).toFinset
    have hS : (S : Set V) = B := Set.Finite.coe_toFinset _
    exact ⟨S, by rw [← Set.ncard_coe_finset, hS],
      (isPercolatingSet_coe_iff_isNeighborPercolating G r S).mp (hS.symm ▸ hB)⟩
  · rintro ⟨S, rfl, hS⟩
    exact ⟨(S : Set V), (isPercolatingSet_coe_iff_isNeighborPercolating G r S).mpr hS,
      Set.ncard_coe_finset S⟩

/-- The `2`-neighbor percolation number of $K_4$ equals `2`. -/
theorem neighborPercolationNum_completeGraph_fin_four_two :
    (completeGraph (Fin 4)).neighborPercolationNum 2 = 2 :=
  (percolationNumber_eq_neighborPercolationNum (completeGraph (Fin 4)) 2).symm.trans
    percolationNumber_completeGraph_fin_four_two

end Percolation

/-! ### 2. `(p, q)`-Spreading -/

section Spreading

variable {V W : Type*}

/-- One synchronous round of the `(p, q)`-spreading color-change rule from `B` in `G`: a white
vertex `w` becomes blue if it has at least `p` blue neighbors and at least one of those blue
neighbors has at most `q` white neighbors. -/
def spreadingStep (G : SimpleGraph V) (p : ℕ) (q : ℕ∞) (B : Set V) : Set V :=
  B ∪ {w : V | w ∉ B ∧ (p : ℕ∞) ≤ (G.neighborSet w ∩ B).encard ∧
    ∃ u ∈ G.neighborSet w ∩ B, (G.neighborSet u \ B).encard ≤ q}

lemma spreadingStep_def (G : SimpleGraph V) (p : ℕ) (q : ℕ∞) (B : Set V) :
    spreadingStep G p q B = B ∪ {w : V | w ∉ B ∧ (p : ℕ∞) ≤ (G.neighborSet w ∩ B).encard ∧
      ∃ u ∈ G.neighborSet w ∩ B, (G.neighborSet u \ B).encard ≤ q} := by rfl

@[simp, grind =]
lemma mem_spreadingStep (G : SimpleGraph V) (p : ℕ) (q : ℕ∞) (B : Set V) (w : V) :
    w ∈ spreadingStep G p q B ↔ w ∈ B ∨ ((p : ℕ∞) ≤ (G.neighborSet w ∩ B).encard ∧
      ∃ u ∈ G.neighborSet w ∩ B, (G.neighborSet u \ B).encard ≤ q) := by
  rw [spreadingStep_def]
  by_cases hw : w ∈ B <;> simp [hw]

lemma subset_spreadingStep (G : SimpleGraph V) (p : ℕ) (q : ℕ∞) (B : Set V) :
    B ⊆ spreadingStep G p q B :=
  fun _ hw ↦ (mem_spreadingStep G p q B _).mpr (Or.inl hw)

lemma spreadingStep_mono {G : SimpleGraph V} {p : ℕ} {q : ℕ∞} {B C : Set V} (hBC : B ⊆ C) :
    spreadingStep G p q B ⊆ spreadingStep G p q C := by
  intro w hw
  rcases (mem_spreadingStep G p q B w).mp hw with hwB | ⟨hp, u, hu, hq⟩
  · exact (mem_spreadingStep G p q C w).mpr (Or.inl (hBC hwB))
  · exact (mem_spreadingStep G p q C w).mpr (Or.inr
      ⟨hp.trans (Set.encard_le_encard (Set.inter_subset_inter_right _ hBC)),
        u, ⟨hu.1, hBC hu.2⟩, (Set.encard_le_encard (Set.sdiff_subset_sdiff le_rfl hBC)).trans hq⟩)

lemma spreadingStep_mono_params {G : SimpleGraph V} {p p' : ℕ} {q q' : ℕ∞}
    (hp : p' ≤ p) (hq : q ≤ q') {B : Set V} :
    spreadingStep G p q B ⊆ spreadingStep G p' q' B := by
  intro w hw
  rcases (mem_spreadingStep G p q B w).mp hw with hwB | ⟨hcard, u, hu, hsdiff⟩
  · exact (mem_spreadingStep G p' q' B w).mpr (Or.inl hwB)
  · exact (mem_spreadingStep G p' q' B w).mpr (Or.inr
      ⟨(Nat.cast_le.mpr hp).trans hcard, u, hu, hsdiff.trans hq⟩)

/-- The **`(p, q)`-spreading closure** of `B` in `G`: the union of all finite iterates of
`spreadingStep G p q`. -/
def spreadingClosure (G : SimpleGraph V) (p : ℕ) (q : ℕ∞) (B : Set V) : Set V :=
  ⋃ n : ℕ, (spreadingStep G p q)^[n] B

lemma spreadingClosure_def (G : SimpleGraph V) (p : ℕ) (q : ℕ∞) (B : Set V) :
    spreadingClosure G p q B = ⋃ n : ℕ, (spreadingStep G p q)^[n] B := by rfl

@[simp, grind =]
lemma mem_spreadingClosure (G : SimpleGraph V) (p : ℕ) (q : ℕ∞) (B : Set V) (w : V) :
    w ∈ spreadingClosure G p q B ↔ ∃ n : ℕ, w ∈ (spreadingStep G p q)^[n] B := by
  rw [spreadingClosure_def]
  exact Set.mem_iUnion

lemma subset_spreadingClosure (G : SimpleGraph V) (p : ℕ) (q : ℕ∞) (B : Set V) :
    B ⊆ spreadingClosure G p q B := by
  rw [spreadingClosure_def]
  exact Set.subset_iUnion (fun n ↦ (spreadingStep G p q)^[n] B) 0

lemma spreadingClosure_mono {G : SimpleGraph V} {p : ℕ} {q : ℕ∞} {B C : Set V} (hBC : B ⊆ C) :
    spreadingClosure G p q B ⊆ spreadingClosure G p q C := by
  rw [spreadingClosure_def, spreadingClosure_def]
  exact iUnion_iterate_mono (fun _ _ h ↦ spreadingStep_mono h) hBC

lemma spreadingClosure_mono_params {G : SimpleGraph V} {p p' : ℕ} {q q' : ℕ∞}
    (hp : p' ≤ p) (hq : q ≤ q') {B : Set V} :
    spreadingClosure G p q B ⊆ spreadingClosure G p' q' B := by
  rw [spreadingClosure_def, spreadingClosure_def]
  exact Set.iUnion_mono fun n ↦ Nat.rec le_rfl (fun _ ih ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (spreadingStep_mono ih).trans (spreadingStep_mono_params hp hq)) n

/-- On a finite graph, `spreadingClosure G p q B` is a fixed point of `spreadingStep G p q`. -/
theorem spreadingStep_spreadingClosure [Finite V] (G : SimpleGraph V) (p : ℕ) (q : ℕ∞)
    (B : Set V) : spreadingStep G p q (spreadingClosure G p q B) = spreadingClosure G p q B := by
  rw [spreadingClosure_def]
  exact step_iUnion_iterate (subset_spreadingStep G p q) B

/-- On a finite graph, `spreadingClosure G p q` is idempotent. -/
theorem spreadingClosure_idem [Finite V] (G : SimpleGraph V) (p : ℕ) (q : ℕ∞) (B : Set V) :
    spreadingClosure G p q (spreadingClosure G p q B) = spreadingClosure G p q B := by
  simp only [spreadingClosure_def]
  exact iUnion_iterate_idem (subset_spreadingStep G p q) B

lemma mem_spreadingClosure_of_step [Finite V] {G : SimpleGraph V} {p : ℕ} {q : ℕ∞} {B : Set V}
    {w : V} (hp : (p : ℕ∞) ≤ (G.neighborSet w ∩ spreadingClosure G p q B).encard)
    (hq : ∃ u ∈ G.neighborSet w ∩ spreadingClosure G p q B,
      (G.neighborSet u \ spreadingClosure G p q B).encard ≤ q) :
    w ∈ spreadingClosure G p q B := by
  rw [← spreadingStep_spreadingClosure G p q B, mem_spreadingStep]
  exact Or.inr ⟨hp, hq⟩

/-- A vertex subset `B` is a **`(p, q)`-spreading set** of `G` if its `(p, q)`-spreading closure is
`Set.univ`. -/
def IsSpreadingSet (G : SimpleGraph V) (p : ℕ) (q : ℕ∞) (B : Set V) : Prop :=
  spreadingClosure G p q B = Set.univ

lemma isSpreadingSet_def (G : SimpleGraph V) (p : ℕ) (q : ℕ∞) (B : Set V) :
    IsSpreadingSet G p q B = (spreadingClosure G p q B = Set.univ) := by rfl

@[simp, grind =]
lemma isSpreadingSet_iff (G : SimpleGraph V) (p : ℕ) (q : ℕ∞) (B : Set V) :
    IsSpreadingSet G p q B ↔ spreadingClosure G p q B = Set.univ := by rfl

lemma isSpreadingSet_univ (G : SimpleGraph V) (p : ℕ) (q : ℕ∞) :
    IsSpreadingSet G p q Set.univ :=
  (isSpreadingSet_iff G p q Set.univ).mpr
    (Set.eq_univ_of_univ_subset (subset_spreadingClosure G p q Set.univ))

lemma IsSpreadingSet.mono {G : SimpleGraph V} {p : ℕ} {q : ℕ∞} {B C : Set V}
    (hB : IsSpreadingSet G p q B) (hBC : B ⊆ C) : IsSpreadingSet G p q C := by
  rw [isSpreadingSet_iff] at hB ⊢
  exact Set.eq_univ_of_univ_subset (hB ▸ spreadingClosure_mono hBC)

lemma IsSpreadingSet.of_le_params {G : SimpleGraph V} {p p' : ℕ} {q q' : ℕ∞} {B : Set V}
    (hB : IsSpreadingSet G p q B) (hp : p' ≤ p) (hq : q ≤ q') : IsSpreadingSet G p' q' B := by
  rw [isSpreadingSet_iff] at hB ⊢
  exact Set.eq_univ_of_univ_subset (hB ▸ spreadingClosure_mono_params hp hq)

/-- The **`(p, q)`-spreading number** $\sigma_{(p, q)}(G)$: the minimum cardinality of a
`(p, q)`-spreading set in `G`. -/
noncomputable def spreadingNumber (G : SimpleGraph V) (p : ℕ) (q : ℕ∞) : ℕ :=
  sInf {m : ℕ | ∃ B : Set V, IsSpreadingSet G p q B ∧ B.ncard = m}

lemma spreadingNumber_def (G : SimpleGraph V) (p : ℕ) (q : ℕ∞) :
    spreadingNumber G p q = sInf {m : ℕ | ∃ B : Set V, IsSpreadingSet G p q B ∧ B.ncard = m} := by
  rfl

/-- Every graph admits a `(p, q)`-spreading set attaining `spreadingNumber G p q`. -/
theorem exists_isSpreadingSet_ncard_eq (G : SimpleGraph V) (p : ℕ) (q : ℕ∞) :
    ∃ B : Set V, IsSpreadingSet G p q B ∧ B.ncard = spreadingNumber G p q := by
  rw [spreadingNumber_def]
  exact Nat.sInf_mem (s := {m : ℕ | ∃ B : Set V, IsSpreadingSet G p q B ∧ B.ncard = m})
    ⟨Nat.card V, Set.univ, isSpreadingSet_univ G p q, Set.ncard_univ V⟩

lemma spreadingNumber_le_of_isSpreadingSet {G : SimpleGraph V} {p : ℕ} {q : ℕ∞} {B : Set V}
    (hB : IsSpreadingSet G p q B) : spreadingNumber G p q ≤ B.ncard := by
  rw [spreadingNumber_def]
  exact Nat.sInf_le ⟨B, hB, rfl⟩

lemma le_spreadingNumber_iff {G : SimpleGraph V} {p : ℕ} {q : ℕ∞} {m : ℕ} :
    m ≤ spreadingNumber G p q ↔ ∀ B : Set V, IsSpreadingSet G p q B → m ≤ B.ncard := by
  refine ⟨fun hm B hB ↦ hm.trans (spreadingNumber_le_of_isSpreadingSet hB), fun h ↦ ?_⟩
  obtain ⟨B, hB, hcard⟩ := exists_isSpreadingSet_ncard_eq G p q
  exact hcard ▸ h B hB

lemma spreadingNumber_le_of_le_params {G : SimpleGraph V} {p p' : ℕ} {q q' : ℕ∞}
    (hp : p' ≤ p) (hq : q ≤ q') : spreadingNumber G p' q' ≤ spreadingNumber G p q := by
  obtain ⟨B, hB, hcard⟩ := exists_isSpreadingSet_ncard_eq G p q
  exact hcard ▸ spreadingNumber_le_of_isSpreadingSet (hB.of_le_params hp hq)

lemma Iso.image_spreadingStep {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (p : ℕ) (q : ℕ∞) (B : Set V) :
    e '' spreadingStep G p q B = spreadingStep H p q (e '' B) := by
  ext y; obtain ⟨w, rfl⟩ := e.surjective y
  simp only [e.injective.mem_set_image, mem_spreadingStep,
    iso_encard_neighborSet_inter e B w]
  refine or_congr_right (and_congr_right fun _ ↦ ⟨fun ⟨u, hu, hq⟩ ↦ ?_, fun ⟨u', hu', hq⟩ ↦ ?_⟩)
  · exact ⟨e u, ⟨e.map_adj_iff.mpr hu.1, Set.mem_image_of_mem e hu.2⟩,
      (iso_encard_neighborSet_sdiff e B u).trans_le hq⟩
  · obtain ⟨u, huB, rfl⟩ := hu'.2
    exact ⟨u, ⟨e.map_adj_iff.mp hu'.1, huB⟩,
      (iso_encard_neighborSet_sdiff e B u).symm.trans_le hq⟩

lemma Iso.image_spreadingClosure {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (p : ℕ) (q : ℕ∞) (B : Set V) :
    e '' spreadingClosure G p q B = spreadingClosure H p q (e '' B) := by
  rw [spreadingClosure_def, spreadingClosure_def]
  exact image_iUnion_iterate (Iso.image_spreadingStep e p q) B

lemma Iso.isSpreadingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (p : ℕ) (q : ℕ∞) (B : Set V) :
    IsSpreadingSet H p q (e '' B) ↔ IsSpreadingSet G p q B := by
  rw [isSpreadingSet_iff, isSpreadingSet_iff, ← Iso.image_spreadingClosure e p q B]
  refine ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun v ↦
    e.injective.mem_set_image.mp (h ▸ Set.mem_univ (e v)),
    fun h ↦ by rw [h, Set.image_univ, e.surjective.range_eq]⟩

lemma Iso.spreadingNumber_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (p : ℕ) (q : ℕ∞) : spreadingNumber G p q = spreadingNumber H p q := by
  rw [spreadingNumber_def, spreadingNumber_def]; congr 1; ext m
  refine ⟨fun ⟨B, hB, hm⟩ ↦ ⟨e '' B, (Iso.isSpreadingSet_image_iff e p q B).mpr hB,
      by rw [Set.ncard_image_of_injective B e.injective, hm]⟩,
    fun ⟨C, hC, hm⟩ ↦ ⟨e.symm '' C, (Iso.isSpreadingSet_image_iff e.symm p q C).mpr hC,
      by rw [Set.ncard_image_of_injective C e.symm.injective, hm]⟩⟩

end Spreading

/-! ### 3. Process Equivalences, Monotonicity Observation, and Elementary Evaluations -/

section EquivalencesAndEvaluations

variable {V : Type*}

/-- At `(1, k)`, `spreadingStep` coincides with `SimpleGraph.kForcingStep`. -/
theorem spreadingStep_one_coe_eq_kForcingStep (G : SimpleGraph V) (k : ℕ) (B : Set V) :
    spreadingStep G 1 (k : ℕ∞) B = G.kForcingStep k B := by
  ext w
  by_cases hw : w ∈ B
  · simp [hw]
  · simp only [mem_spreadingStep, SimpleGraph.mem_kForcingStep, SimpleGraph.kForces_iff,
      Set.mem_sdiff, Set.mem_inter_iff, SimpleGraph.mem_neighborSet, hw, false_or,
      not_false_eq_true, and_true, Nat.cast_one]
    refine ⟨fun ⟨_, u, ⟨hadj, huB⟩, hq⟩ ↦ ⟨u, huB, hadj.symm, hq⟩,
      fun ⟨u, huB, hadj, hq⟩ ↦
        ⟨Set.one_le_encard_iff_nonempty.mpr ⟨u, hadj.symm, huB⟩, u, ⟨hadj.symm, huB⟩, hq⟩⟩

theorem spreadingClosure_one_coe_eq_kForcingClosure (G : SimpleGraph V) (k : ℕ) (B : Set V) :
    spreadingClosure G 1 (k : ℕ∞) B = G.kForcingClosure k B := by
  have hfun : spreadingStep G 1 (k : ℕ∞) = G.kForcingStep k :=
    funext (spreadingStep_one_coe_eq_kForcingStep G k)
  simp [spreadingClosure_def, SimpleGraph.kForcingClosure_def, hfun]

/-- A `(1, k)`-spreading set is exactly a `k`-forcing set. -/
theorem isSpreadingSet_one_coe_iff_isKForcingSet (G : SimpleGraph V) (k : ℕ) (B : Set V) :
    IsSpreadingSet G 1 (k : ℕ∞) B ↔ G.IsKForcingSet k B := by
  rw [isSpreadingSet_iff, SimpleGraph.isKForcingSet_iff,
    spreadingClosure_one_coe_eq_kForcingClosure]

/-- The `(1, k)`-spreading number equals the `k`-forcing number:
$\sigma_{(1, k)}(G) = F_k(G)$. -/
theorem spreadingNumber_one_coe_eq_kForcingNumber (G : SimpleGraph V) (k : ℕ) :
    spreadingNumber G 1 (k : ℕ∞) = G.kForcingNumber k := by
  simp only [spreadingNumber_def, SimpleGraph.kForcingNumber_def,
    isSpreadingSet_one_coe_iff_isKForcingSet]

/-- At `(1, 1)`, `spreadingStep` coincides with `SimpleGraph.zeroForcingStep`. -/
theorem spreadingStep_one_one_eq_zeroForcingStep (G : SimpleGraph V) (B : Set V) :
    spreadingStep G 1 1 B = G.zeroForcingStep B := by
  simpa using (spreadingStep_one_coe_eq_kForcingStep G 1 B).trans (G.kForcingStep_one B)

theorem spreadingClosure_one_one_eq_zeroForcingClosure (G : SimpleGraph V) (B : Set V) :
    spreadingClosure G 1 1 B = G.zeroForcingClosure B := by
  simpa using (spreadingClosure_one_coe_eq_kForcingClosure G 1 B).trans (G.kForcingClosure_one B)

/-- A `(1, 1)`-spreading set is exactly a zero forcing set. -/
theorem isSpreadingSet_one_one_iff_isZeroForcingSet (G : SimpleGraph V) (B : Set V) :
    IsSpreadingSet G 1 1 B ↔ G.IsZeroForcingSet B := by
  simpa using (isSpreadingSet_one_coe_iff_isKForcingSet G 1 B).trans (G.isKForcingSet_one_iff B)

/-- The `(1, 1)`-spreading number equals the zero forcing number:
$\sigma_{(1, 1)}(G) = Z(G)$. -/
theorem spreadingNumber_one_one_eq_zeroForcingNumber (G : SimpleGraph V) :
    spreadingNumber G 1 1 = G.zeroForcingNumber := by
  simpa using (spreadingNumber_one_coe_eq_kForcingNumber G 1).trans G.kForcingNumber_one

/-- When `1 ≤ p` and every vertex has degree (neighborhood `encard`) at most `q`, `spreadingStep`
coincides with `percolationStep`. -/
theorem spreadingStep_eq_percolationStep_of_forall_encard_neighborSet_le {G : SimpleGraph V}
    {p : ℕ} {q : ℕ∞} (hp : 1 ≤ p) (hdeg : ∀ u : V, (G.neighborSet u).encard ≤ q) (B : Set V) :
    spreadingStep G p q B = percolationStep G p B := by
  ext w; simp only [mem_spreadingStep, mem_percolationStep]
  refine or_congr_right ⟨fun h ↦ h.1, fun hcard ↦ ⟨hcard, ?_⟩⟩
  have hne : (G.neighborSet w ∩ B).Nonempty := Set.one_le_encard_iff_nonempty.mp
    (((Nat.cast_le (α := ℕ∞)).mpr hp).trans hcard)
  obtain ⟨u, hu⟩ := hne
  exact ⟨u, hu, (Set.encard_le_encard Set.sdiff_subset).trans (hdeg u)⟩

theorem spreadingClosure_eq_percolationClosure_of_forall_encard_neighborSet_le {G : SimpleGraph V}
    {p : ℕ} {q : ℕ∞} (hp : 1 ≤ p) (hdeg : ∀ u : V, (G.neighborSet u).encard ≤ q) (B : Set V) :
    spreadingClosure G p q B = percolationClosure G p B := by
  have hfun : spreadingStep G p q = percolationStep G p :=
    funext (spreadingStep_eq_percolationStep_of_forall_encard_neighborSet_le hp hdeg)
  simp [spreadingClosure_def, percolationClosure_def, hfun]

/-- At `q = ⊤` (`∞`) and `1 ≤ p`, `spreadingStep` coincides with `percolationStep`. -/
theorem spreadingStep_top_eq_percolationStep (G : SimpleGraph V) {p : ℕ} (hp : 1 ≤ p)
    (B : Set V) : spreadingStep G p ⊤ B = percolationStep G p B :=
  spreadingStep_eq_percolationStep_of_forall_encard_neighborSet_le hp (fun _ ↦ le_top) B

theorem spreadingClosure_top_eq_percolationClosure (G : SimpleGraph V) {p : ℕ} (hp : 1 ≤ p)
    (B : Set V) : spreadingClosure G p ⊤ B = percolationClosure G p B :=
  spreadingClosure_eq_percolationClosure_of_forall_encard_neighborSet_le hp (fun _ ↦ le_top) B

/-- For `1 ≤ p`, a `(p, ⊤)`-spreading set is exactly a `p`-percolating set. -/
theorem isSpreadingSet_top_iff_isPercolatingSet (G : SimpleGraph V) {p : ℕ} (hp : 1 ≤ p)
    (B : Set V) : IsSpreadingSet G p ⊤ B ↔ IsPercolatingSet G p B := by
  rw [isSpreadingSet_iff, isPercolatingSet_iff, spreadingClosure_top_eq_percolationClosure G hp B]

/-- For `1 ≤ p`, $\sigma_{(p, \infty)}(G) = m(G, p)$. -/
theorem spreadingNumber_top_eq_percolationNumber (G : SimpleGraph V) {p : ℕ} (hp : 1 ≤ p) :
    spreadingNumber G p ⊤ = percolationNumber G p := by
  simp only [spreadingNumber_def, percolationNumber_def,
    isSpreadingSet_top_iff_isPercolatingSet G hp]

theorem spreadingClosure_eq_percolationClosure_of_isRegularOfDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d p : ℕ} {q : ℕ∞} (hreg : G.IsRegularOfDegree d)
    (hp : 1 ≤ p) (hq : (d : ℕ∞) ≤ q) (B : Set V) :
    spreadingClosure G p q B = percolationClosure G p B :=
  spreadingClosure_eq_percolationClosure_of_forall_encard_neighborSet_le hp
    (fun u ↦ (encard_neighborSet_of_isRegularOfDegree hreg u).trans_le hq) B

/-- On a `d`-regular finite graph with `1 ≤ p` and `d ≤ q`, `(p, q)`-spreading sets coincide with
`p`-percolating sets. -/
theorem isSpreadingSet_iff_isPercolatingSet_of_isRegularOfDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d p : ℕ} {q : ℕ∞} (hreg : G.IsRegularOfDegree d)
    (hp : 1 ≤ p) (hq : (d : ℕ∞) ≤ q) (B : Set V) :
    IsSpreadingSet G p q B ↔ IsPercolatingSet G p B := by
  rw [isSpreadingSet_iff, isPercolatingSet_iff,
    spreadingClosure_eq_percolationClosure_of_isRegularOfDegree hreg hp hq B]

/-- On a `d`-regular finite graph with `1 ≤ p` and `d ≤ q`, $\sigma_{(p, q)}(G) = m(G, p)$. -/
theorem spreadingNumber_eq_percolationNumber_of_isRegularOfDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d p : ℕ} {q : ℕ∞} (hreg : G.IsRegularOfDegree d)
    (hp : 1 ≤ p) (hq : (d : ℕ∞) ≤ q) :
    spreadingNumber G p q = percolationNumber G p := by
  simp only [spreadingNumber_def, percolationNumber_def,
    isSpreadingSet_iff_isPercolatingSet_of_isRegularOfDegree hreg hp hq]

/-- Every `(p, q)`-spreading set (`2 ≤ p`) is both a `(p, q + 1)`-spreading set and a
`(p - 1, q)`-spreading set. -/
theorem obs_basic_set {G : SimpleGraph V} {p : ℕ} (hp : 2 ≤ p) (q : ℕ∞) {P : Set V}
    (hP : IsSpreadingSet G p q P) :
    IsSpreadingSet G p (q + 1) P ∧ IsSpreadingSet G (p - 1) q P :=
  ⟨hP.of_le_params le_rfl le_self_add,
    hP.of_le_params (Nat.sub_lt (Nat.zero_lt_of_lt hp) Nat.zero_lt_one).le le_rfl⟩

/-- Monotonicity of spreading numbers in `p` and `q`: for `2 ≤ p`,
$\sigma_{(p, q + 1)}(G) \le \sigma_{(p, q)}(G)$ and
$\sigma_{(p - 1, q)}(G) \le \sigma_{(p, q)}(G)$. -/
theorem obs_basic (G : SimpleGraph V) {p : ℕ} (hp : 2 ≤ p) (q : ℕ∞) :
    spreadingNumber G p (q + 1) ≤ spreadingNumber G p q ∧
      spreadingNumber G (p - 1) q ≤ spreadingNumber G p q := by
  obtain ⟨P, hP, hcard⟩ := exists_isSpreadingSet_ncard_eq G p q
  obtain ⟨h1, h2⟩ := obs_basic_set hp q hP
  exact ⟨hcard ▸ spreadingNumber_le_of_isSpreadingSet h1,
    hcard ▸ spreadingNumber_le_of_isSpreadingSet h2⟩

/-- Every connected cubic graph `G` has `(1, 2)`-spreading number `2`. -/
theorem spreadingNumber_one_two_of_cubic [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3) :
    spreadingNumber G 1 2 = 2 := by
  classical
  have hne : Nonempty V := hconn.nonempty
  obtain ⟨u₀⟩ := hne
  have hdeg₀ : 0 < (G.neighborFinset u₀).card := by
    rw [G.card_neighborFinset_eq_degree, hcub u₀]; omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hdeg₀
  have hadj₀ : G.Adj u₀ v₀ := (G.mem_neighborFinset u₀ v₀).mp hv₀
  refine le_antisymm ?_ ?_
  · let B : Set V := {u₀, v₀}
    let C : Set V := spreadingClosure G 1 2 B
    have hu₀C : u₀ ∈ C := subset_spreadingClosure G 1 2 B (by simp [B])
    have hv₀C : v₀ ∈ C := subset_spreadingClosure G 1 2 B (by simp [B])
    have hstep_adj : ∀ x z : V, x ∈ C → (G.neighborSet x ∩ C).Nonempty → G.Adj x z →
        z ∈ C ∧ (G.neighborSet z ∩ C).Nonempty := by
      intro x z hxC ⟨y, hyx, hyC⟩ hxz
      have hzC : z ∈ C := by
        refine mem_spreadingClosure_of_step
          (Set.one_le_encard_iff_nonempty.mpr ⟨x, hxz.symm, hxC⟩) ⟨x, ⟨hxz.symm, hxC⟩, ?_⟩
        have hsub : insert y (G.neighborSet x \ C) ⊆ G.neighborSet x :=
          Set.insert_subset hyx Set.sdiff_subset
        have hny : y ∉ G.neighborSet x \ C := fun h ↦ h.2 hyC
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_insert_of_notMem hny (Set.toFinite _),
          ncard_neighborSet_of_isRegularOfDegree hcub x] at hle
        rw [← (Set.toFinite (G.neighborSet x \ C)).cast_ncard_eq]
        change ((G.neighborSet x \ C).ncard : ℕ∞) ≤ ((2 : ℕ) : ℕ∞)
        exact (Nat.cast_le (α := ℕ∞)).mpr (by omega)
      exact ⟨hzC, ⟨x, hxz.symm, hxC⟩⟩
    have hwalk : ∀ {w : V} (p : G.Walk u₀ w), w ∈ C ∧ (G.neighborSet w ∩ C).Nonempty := by
      intro w p; induction p with
      | nil => exact ⟨hu₀C, ⟨v₀, hadj₀, hv₀C⟩⟩
      | @cons a b c hab _ ih =>
        have hreach : ∀ {x y : V}, G.Walk x y →
            x ∈ C ∧ (G.neighborSet x ∩ C).Nonempty →
            y ∈ C ∧ (G.neighborSet y ∩ C).Nonempty := by
          intro x y q; induction q with
          | nil => exact id
          | cons hxy _ ihq => exact fun hx ↦ ihq (hstep_adj _ _ hx.1 hx.2 hxy)
        exact hreach (.cons hab ‹_›) ⟨hu₀C, ⟨v₀, hadj₀, hv₀C⟩⟩
    have hspread : IsSpreadingSet G 1 2 B :=
      (isSpreadingSet_iff G 1 2 B).mpr
        (Set.eq_univ_iff_forall.mpr fun w ↦ (hconn u₀ w).elim fun p ↦ (hwalk p).1)
    exact (spreadingNumber_le_of_isSpreadingSet hspread).trans_eq (Set.ncard_pair hadj₀.ne)
  · refine le_spreadingNumber_iff.mpr fun B hB ↦ ?_
    by_contra hlt
    have hle1 : B.ncard ≤ 1 := by omega
    have hfix : spreadingStep G 1 2 B = B := by
      rcases Nat.eq_zero_or_pos B.ncard with h0 | hpos
      · have hB0 : B = ∅ := (Set.ncard_eq_zero (Set.toFinite B)).mp h0
        subst hB0; ext w; simp
      · have h1 : B.ncard = 1 := by omega
        obtain ⟨u, rfl⟩ := Set.ncard_eq_one.mp h1
        refine Set.Subset.antisymm (fun w hw ↦ ?_) (subset_spreadingStep G 1 2 {u})
        rcases (mem_spreadingStep G 1 2 {u} w).mp hw with hw | ⟨_, x, hx, hcard⟩
        · exact hw
        · obtain rfl : x = u := hx.2
          have hsdiff : G.neighborSet x \ {x} = G.neighborSet x :=
            (Set.disjoint_singleton_right.mpr (G.loopless.irrefl x)).sdiff_eq_left
          rw [hsdiff, encard_neighborSet_of_isRegularOfDegree hcub x] at hcard
          exact absurd hcard (by decide)
    have hiter : ∀ n : ℕ, (spreadingStep G 1 2)^[n] B = B := fun n ↦
      Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, hfix]) n
    have hcl : spreadingClosure G 1 2 B = B := by ext w; simp [mem_spreadingClosure, hiter]
    have huniv : B = Set.univ := (((isSpreadingSet_iff G 1 2 B).mp hB).symm.trans hcl).symm
    have hcardV : 4 ≤ Fintype.card V := by
      have hsub : insert u₀ (G.neighborFinset u₀) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u₀),
        G.card_neighborFinset_eq_degree, hcub u₀, Finset.card_univ] at hle
      omega
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card] at hle1
    omega

/-- Every connected cubic graph `G` has `(1, q)`-spreading number `1` for all `3 ≤ q`. -/
theorem spreadingNumber_one_of_three_le_of_cubic [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3) {q : ℕ∞}
    (hq : 3 ≤ q) : spreadingNumber G 1 q = 1 := by
  rw [spreadingNumber_eq_percolationNumber_of_isRegularOfDegree hcub le_rfl hq]
  obtain ⟨u₀⟩ := hconn.nonempty
  refine le_antisymm ?_ ?_
  · let C : Set V := percolationClosure G 1 {u₀}
    have hu₀ : u₀ ∈ C := subset_percolationClosure G 1 {u₀} (Set.mem_singleton u₀)
    have hreach : ∀ {x y : V}, G.Walk x y → x ∈ C → y ∈ C := by
      intro x y p; induction p with
      | nil => exact id
      | @cons a b c hab _ ih =>
        intro hx
        exact ih (mem_percolationClosure_of_encard_le
          (Set.one_le_encard_iff_nonempty.mpr ⟨a, hab.symm, hx⟩))
    have hperc : IsPercolatingSet G 1 {u₀} :=
      (isPercolatingSet_iff G 1 {u₀}).mpr
        (Set.eq_univ_iff_forall.mpr fun w ↦ (hconn u₀ w).elim fun p ↦ hreach p hu₀)
    simpa using percolationNumber_le_of_isPercolatingSet hperc
  · refine le_percolationNumber_iff.mpr fun B hB ↦ ?_
    by_contra h0
    have hB0 : B = ∅ := (Set.ncard_eq_zero (Set.toFinite B)).mp (by omega)
    subst hB0
    have hstep0 : percolationStep G 1 ∅ = ∅ := by ext w; simp
    have hiter : ∀ n : ℕ, (percolationStep G 1)^[n] ∅ = ∅ := fun n ↦
      Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, hstep0]) n
    have hcl : percolationClosure G 1 ∅ = ∅ := by ext w; simp [mem_percolationClosure, hiter]
    have hempty : (Set.univ : Set V) = ∅ := ((isPercolatingSet_iff G 1 ∅).mp hB).symm.trans hcl
    exact Set.notMem_empty u₀ (hempty ▸ Set.mem_univ u₀)

/-- Every cubic graph `G` has `(p, q)`-spreading number `Fintype.card V` whenever `4 ≤ p`. -/
theorem spreadingNumber_of_four_le_of_cubic [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) {p : ℕ} (hp : 4 ≤ p) (q : ℕ∞) :
    spreadingNumber G p q = Fintype.card V := by
  refine le_antisymm ?_ ?_
  · simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
      spreadingNumber_le_of_isSpreadingSet (isSpreadingSet_univ G p q)
  · refine le_spreadingNumber_iff.mpr fun B hB ↦ ?_
    have hfix : spreadingStep G p q B = B := by
      refine Set.Subset.antisymm (fun w hw ↦ ?_) (subset_spreadingStep G p q B)
      rcases (mem_spreadingStep G p q B w).mp hw with hwB | ⟨hcard, _⟩
      · exact hwB
      · exfalso
        have hle : (G.neighborSet w ∩ B).encard ≤ (3 : ℕ∞) :=
          (Set.encard_le_encard Set.inter_subset_left).trans_eq
            (encard_neighborSet_of_isRegularOfDegree hcub w)
        have h4 : (4 : ℕ∞) ≤ (3 : ℕ∞) :=
          (((Nat.cast_le (α := ℕ∞)).mpr hp).trans hcard).trans hle
        exact absurd h4 (by decide)
    have hiter : ∀ n : ℕ, (spreadingStep G p q)^[n] B = B := fun n ↦
      Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, hfix]) n
    have hcl : spreadingClosure G p q B = B := by ext w; simp [mem_spreadingClosure, hiter]
    have huniv : B = Set.univ := (((isSpreadingSet_iff G p q B).mp hB).symm.trans hcl).symm
    simp [huniv, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- The `(2, 3)`-spreading number of the complete graph $K_4$ equals `2`. -/
theorem spreadingNumber_two_three_completeGraph_fin_four :
    spreadingNumber (completeGraph (Fin 4)) 2 3 = 2 := by
  have hcub : (completeGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by simp
  rw [spreadingNumber_eq_percolationNumber_of_isRegularOfDegree hcub (by omega) (q := 3) (by rfl)]
  exact percolationNumber_completeGraph_fin_four_two

/-- The `(2, 2)`-spreading number of the complete graph $K_4$ equals `2`. -/
theorem spreadingNumber_two_two_completeGraph_fin_four :
    spreadingNumber (completeGraph (Fin 4)) 2 2 = 2 := by
  refine le_antisymm ?_ ?_
  · let B : Set (Fin 4) := {0, 1}
    have hsdiff : ((completeGraph (Fin 4)).neighborSet 0 \ B).encard ≤ 2 := by
      have heq : (completeGraph (Fin 4)).neighborSet 0 \ B = {2, 3} := by
        ext x; fin_cases x <;> simp [B]
      rw [heq, Set.encard_pair (by decide : (2 : Fin 4) ≠ 3)]
    have hstep : spreadingStep (completeGraph (Fin 4)) 2 2 B = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun w ↦ (mem_spreadingStep _ 2 2 B w).mpr ?_
      fin_cases w
      · exact Or.inl (by simp [B])
      · exact Or.inl (by simp [B])
      · refine Or.inr ⟨?_, 0, ⟨by decide, by simp [B]⟩, hsdiff⟩
        change (2 : ℕ∞) ≤ ((completeGraph (Fin 4)).neighborSet 2 ∩ B).encard
        have heq : (completeGraph (Fin 4)).neighborSet 2 ∩ B = B := by
          ext x; fin_cases x <;> simp [B]
        rw [heq, Set.encard_pair (by decide : (0 : Fin 4) ≠ 1)]
      · refine Or.inr ⟨?_, 0, ⟨by decide, by simp [B]⟩, hsdiff⟩
        change (2 : ℕ∞) ≤ ((completeGraph (Fin 4)).neighborSet 3 ∩ B).encard
        have heq : (completeGraph (Fin 4)).neighborSet 3 ∩ B = B := by
          ext x; fin_cases x <;> simp [B]
        rw [heq, Set.encard_pair (by decide : (0 : Fin 4) ≠ 1)]
    have hspread : IsSpreadingSet (completeGraph (Fin 4)) 2 2 B := by
      rw [isSpreadingSet_iff, spreadingClosure_def]
      exact Set.eq_univ_of_univ_subset (hstep ▸ Set.subset_iUnion
        (fun n ↦ (spreadingStep (completeGraph (Fin 4)) 2 2)^[n] B) 1)
    exact (spreadingNumber_le_of_isSpreadingSet hspread).trans_eq
      (Set.ncard_pair (by decide : (0 : Fin 4) ≠ 1))
  · have hobs := (obs_basic (completeGraph (Fin 4)) (p := 2) le_rfl 2).1
    simpa [show (2 : ℕ∞) + 1 = 3 from rfl, spreadingNumber_two_three_completeGraph_fin_four]
      using hobs

end EquivalencesAndEvaluations

end Papers.arxiv_2411_14889

end
