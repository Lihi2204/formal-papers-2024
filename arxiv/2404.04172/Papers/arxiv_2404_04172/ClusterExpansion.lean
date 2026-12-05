module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghoon Kim, Tomotaka Kuwahara, Keiji
   Saito, "Thermal Area Law in Long-Range Interacting Systems", arXiv:2404.04172 (v3),
   https://arxiv.org/abs/2404.04172, DOI: https://doi.org/10.1103/PhysRevLett.134.020402.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04172.DoubledSpace

/-!
# Reachability Cluster Expansion Factorization (`Eq. decomp_cl_and_cl-co`)

This module proves the reachability-based cluster expansion factorization of quantum Gibbs
correlations into connected cluster tuples and complement Gibbs exponentials (Supplementary
Material Section III `sec3`, `Eq. decomp_cl_and_cl-co` of Kim–Kuwahara–Saito, *Thermal Area Law
in Long-Range Interacting Systems*, `arXiv:2404.04172v3`, PRL 134, 020402 (2025)), using only
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2404.04172».activeSubsets`, `siteLiftPlus`, `reachableStep`, `clusterSpan`,
  `connectedTuples`: active support sets, doubled-space interaction terms, BFS reachability steps,
  and connected cluster tuples.
- `Papers.«arxiv-2404.04172».clusterExpansion_corFun_eq`: exact cluster-expansion identity
  `corFun Λ ρ_β (inclusion hX OX) (inclusion hY OY) = Z⁻² * ∑' s, ((-β)^s / s!) * ...`.

## Source correspondence

`Thermal_area_main.tex` (`v3`, SM Section `sec3`):
- Reachability decomposition and vanishing of disconnected terms (Lemma `Cluster_lemma`,
  `correlation_expansion`): `reachableStep`, `clusterSpan`.
- Factorization of `ρ_cl` into connected products and complement Gibbs exponentials
  (`Eq. decomp_cl_and_cl-co`): `connectedTuples`, `clusterExpansion_corFun_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_04172

open Matrix TauCeti.QuantumSpin
open scoped Kronecker Matrix.Norms.L2Operator

/-! ### Section 1: Active Supports, Doubled-Space Terms, and Reachability -/

section Reachability

/-- Active nonempty subsets of `Λ` of size at most `k`. -/
def activeSubsets {D : ℕ} {S : Type*} (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S)
    (Λ : Finset (Site D)) (k : ℕ) : Finset (Finset (Site D)) :=
  let _ := Φ
  Λ.powerset.filter fun Z ↦ Z.Nonempty ∧ Z.card ≤ k

theorem activeSubsets_def {D : ℕ} {S : Type*}
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ : Finset (Site D)) (k : ℕ) :
    activeSubsets Φ Λ k = Λ.powerset.filter fun Z ↦ Z.Nonempty ∧ Z.card ≤ k := by rfl

/-- Total doubled-space local term `h_Z^{(+)}` on `Λ` (`0` if `Z ⊈ Λ`). -/
def siteLiftPlus {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S)
    (Λ Z : Finset (Site D)) :
    Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ :=
  if h : Z ⊆ Λ then liftPlus (inclusion h (Φ Z)) else 0

theorem siteLiftPlus_def {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ Z : Finset (Site D)) :
    siteLiftPlus Φ Λ Z =
      if h : Z ⊆ Λ then liftPlus (inclusion h (Φ Z)) else 0 := by rfl

private lemma siteLiftPlus_eq_of_subset {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) {Λ Z : Finset (Site D)} (h : Z ⊆ Λ) :
    siteLiftPlus Φ Λ Z = liftPlus (inclusion h (Φ Z)) := by
  rw [siteLiftPlus_def, dite_eq_left_of_eq_true (eq_true h)]

private lemma liftPlus_sum {L S ι : Type*} [DecidableEq S]
    {Λ : Finset L} (s : Finset ι) (g : ι → Matrix (Λ → S) (Λ → S) ℂ) :
    liftPlus (∑ x ∈ s, g x) = ∑ x ∈ s, liftPlus (g x) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, liftPlus_add, ih]

private lemma liftPlus_localHamiltonian_eq_sum {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ : Finset (Site D)} {k : ℕ}
    (hk : IsKLocal Φ k) :
    liftPlus (Φ.localHamiltonian Λ) = ∑ Z ∈ activeSubsets Φ Λ k, siteLiftPlus Φ Λ Z := by
  rw [Φ.localHamiltonian_def, liftPlus_sum]
  have hconv :
      (∑ Z ∈ Λ.powerset.attach, liftPlus (inclusion (Finset.mem_powerset.1 Z.2) (Φ Z))) =
        ∑ Z ∈ Λ.powerset.attach, siteLiftPlus Φ Λ Z :=
    Finset.sum_congr rfl fun Z _ ↦
      (siteLiftPlus_eq_of_subset Φ (Finset.mem_powerset.1 Z.2)).symm
  rw [hconv, Finset.sum_attach Λ.powerset (fun Z ↦ siteLiftPlus Φ Λ Z),
    ← Finset.sum_filter_add_sum_filter_not Λ.powerset (fun Z ↦ Z.Nonempty ∧ Z.card ≤ k)]
  have hzero : ∑ Z ∈ Λ.powerset.filter (fun Z ↦ ¬(Z.Nonempty ∧ Z.card ≤ k)),
      siteLiftPlus Φ Λ Z = 0 := by
    refine Finset.sum_eq_zero fun Z hZ ↦ ?_
    obtain ⟨hZΛ, hnot⟩ := Finset.mem_filter.mp hZ
    rw [siteLiftPlus_eq_of_subset Φ (Finset.mem_powerset.mp hZΛ)]
    rcases not_and_or.mp hnot with hne | hcard
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [Φ.apply_empty, map_zero, liftPlus_zero]
    · rw [hk.apply_eq_zero (lt_of_not_ge hcard), map_zero, liftPlus_zero]
  rw [hzero, add_zero, activeSubsets_def]

private lemma liftPlus_inclusion_localHamiltonian_sdiff_eq_sum {D : ℕ} {S : Type*} [Fintype S]
    [DecidableEq S] {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ V : Finset (Site D)}
    {k : ℕ} (hk : IsKLocal Φ k) :
    liftPlus (inclusion Finset.sdiff_subset (Φ.localHamiltonian (Λ \ V))) =
      ∑ Z ∈ (activeSubsets Φ Λ k).filter (fun Z ↦ Disjoint Z V), siteLiftPlus Φ Λ Z := by
  rw [Φ.localHamiltonian_def, map_sum, liftPlus_sum]
  simp_rw [inclusion_inclusion]
  have hconv :
      (∑ Z ∈ (Λ \ V).powerset.attach,
          liftPlus (inclusion ((Finset.mem_powerset.1 Z.2).trans Finset.sdiff_subset) (Φ Z))) =
        ∑ Z ∈ (Λ \ V).powerset.attach, siteLiftPlus Φ Λ Z :=
    Finset.sum_congr rfl fun Z _ ↦
      (siteLiftPlus_eq_of_subset Φ ((Finset.mem_powerset.1 Z.2).trans Finset.sdiff_subset)).symm
  rw [hconv, Finset.sum_attach (Λ \ V).powerset (fun Z ↦ siteLiftPlus Φ Λ Z),
    ← Finset.sum_filter_add_sum_filter_not (Λ \ V).powerset (fun Z ↦ Z.Nonempty ∧ Z.card ≤ k)]
  have hzero : ∑ Z ∈ (Λ \ V).powerset.filter (fun Z ↦ ¬(Z.Nonempty ∧ Z.card ≤ k)),
      siteLiftPlus Φ Λ Z = 0 := by
    refine Finset.sum_eq_zero fun Z hZ ↦ ?_
    obtain ⟨hZΛ, hnot⟩ := Finset.mem_filter.mp hZ
    rw [siteLiftPlus_eq_of_subset Φ ((Finset.mem_powerset.mp hZΛ).trans Finset.sdiff_subset)]
    rcases not_and_or.mp hnot with hne | hcard
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [Φ.apply_empty, map_zero, liftPlus_zero]
    · rw [hk.apply_eq_zero (lt_of_not_ge hcard), map_zero, liftPlus_zero]
  rw [hzero, add_zero, activeSubsets_def, Finset.filter_comm]
  congr 1
  ext Z; simp [Finset.mem_powerset, Finset.subset_sdiff, and_comm, and_left_comm]

/-- Reachability BFS step `(R_t, S_t)` starting from seed set `X` across a tuple
`Z : Fin m → Finset (Site D)`. -/
def reachableStep {D : ℕ} (X : Finset (Site D)) {m : ℕ} (Z : Fin m → Finset (Site D)) :
    ℕ → Finset (Fin m) × Finset (Site D)
  | 0 => (∅, X)
  | t + 1 =>
      let S_t := (reachableStep X Z t).2
      let R' := Finset.univ.filter fun r : Fin m ↦ ¬Disjoint (Z r) S_t
      (R', X ∪ R'.biUnion Z)

theorem reachableStep_def {D : ℕ} (X : Finset (Site D)) {m : ℕ} (Z : Fin m → Finset (Site D)) :
    (reachableStep X Z 0 = (∅, X)) ∧
      ∀ t, reachableStep X Z (t + 1) =
        let S_t := (reachableStep X Z t).2
        let R' := Finset.univ.filter fun r : Fin m ↦ ¬Disjoint (Z r) S_t
        (R', X ∪ R'.biUnion Z) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- Total site span `X ∪ ⋃_j f(j)` covered by a cluster tuple `f`. -/
def clusterSpan {D : ℕ} (X : Finset (Site D)) {s : ℕ} (f : Fin s → Finset (Site D)) :
    Finset (Site D) :=
  X ∪ Finset.univ.biUnion f

theorem clusterSpan_def {D : ℕ} (X : Finset (Site D)) {s : ℕ} (f : Fin s → Finset (Site D)) :
    clusterSpan X f = X ∪ Finset.univ.biUnion f := by rfl

/-- Connected tuples of length `s` from `X` to `Y`: every element of `f` is reachable from `X`,
and the span meets `Y`. -/
def connectedTuples {D : ℕ} {S : Type*} (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S)
    (Λ : Finset (Site D)) (k : ℕ) (X Y : Finset (Site D)) (s : ℕ) :
    Finset (Fin s → Finset (Site D)) :=
  (Fintype.piFinset fun _ : Fin s ↦ activeSubsets Φ Λ k).filter fun f ↦
    (reachableStep X f s).1 = Finset.univ ∧ ¬Disjoint Y (clusterSpan X f)

theorem connectedTuples_def {D : ℕ} {S : Type*}
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ : Finset (Site D)) (k : ℕ)
    (X Y : Finset (Site D)) (s : ℕ) :
    connectedTuples Φ Λ k X Y s =
      (Fintype.piFinset fun _ : Fin s ↦ activeSubsets Φ Λ k).filter fun f ↦
        (reachableStep X f s).1 = Finset.univ ∧ ¬Disjoint Y (clusterSpan X f) := by rfl

private lemma reachableStep_subset_clusterSpan {D : ℕ} (X : Finset (Site D)) {m : ℕ}
    (Z : Fin m → Finset (Site D)) : ∀ t : ℕ, (reachableStep X Z t).2 ⊆ clusterSpan X Z
  | 0 => Finset.subset_union_left
  | _ + 1 => Finset.union_subset Finset.subset_union_left
      ((Finset.biUnion_subset_biUnion_of_subset_left Z (Finset.subset_univ _)).trans
        Finset.subset_union_right)

private lemma subset_reachableStep_snd {D : ℕ} (X : Finset (Site D)) {m : ℕ}
    (Z : Fin m → Finset (Site D)) : ∀ t : ℕ, X ⊆ (reachableStep X Z t).2
  | 0 => Finset.Subset.rfl
  | _ + 1 => Finset.subset_union_left

private lemma reachableStep_mono {D : ℕ} (X : Finset (Site D)) {m : ℕ}
    (Z : Fin m → Finset (Site D)) :
    ∀ t : ℕ,
      (reachableStep X Z t).1 ⊆ (reachableStep X Z (t + 1)).1 ∧
        (reachableStep X Z t).2 ⊆ (reachableStep X Z (t + 1)).2
  | 0 => ⟨Finset.empty_subset _, Finset.subset_union_left⟩
  | t + 1 => by
    have ih := (reachableStep_mono X Z t).2
    have hR : (reachableStep X Z (t + 1)).1 ⊆ (reachableStep X Z (t + 2)).1 := by
      intro r hr
      change r ∈ Finset.univ.filter fun r ↦ ¬Disjoint (Z r) (reachableStep X Z t).2 at hr
      change r ∈ Finset.univ.filter fun r ↦ ¬Disjoint (Z r) (reachableStep X Z (t + 1)).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact fun hd ↦ hr (hd.mono_right ih)
    exact ⟨hR, Finset.union_subset Finset.subset_union_left
      ((Finset.biUnion_subset_biUnion_of_subset_left Z hR).trans Finset.subset_union_right)⟩

private lemma reachableStep_fst_mono_le {D : ℕ} (X : Finset (Site D)) {m : ℕ}
    (Z : Fin m → Finset (Site D)) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (reachableStep X Z t₁).1 ⊆ (reachableStep X Z t₂).1 := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (reachableStep_mono X Z _).1

private lemma reachableStep_snd_eq_succ_of_fst_eq {D : ℕ} (X : Finset (Site D)) {m : ℕ}
    (Z : Fin m → Finset (Site D)) {t : ℕ}
    (heq : (reachableStep X Z t).1 = (reachableStep X Z (t + 1)).1) :
    (reachableStep X Z t).2 = (reachableStep X Z (t + 1)).2 := by
  cases t with
  | zero =>
    rw [(reachableStep_def X Z).1, (reachableStep_def X Z).2] at heq ⊢
    dsimp only at heq ⊢
    rw [← heq, Finset.biUnion_empty, Finset.union_empty]
  | succ u =>
    rw [(reachableStep_def X Z).2, (reachableStep_def X Z).2] at heq ⊢
    exact congrArg (fun I ↦ X ∪ I.biUnion Z) heq

private lemma reachableStep_fst_eq_succ_of_eq {D : ℕ} (X : Finset (Site D)) {m : ℕ}
    (Z : Fin m → Finset (Site D)) {t : ℕ}
    (heq : (reachableStep X Z t).1 = (reachableStep X Z (t + 1)).1) :
    (reachableStep X Z (t + 1)).1 = (reachableStep X Z (t + 2)).1 ∧
      (reachableStep X Z (t + 1)).2 = (reachableStep X Z (t + 2)).2 := by
  have hS := reachableStep_snd_eq_succ_of_fst_eq X Z heq
  have hR : (reachableStep X Z (t + 1)).1 = (reachableStep X Z (t + 2)).1 := by
    rw [(reachableStep_def X Z).2, (reachableStep_def X Z).2, hS]
  refine ⟨hR, ?_⟩
  rw [(reachableStep_def X Z).2, (reachableStep_def X Z).2]
  exact congrArg (fun I ↦ X ∪ I.biUnion Z) hR

private lemma reachableStep_stabilize {D : ℕ} (X : Finset (Site D)) {m : ℕ}
    (Z : Fin m → Finset (Site D)) :
    (reachableStep X Z m).1 = (reachableStep X Z (m + 1)).1 ∧
      (reachableStep X Z m).2 = (reachableStep X Z (m + 1)).2 := by
  by_cases hex : ∃ t < m, (reachableStep X Z t).1 = (reachableStep X Z (t + 1)).1
  · obtain ⟨t, htm, heq⟩ := hex
    have hconst : ∀ d : ℕ,
        (reachableStep X Z (t + d)).1 = (reachableStep X Z (t + d + 1)).1 ∧
          (reachableStep X Z (t + d)).2 = (reachableStep X Z (t + d + 1)).2 := by
      intro d; induction d with
      | zero => exact ⟨heq, reachableStep_snd_eq_succ_of_fst_eq X Z heq⟩
      | succ d ih => exact reachableStep_fst_eq_succ_of_eq X Z ih.1
    simpa [Nat.add_sub_of_le htm.le] using hconst (m - t)
  · push Not at hex
    have hcard : ∀ t ≤ m, t ≤ (reachableStep X Z t).1.card := by
      intro t ht; induction t with
      | zero => simp
      | succ t ih =>
        have hlt := Finset.ssubset_iff_subset_ne.mpr
          ⟨(reachableStep_mono X Z t).1, hex t ht⟩
        have hc := Finset.card_lt_card hlt
        have := ih (Nat.le_of_succ_le ht)
        omega
    have hm : Fintype.card (Fin m) ≤ (reachableStep X Z m).1.card := by
      simpa [Fintype.card_fin] using hcard m le_rfl
    have huniv : (reachableStep X Z m).1 = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hm)
    have hsub := (reachableStep_mono X Z m).1
    rw [huniv] at hsub
    have huniv1 : (reachableStep X Z (m + 1)).1 = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun r ↦ hsub (Finset.mem_univ r)
    refine ⟨huniv.trans huniv1.symm, ?_⟩
    cases m with
    | zero =>
      rw [(reachableStep_def X Z).1, (reachableStep_def X Z).2]
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion]
      constructor
      · exact Or.inl
      · rintro (hx | ⟨r, _⟩)
        · exact hx
        · exact r.elim0
    | succ n =>
      rw [(reachableStep_def X Z).2, (reachableStep_def X Z).2]
      exact congrArg (fun I ↦ X ∪ I.biUnion Z) (huniv.trans huniv1.symm)

private lemma reachableStep_eq_of_le {D : ℕ} (X : Finset (Site D)) {m : ℕ}
    (Z : Fin m → Finset (Site D)) {t : ℕ} (ht : m ≤ t) :
    (reachableStep X Z t).1 = (reachableStep X Z m).1 ∧
      (reachableStep X Z t).2 = (reachableStep X Z m).2 := by
  have hs := reachableStep_stabilize X Z
  have hconst : ∀ d : ℕ,
      (reachableStep X Z (m + d)).1 = (reachableStep X Z m).1 ∧
        (reachableStep X Z (m + d)).2 = (reachableStep X Z m).2 := by
    intro d; induction d with
    | zero => exact ⟨rfl, rfl⟩
    | succ d ih =>
      have hR1 : (reachableStep X Z (m + d + 1)).1 = (reachableStep X Z m).1 := by
        calc (reachableStep X Z (m + d + 1)).1
            = Finset.univ.filter (fun r ↦ ¬Disjoint (Z r) (reachableStep X Z (m + d)).2) := rfl
          _ = Finset.univ.filter (fun r ↦ ¬Disjoint (Z r) (reachableStep X Z m).2) := by
              rw [ih.2]
          _ = (reachableStep X Z (m + 1)).1 := rfl
          _ = (reachableStep X Z m).1 := hs.1.symm
      have hS1 : (reachableStep X Z (m + d + 1)).2 = (reachableStep X Z m).2 := by
        calc (reachableStep X Z (m + d + 1)).2
            = X ∪ (reachableStep X Z (m + d + 1)).1.biUnion Z := rfl
          _ = X ∪ (reachableStep X Z (m + 1)).1.biUnion Z := by rw [hR1, hs.1]
          _ = (reachableStep X Z (m + 1)).2 := rfl
          _ = (reachableStep X Z m).2 := hs.2.symm
      exact ⟨hR1, hS1⟩
  simpa [Nat.add_sub_of_le ht] using hconst (t - m)

private lemma reachableStep_snd_eq_clusterSpan_of_eq_univ {D : ℕ} (X : Finset (Site D)) {s : ℕ}
    (Z : Fin s → Finset (Site D)) (h : (reachableStep X Z s).1 = Finset.univ) :
    (reachableStep X Z s).2 = clusterSpan X Z := by
  cases s with
  | zero =>
    simp [reachableStep, clusterSpan_def]
  | succ u =>
    exact congrArg (fun I ↦ X ∪ I.biUnion Z) h

private lemma trace_vanishes_of_disjoint_reachableStep {D : ℕ} {S : Type*} [Fintype S]
    [DecidableEq S] {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S}
    {Λ X Y : Finset (Site D)} {k m : ℕ}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ)
    {f : Fin m → Finset (Site D)}
    (hf : f ∈ Fintype.piFinset fun _ : Fin m ↦ activeSubsets Φ Λ k)
    (hdisj : Disjoint Y (reachableStep X f m).2) :
    ((List.ofFn fun r ↦ siteLiftPlus Φ Λ (f r)).prod *
      liftLeft (inclusion hX OX) * liftMinus (inclusion hY OY)).trace = 0 := by
  have hfΛ : ∀ r : Fin m, f r ⊆ Λ := fun r ↦ by
    have hmem := Fintype.mem_piFinset.mp hf r
    rw [activeSubsets_def, Finset.mem_filter, Finset.mem_powerset] at hmem
    exact hmem.1
  have hprod : (List.ofFn fun r ↦ siteLiftPlus Φ Λ (f r)).prod =
      (List.ofFn fun r ↦ liftPlus (inclusion (hfΛ r) (Φ (f r)))).prod :=
    congrArg List.prod (congrArg List.ofFn (funext fun r ↦ siteLiftPlus_eq_of_subset Φ (hfΛ r)))
  rw [hprod]
  refine cluster_lemma_of_subset hX hY hfΛ OX OY (fun r ↦ Φ (f r))
    (subset_reachableStep_snd X f m) hdisj fun r ↦ ?_
  by_cases hr : r ∈ (reachableStep X f m).1
  · cases m with
    | zero => exact r.elim0
    | succ n =>
      exact Or.inl ((Finset.subset_biUnion_of_mem f hr).trans Finset.subset_union_right)
  · have hr1 : r ∉ (reachableStep X f (m + 1)).1 := by
      rwa [← (reachableStep_stabilize X f).1]
    simp only [reachableStep, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr1
    exact Or.inr hr1

end Reachability

/-! ### Section 2: Cluster Expansion Factorization -/

section ExpansionTheorem

private lemma sum_pow_eq_sum_piFinset {ι R : Type*} [Semiring R]
    (s : Finset ι) (M : ι → R) :
    ∀ m : ℕ, (∑ Z ∈ s, M Z) ^ m =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin m ↦ s), (List.ofFn fun r ↦ M (f r)).prod
  | 0 => by
    rw [pow_zero, Finset.sum_eq_single Fin.elim0]
    · simp
    · intro g _ hg; exact absurd (Subsingleton.elim g Fin.elim0) hg
    · intro h; exact absurd (Fintype.mem_piFinset.mpr fun r ↦ r.elim0) h
  | m + 1 => by
    rw [pow_succ', sum_pow_eq_sum_piFinset s M m, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij' (fun p _ ↦ Fin.cons p.1 p.2) (fun g _ ↦ (g 0, Fin.tail g))
      (fun p hp ↦ ?_) (fun g hg ↦ ?_) (fun p _ ↦ by simp)
      (fun g _ ↦ Fin.cons_self_tail g) (fun p _ ↦ ?_)
    · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      exact Fintype.mem_piFinset.mpr (Fin.cases hp1 (Fintype.mem_piFinset.mp hp2))
    · have hg' := Fintype.mem_piFinset.mp hg
      exact Finset.mem_product.mpr ⟨hg' 0, Fintype.mem_piFinset.mpr fun j ↦ hg' j.succ⟩
    · simp only [List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]

private lemma commute_list_prod_of_forall {R : Type*} [Monoid R] {a : R}
    {L : List R} (h : ∀ x ∈ L, Commute a x) : Commute a L.prod := by
  induction L with
  | nil => exact Commute.one_right a
  | cons b t ih =>
    rw [List.prod_cons]
    exact (h b List.mem_cons_self).mul_right (ih fun x hx ↦ h x (List.mem_cons_of_mem b hx))

private lemma list_prod_commute_filter {ι R : Type*} [Monoid R] (l : List ι) (p : ι → Prop)
    [DecidablePred p] (M : ι → R)
    (hcomm : ∀ a ∈ l, p a → ∀ b ∈ l, ¬p b → Commute (M a) (M b)) :
    (l.map M).prod =
      ((l.filter p).map M).prod * ((l.filter fun x ↦ ¬p x).map M).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have iht := ih fun x hx hpx y hy hny ↦
      hcomm x (List.mem_cons_of_mem a hx) hpx y (List.mem_cons_of_mem a hy) hny
    by_cases ha : p a
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, decide_eq_true_eq, ha,
        ↓reduceIte, not_true_eq_false, iht, mul_assoc]
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, decide_eq_true_eq, ha,
        ↓reduceIte, not_false_eq_true]
      rw [iht, ← mul_assoc, ← mul_assoc]
      congr 1
      refine (commute_list_prod_of_forall (R := R) (a := M a)
        (L := (t.filter p).map M) fun y hy ↦ ?_).eq
      rw [List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [List.mem_filter] at hx
      exact (hcomm x (List.mem_cons_of_mem a hx.1) (of_decide_eq_true hx.2) a
        List.mem_cons_self ha).symm

private lemma commute_siteLiftPlus_of_disjoint {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) {Λ Z₁ Z₂ : Finset (Site D)}
    (h₁ : Z₁ ⊆ Λ) (h₂ : Z₂ ⊆ Λ) (hd : Disjoint Z₁ Z₂) :
    Commute (siteLiftPlus Φ Λ Z₁) (siteLiftPlus Φ Λ Z₂) := by
  rw [siteLiftPlus_eq_of_subset Φ h₁, siteLiftPlus_eq_of_subset Φ h₂]
  have hc := commute_inclusion_inclusion h₁ h₂ hd (Φ Z₁) (Φ Z₂)
  rw [liftPlus_def, liftPlus_def]
  have h11 : Commute (liftLeft (inclusion h₁ (Φ Z₁))) (liftLeft (inclusion h₂ (Φ Z₂))) := by
    simp only [Commute, SemiconjBy, liftLeft_def, ← Matrix.mul_kronecker_mul, one_mul, hc.eq]
  have h12 : Commute (liftLeft (inclusion h₁ (Φ Z₁))) (liftRight (inclusion h₂ (Φ Z₂))) :=
    commute_liftLeft_liftRight _ _
  have h21 : Commute (liftRight (inclusion h₁ (Φ Z₁))) (liftLeft (inclusion h₂ (Φ Z₂))) :=
    (commute_liftLeft_liftRight _ _).symm
  have h22 : Commute (liftRight (inclusion h₁ (Φ Z₁))) (liftRight (inclusion h₂ (Φ Z₂))) := by
    simp only [Commute, SemiconjBy, liftRight_def, ← Matrix.mul_kronecker_mul, one_mul, hc.eq]
  exact (h11.add_right h12).add_left (h21.add_right h22)

private lemma filter_finRange_eq_map_orderEmbOfFin {m s : ℕ} (I : Finset (Fin m))
    (hI : I.card = s) :
    (List.finRange m).filter (· ∈ I) = (List.finRange s).map (I.orderEmbOfFin hI) := by
  refine List.Pairwise.eq_of_mem_iff
    ((List.pairwise_lt_finRange m).filter _)
    ((List.pairwise_lt_finRange s).map (I.orderEmbOfFin hI) fun _ _ h ↦
      (I.orderEmbOfFin hI).strictMono h) ?_
  intro x
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
  constructor
  · intro hx
    have hmem : x ∈ Set.range (I.orderEmbOfFin hI) := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨j, rfl⟩ := hmem
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact I.orderEmbOfFin_mem hI j

private lemma prod_siteLiftPlus_split {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) {Λ : Finset (Site D)}
    {m s : ℕ} (I₁ : Finset (Fin m)) (hI₁ : I₁.card = s)
    (hI₂ : (Finset.univ \ I₁).card = m - s)
    {f : Fin m → Finset (Site D)} (hf : ∀ r, f r ⊆ Λ)
    (hdisj : ∀ r₁ ∈ I₁, ∀ r₂ ∉ I₁, Disjoint (f r₁) (f r₂)) :
    (List.ofFn fun r ↦ siteLiftPlus Φ Λ (f r)).prod =
      (List.ofFn fun j : Fin s ↦ siteLiftPlus Φ Λ (f (I₁.orderEmbOfFin hI₁ j))).prod *
        (List.ofFn fun j : Fin (m - s) ↦
          siteLiftPlus Φ Λ (f ((Finset.univ \ I₁).orderEmbOfFin hI₂ j))).prod := by
  let e₁ := I₁.orderEmbOfFin hI₁
  let e₂ := (Finset.univ \ I₁).orderEmbOfFin hI₂
  rw [List.ofFn_eq_map]
  have hsplit := list_prod_commute_filter (List.finRange m) (fun r ↦ r ∈ I₁)
    (fun r ↦ siteLiftPlus Φ Λ (f r)) fun a _ ha b _ hb ↦
      commute_siteLiftPlus_of_disjoint Φ (hf a) (hf b) (hdisj a ha b hb)
  have hfilt1 : (List.finRange m).filter (fun r ↦ r ∈ I₁) = (List.finRange s).map e₁ :=
    filter_finRange_eq_map_orderEmbOfFin I₁ hI₁
  have hfilt2 :
      (List.finRange m).filter (fun r ↦ ¬(r ∈ I₁)) = (List.finRange (m - s)).map e₂ := by
    rw [List.filter_congr (fun r _ ↦ (decide_eq_decide.mpr
      (Finset.mem_sdiff.trans (and_iff_right (Finset.mem_univ r)))).symm),
      filter_finRange_eq_map_orderEmbOfFin (Finset.univ \ I₁) hI₂]
  rw [hsplit, hfilt1, hfilt2, List.map_map, List.map_map, ← List.ofFn_eq_map, ← List.ofFn_eq_map]
  rfl

private lemma reachableStep_split_forward {D : ℕ} (X : Finset (Site D)) {m s : ℕ}
    {I₁ : Finset (Fin m)} (hI₁ : I₁.card = s) {f : Fin m → Finset (Site D)}
    (hreach : (reachableStep X f m).1 = I₁) :
    ∀ t : ℕ,
      (reachableStep X f t).1 =
        (reachableStep X (fun j ↦ f (I₁.orderEmbOfFin hI₁ j)) t).1.map
          (I₁.orderEmbOfFin hI₁).toEmbedding ∧
        (reachableStep X f t).2 =
          (reachableStep X (fun j ↦ f (I₁.orderEmbOfFin hI₁ j)) t).2
  | 0 => by simp [reachableStep]
  | t + 1 => by
    have ih := reachableStep_split_forward X hI₁ hreach t
    let e₁ := I₁.orderEmbOfFin hI₁
    let f₁ : Fin s → Finset (Site D) := fun j ↦ f (e₁ j)
    have hsub : (reachableStep X f (t + 1)).1 ⊆ I₁ := by
      by_cases htm : t + 1 ≤ m
      · exact (reachableStep_fst_mono_le X f htm).trans_eq hreach
      · exact ((reachableStep_eq_of_le X f (t := t + 1) (by omega)).1.trans hreach).subset
    have hR : (reachableStep X f (t + 1)).1 =
        (reachableStep X f₁ (t + 1)).1.map e₁.toEmbedding := by
      ext r
      constructor
      · intro hr
        have hrI : r ∈ I₁ := hsub hr
        rw [(reachableStep_def X f).2, Finset.mem_filter] at hr
        have hmem : r ∈ Set.range e₁ := by rwa [Finset.range_orderEmbOfFin]
        obtain ⟨j, rfl⟩ := hmem
        simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding]
        refine ⟨j, ?_, rfl⟩
        rw [(reachableStep_def X f₁).2, Finset.mem_filter]
        refine ⟨Finset.mem_univ j, ?_⟩
        change ¬Disjoint (f (e₁ j)) (reachableStep X f₁ t).2
        rw [← ih.2]
        exact hr.2
      · intro hr
        simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding] at hr
        obtain ⟨j, hj, rfl⟩ := hr
        rw [(reachableStep_def X f₁).2, Finset.mem_filter] at hj
        rw [(reachableStep_def X f).2, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change ¬Disjoint (f₁ j) (reachableStep X f t).2
        rw [ih.2]
        exact hj.2
    have hS : (reachableStep X f (t + 1)).2 = (reachableStep X f₁ (t + 1)).2 := by
      change X ∪ (reachableStep X f (t + 1)).1.biUnion f =
        X ∪ (reachableStep X f₁ (t + 1)).1.biUnion f₁
      rw [hR]
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_map,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro (hx | ⟨r, ⟨j, hj, rfl⟩, hxr⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨j, hj, hxr⟩
      · rintro (hx | ⟨j, hj, hxj⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨e₁ j, ⟨j, hj, rfl⟩, hxj⟩
    exact ⟨hR, hS⟩

private lemma reachableStep_split_backward {D : ℕ} (X : Finset (Site D)) {m s : ℕ}
    {I₁ : Finset (Fin m)} (hI₁ : I₁.card = s)
    (hI₂ : (Finset.univ \ I₁).card = m - s)
    {f₁ : Fin s → Finset (Site D)} {f₂ : Fin (m - s) → Finset (Site D)}
    (hdisj : ∀ j, Disjoint (f₂ j) (clusterSpan X f₁)) :
    let e₁ := I₁.orderEmbOfFin hI₁
    let f : Fin m → Finset (Site D) := fun r ↦
      if hr : r ∈ I₁ then f₁ ((I₁.orderIsoOfFin hI₁).symm ⟨r, hr⟩)
      else f₂ (((Finset.univ \ I₁).orderIsoOfFin hI₂).symm
        ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩⟩)
    ∀ t : ℕ,
      (reachableStep X f t).1 = (reachableStep X f₁ t).1.map e₁.toEmbedding ∧
        (reachableStep X f t).2 = (reachableStep X f₁ t).2 := by
  intro e₁ f t
  induction t with
  | zero => simp [reachableStep]
  | succ t ih =>
    have hf_e₁ (j : Fin s) : f (e₁ j) = f₁ j := by
      have hj : e₁ j ∈ I₁ := I₁.orderEmbOfFin_mem hI₁ j
      simp only [f, dite_eq_left_of_eq_true (eq_true hj)]
      congr 1
      exact (I₁.orderIsoOfFin hI₁).symm_apply_eq.mpr (Subtype.ext rfl)
    have hS_sub : (reachableStep X f₁ t).2 ⊆ clusterSpan X f₁ :=
      reachableStep_subset_clusterSpan X f₁ t
    have hR : (reachableStep X f (t + 1)).1 =
        (reachableStep X f₁ (t + 1)).1.map e₁.toEmbedding := by
      ext r
      constructor
      · intro hr
        rw [(reachableStep_def X f).2, Finset.mem_filter] at hr
        have hr2 : ¬Disjoint (f r) (reachableStep X f₁ t).2 := by
          rw [← ih.2]; exact hr.2
        by_cases hrI : r ∈ I₁
        · have hmem : r ∈ Set.range e₁ := by rwa [Finset.range_orderEmbOfFin]
          obtain ⟨j, rfl⟩ := hmem
          rw [hf_e₁ j] at hr2
          simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding]
          refine ⟨j, ?_, rfl⟩
          rw [(reachableStep_def X f₁).2, Finset.mem_filter]
          exact ⟨Finset.mem_univ j, hr2⟩
        · have hfr : f r = f₂ (((Finset.univ \ I₁).orderIsoOfFin hI₂).symm
              ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrI⟩⟩) := by
            simp only [f, dite_eq_right_of_eq_false (eq_false hrI)]
          rw [hfr] at hr2
          exact absurd ((hdisj _).mono_right hS_sub) hr2
      · intro hr
        simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding] at hr
        obtain ⟨j, hj, rfl⟩ := hr
        rw [(reachableStep_def X f₁).2, Finset.mem_filter] at hj
        rw [(reachableStep_def X f).2, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [ih.2, hf_e₁ j]; exact hj.2⟩
    have hS : (reachableStep X f (t + 1)).2 = (reachableStep X f₁ (t + 1)).2 := by
      change X ∪ (reachableStep X f (t + 1)).1.biUnion f =
        X ∪ (reachableStep X f₁ (t + 1)).1.biUnion f₁
      rw [hR]
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_map,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro (hx | ⟨r, ⟨j, hj, rfl⟩, hxr⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨j, hj, hf_e₁ j ▸ hxr⟩
      · rintro (hx | ⟨j, hj, hxj⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨e₁ j, ⟨j, hj, rfl⟩, (hf_e₁ j).symm ▸ hxj⟩
    exact ⟨hR, hS⟩

private lemma clusterExpansion_level_sum {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ X Y : Finset (Site D)} {k : ℕ}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ)
    (z : ℂ) (m : ℕ) :
    (m.factorial : ℂ)⁻¹ * z ^ m *
      ∑ f ∈ Fintype.piFinset (fun _ : Fin m ↦ activeSubsets Φ Λ k),
        ((List.ofFn fun r ↦ siteLiftPlus Φ Λ (f r)).prod *
          liftLeft (inclusion hX OX) * liftMinus (inclusion hY OY)).trace =
      ∑ s ∈ Finset.range (m + 1),
        (((s.factorial : ℂ)⁻¹ * z ^ s) *
          (((m - s).factorial : ℂ)⁻¹ * z ^ (m - s))) *
          ∑ f₁ ∈ connectedTuples Φ Λ k X Y s,
            ((List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod *
              (∑ f₂ ∈ Fintype.piFinset (fun _ : Fin (m - s) ↦
                  (activeSubsets Φ Λ k).filter fun Z ↦ Disjoint Z (clusterSpan X f₁)),
                (List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₂ j)).prod) *
              liftLeft (inclusion hX OX) * liftMinus (inclusion hY OY)).trace := by
  let F := activeSubsets Φ Λ k
  let A := liftLeft (inclusion hX OX)
  let B := liftMinus (inclusion hY OY)
  let trTerm : (∀ m', (Fin m' → Finset (Site D)) → ℂ) := fun _ f ↦
    ((List.ofFn fun r ↦ siteLiftPlus Φ Λ (f r)).prod * A * B).trace
  have hzero : ∑ f ∈ (Fintype.piFinset fun _ : Fin m ↦ F).filter
      (fun f ↦ Disjoint Y (reachableStep X f m).2), trTerm m f = 0 :=
    Finset.sum_eq_zero fun f hf ↦ trace_vanishes_of_disjoint_reachableStep hX hY OX OY
      (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2
  rw [← Finset.sum_filter_add_sum_filter_not (Fintype.piFinset fun _ : Fin m ↦ F)
    (fun f ↦ Disjoint Y (reachableStep X f m).2)]
  have hadd0 : ∑ f ∈ (Fintype.piFinset fun _ : Fin m ↦ F).filter
      (fun f ↦ Disjoint Y (reachableStep X f m).2), trTerm m f +
      ∑ f ∈ (Fintype.piFinset fun _ : Fin m ↦ F).filter
        (fun f ↦ ¬Disjoint Y (reachableStep X f m).2), trTerm m f =
      ∑ f ∈ (Fintype.piFinset fun _ : Fin m ↦ F).filter
        (fun f ↦ ¬Disjoint Y (reachableStep X f m).2), trTerm m f := by
    rw [hzero, zero_add]
  have hfib1 :
      ∑ f ∈ (Fintype.piFinset fun _ : Fin m ↦ F).filter
          (fun f ↦ ¬Disjoint Y (reachableStep X f m).2), trTerm m f =
        ∑ s ∈ Finset.range (m + 1),
          ∑ I₁ ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
            ∑ f ∈ ((Fintype.piFinset fun _ : Fin m ↦ F).filter
                (fun f ↦ ¬Disjoint Y (reachableStep X f m).2)).filter
                (fun f ↦ (reachableStep X f m).1 = I₁), trTerm m f := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (m + 1))
      (g := fun f ↦ (reachableStep X f m).1.card) (fun f _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))))]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin m)).powersetCard s)
      (g := fun f ↦ (reachableStep X f m).1) (fun f hf ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩)]
    refine Finset.sum_congr rfl fun I₁ hI₁ ↦ Finset.sum_congr (by
      ext f
      simp only [Finset.mem_filter, and_assoc]
      exact ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, h4⟩, fun ⟨h1, h2, h4⟩ ↦
        ⟨h1, h2, h4 ▸ (Finset.mem_powersetCard.mp hI₁).2, h4⟩⟩) fun _ _ ↦ rfl
  have hI_eq : ∀ s ∈ Finset.range (m + 1), ∀ I₁ ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
      ∑ f ∈ ((Fintype.piFinset fun _ : Fin m ↦ F).filter
          (fun f ↦ ¬Disjoint Y (reachableStep X f m).2)).filter
          (fun f ↦ (reachableStep X f m).1 = I₁), trTerm m f =
        ∑ f₁ ∈ connectedTuples Φ Λ k X Y s,
          ((List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod *
            (∑ f₂ ∈ Fintype.piFinset (fun _ : Fin (m - s) ↦
                F.filter fun Z ↦ Disjoint Z (clusterSpan X f₁)),
              (List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₂ j)).prod) * A * B).trace := by
    intro s hs I₁ hI₁
    have hs_le : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hI₁_card : I₁.card = s := (Finset.mem_powersetCard.mp hI₁).2
    have hI₂_card : (Finset.univ \ I₁).card = m - s := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI₁_card]
    let e₁ := I₁.orderEmbOfFin hI₁_card
    let e₂ := (Finset.univ \ I₁).orderEmbOfFin hI₂_card
    let iso₁ := I₁.orderIsoOfFin hI₁_card
    let iso₂ := (Finset.univ \ I₁).orderIsoOfFin hI₂_card
    have hsigma :
        ∑ f₁ ∈ connectedTuples Φ Λ k X Y s,
          ((List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod *
            (∑ f₂ ∈ Fintype.piFinset (fun _ : Fin (m - s) ↦
                F.filter fun Z ↦ Disjoint Z (clusterSpan X f₁)),
              (List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₂ j)).prod) * A * B).trace =
          ∑ p ∈ (connectedTuples Φ Λ k X Y s).sigma (fun f₁ ↦ Fintype.piFinset
              fun _ : Fin (m - s) ↦ F.filter fun Z ↦ Disjoint Z (clusterSpan X f₁)),
            ((List.ofFn fun j ↦ siteLiftPlus Φ Λ (p.1 j)).prod *
              (List.ofFn fun j ↦ siteLiftPlus Φ Λ (p.2 j)).prod * A * B).trace := by
      calc ∑ f₁ ∈ connectedTuples Φ Λ k X Y s,
            ((List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod *
              (∑ f₂ ∈ Fintype.piFinset (fun _ : Fin (m - s) ↦
                  F.filter fun Z ↦ Disjoint Z (clusterSpan X f₁)),
                (List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₂ j)).prod) * A * B).trace
          = ∑ f₁ ∈ connectedTuples Φ Λ k X Y s,
              ∑ f₂ ∈ Fintype.piFinset (fun _ : Fin (m - s) ↦
                  F.filter fun Z ↦ Disjoint Z (clusterSpan X f₁)),
                ((List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod *
                  (List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₂ j)).prod * A * B).trace := by
            refine Finset.sum_congr rfl fun f₁ _ ↦ ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul, trace_sum]
        _ = _ := Finset.sum_sigma' _ _ _
    rw [hsigma]
    refine Finset.sum_bij'
      (fun f _ ↦ ⟨fun j ↦ f (e₁ j), fun j ↦ f (e₂ j)⟩)
      (fun p _ r ↦ if hr : r ∈ I₁ then p.1 (iso₁.symm ⟨r, hr⟩)
        else p.2 (iso₂.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩⟩))
      (fun f hf ↦ ?_) (fun p hp ↦ ?_) (fun f _ ↦ ?_) (fun p _ ↦ ?_) (fun f hf ↦ ?_)
    · simp only [Finset.mem_filter, Fintype.mem_piFinset] at hf
      obtain ⟨⟨hfF, hY_n⟩, hR_eq⟩ := hf
      have hsp := reachableStep_split_forward X hI₁_card hR_eq m
      have hRm : (reachableStep X (fun j ↦ f (e₁ j)) m).1 = Finset.univ := by
        apply Finset.eq_univ_of_card
        have := congrArg Finset.card hsp.1
        rw [hR_eq, hI₁_card, Finset.card_map] at this
        simpa [Fintype.card_fin] using this.symm
      have hRs : (reachableStep X (fun j ↦ f (e₁ j)) s).1 = Finset.univ :=
        (reachableStep_eq_of_le X _ hs_le).1.symm.trans hRm
      have hS_span : (reachableStep X f m).2 = clusterSpan X (fun j ↦ f (e₁ j)) :=
        hsp.2.trans ((reachableStep_eq_of_le X (fun j ↦ f (e₁ j)) (t := m) hs_le).2.trans
          (reachableStep_snd_eq_clusterSpan_of_eq_univ X _ hRs))
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ hfF _,
        hRs, hS_span ▸ hY_n⟩, Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_filter.mpr ⟨hfF _, ?_⟩⟩
      have hnot : e₂ j ∉ I₁ :=
        (Finset.mem_sdiff.mp ((Finset.univ \ I₁).orderEmbOfFin_mem hI₂_card j)).2
      have hnot1 : e₂ j ∉ (reachableStep X f (m + 1)).1 := by
        rw [← (reachableStep_stabilize X f).1, hR_eq]; exact hnot
      simp only [reachableStep, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot1
      rwa [hS_span] at hnot1
    · obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
      rw [connectedTuples_def, Finset.mem_filter, Fintype.mem_piFinset] at hp1
      rw [Fintype.mem_piFinset] at hp2
      have hdisj : ∀ j, Disjoint (p.2 j) (clusterSpan X p.1) := fun j ↦
        (Finset.mem_filter.mp (hp2 j)).2
      let f_back : Fin m → Finset (Site D) := fun r ↦
        if hr : r ∈ I₁ then p.1 (iso₁.symm ⟨r, hr⟩)
        else p.2 (iso₂.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩⟩)
      have hbw := reachableStep_split_backward X hI₁_card hI₂_card hdisj m
      have hR_p1 : (reachableStep X p.1 m).1 = Finset.univ :=
        (reachableStep_eq_of_le X p.1 hs_le).1.trans hp1.2.1
      have hS_p1 : (reachableStep X p.1 m).2 = clusterSpan X p.1 :=
        (reachableStep_eq_of_le X p.1 hs_le).2.trans
          (reachableStep_snd_eq_clusterSpan_of_eq_univ X p.1 hp1.2.1)
      have hR_back : (reachableStep X f_back m).1 = I₁ := by
        rw [hbw.1, hR_p1]
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding, true_and]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ I₁.orderEmbOfFin_mem hI₁_card j,
          fun hx ↦ (Finset.range_orderEmbOfFin I₁ hI₁_card).symm.subset hx⟩
      have hS_back : (reachableStep X f_back m).2 = clusterSpan X p.1 := hbw.2.trans hS_p1
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r ↦ ?_,
        hS_back.symm ▸ hp1.2.2⟩, hR_back⟩
      by_cases hr : r ∈ I₁
      · simp only [hr, ↓reduceDIte]
        exact hp1.1 _
      · simp only [hr, ↓reduceDIte]
        exact (Finset.mem_filter.mp (hp2 _)).1
    · funext r
      by_cases hr : r ∈ I₁
      · simp only [hr, ↓reduceDIte]
        have hcoe : e₁ (iso₁.symm ⟨r, hr⟩) = r := by
          have := I₁.coe_orderIsoOfFin_apply hI₁_card (iso₁.symm ⟨r, hr⟩)
          dsimp only [e₁, iso₁] at this ⊢
          rw [← this, OrderIso.apply_symm_apply]
        rw [hcoe]
      · simp only [hr, ↓reduceDIte]
        have hcoe :
            e₂ (iso₂.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩⟩) = r := by
          have := (Finset.univ \ I₁).coe_orderIsoOfFin_apply hI₂_card
            (iso₂.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩⟩)
          dsimp only [e₂, iso₂] at this ⊢
          rw [← this, OrderIso.apply_symm_apply]
        rw [hcoe]
    · refine Sigma.ext (funext fun j ↦ ?_) (heq_of_eq (funext fun j ↦ ?_))
      · have hj : e₁ j ∈ I₁ := I₁.orderEmbOfFin_mem hI₁_card j
        simp only [hj, ↓reduceDIte]
        exact congrArg p.1 (iso₁.symm_apply_apply j)
      · have hj : e₂ j ∉ I₁ :=
          (Finset.mem_sdiff.mp ((Finset.univ \ I₁).orderEmbOfFin_mem hI₂_card j)).2
        simp only [hj, ↓reduceDIte]
        exact congrArg p.2 (iso₂.symm_apply_apply j)
    · simp only [Finset.mem_filter, Fintype.mem_piFinset] at hf
      obtain ⟨⟨hfF, _⟩, hR_eq⟩ := hf
      have hfΛ : ∀ r : Fin m, f r ⊆ Λ := fun r ↦ by
        have hm := hfF r
        change f r ∈ activeSubsets Φ Λ k at hm
        rw [activeSubsets_def, Finset.mem_filter, Finset.mem_powerset] at hm
        exact hm.1
      have hdisj : ∀ r₁ ∈ I₁, ∀ r₂ ∉ I₁, Disjoint (f r₁) (f r₂) := by
        intro r₁ hr₁ r₂ hr₂
        have hS₁ : f r₁ ⊆ (reachableStep X f m).2 := by
          rw [← hR_eq] at hr₁
          cases m with
          | zero => exact absurd hr₁ (by simp [reachableStep])
          | succ u => exact (Finset.subset_biUnion_of_mem f hr₁).trans Finset.subset_union_right
        have hnot1 : r₂ ∉ (reachableStep X f (m + 1)).1 := by
          rw [← (reachableStep_stabilize X f).1, hR_eq]; exact hr₂
        simp only [reachableStep, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot1
        exact hnot1.symm.mono_left hS₁
      have hsp := prod_siteLiftPlus_split Φ I₁ hI₁_card hI₂_card hfΛ hdisj
      dsimp only [trTerm]
      rw [hsp]
  rw [hadd0, hfib1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.sum_congr rfl (fun I₁ hI₁ ↦ hI_eq s hs I₁ hI₁), Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have hs_le : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hchoose : (m.choose s : ℂ) * (s.factorial : ℂ) * ((m - s).factorial : ℂ) =
      (m.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hs_le
  have hfac_m : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfac_s : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hfac_ms : ((m - s).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - s))
  have hpow : z ^ m = z ^ s * z ^ (m - s) := by
    rw [← pow_add, Nat.add_sub_of_le hs_le]
  rw [hpow]
  field_simp [hfac_m, hfac_s, hfac_ms]
  calc z ^ s * z ^ (m - s) * (m.choose s : ℂ) * (s.factorial : ℂ) * ((m - s).factorial : ℂ)
      = z ^ s * z ^ (m - s) *
          ((m.choose s : ℂ) * (s.factorial : ℂ) * ((m - s).factorial : ℂ)) := by ring
    _ = z ^ s * z ^ (m - s) * (m.factorial : ℂ) := by rw [hchoose]
    _ = (m.factorial : ℂ) * z ^ s * z ^ (m - s) := by ring

private lemma norm_one_matrix_le {m : Type*} [Fintype m] [DecidableEq m] :
    ‖(1 : Matrix m m ℂ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  simp

private lemma norm_list_ofFn_prod_le {R : Type*} [SeminormedRing R] (h1 : ‖(1 : R)‖ ≤ 1) :
    ∀ {n : ℕ} (M : Fin n → R), ‖(List.ofFn M).prod‖ ≤ ∏ j : Fin n, ‖M j‖
  | 0, _ => by simpa using h1
  | _ + 1, M => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_list_ofFn_prod_le h1 _) (norm_nonneg _))

private lemma sum_piFinset_prod_eq_sum_pow {ι : Type*} (T : Finset ι) (c : ι → ℝ) :
    ∀ n : ℕ, (∑ f ∈ Fintype.piFinset (fun _ : Fin n ↦ T), ∏ j : Fin n, c (f j)) =
      (∑ Z ∈ T, c Z) ^ n
  | 0 => by
    rw [pow_zero, Finset.sum_eq_single Fin.elim0]
    · simp
    · intro g _ hg; exact absurd (Subsingleton.elim g Fin.elim0) hg
    · intro h; exact absurd (Fintype.mem_piFinset.mpr fun r ↦ r.elim0) h
  | n + 1 => by
    rw [pow_succ', ← sum_piFinset_prod_eq_sum_pow T c n, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine (Finset.sum_bij' (fun p _ ↦ Fin.cons p.1 p.2) (fun g _ ↦ (g 0, Fin.tail g))
      (fun p hp ↦ ?_) (fun g hg ↦ ?_) (fun p _ ↦ by simp)
      (fun g _ ↦ Fin.cons_self_tail g) (fun p _ ↦ ?_)).symm
    · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      exact Fintype.mem_piFinset.mpr (Fin.cases hp1 (Fintype.mem_piFinset.mp hp2))
    · have hg' := Fintype.mem_piFinset.mp hg
      exact Finset.mem_product.mpr ⟨hg' 0, Fintype.mem_piFinset.mpr fun j ↦ hg' j.succ⟩
    · simp [Fin.prod_univ_succ]

private lemma sum_piFinset_prod_norm_le {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ : Finset (Site D))
    {F T : Finset (Finset (Site D))} (hTF : T ⊆ F) (n : ℕ) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin n ↦ T),
        ‖(List.ofFn fun j ↦ siteLiftPlus Φ Λ (f j)).prod‖ ≤
      (∑ Z ∈ F, ‖siteLiftPlus Φ Λ Z‖) ^ n := by
  calc ∑ f ∈ Fintype.piFinset (fun _ : Fin n ↦ T),
        ‖(List.ofFn fun j ↦ siteLiftPlus Φ Λ (f j)).prod‖
      ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin n ↦ T), ∏ j : Fin n, ‖siteLiftPlus Φ Λ (f j)‖ :=
        Finset.sum_le_sum fun f _ ↦ norm_list_ofFn_prod_le norm_one_matrix_le _
    _ = (∑ Z ∈ T, ‖siteLiftPlus Φ Λ Z‖) ^ n :=
        sum_piFinset_prod_eq_sum_pow T (fun Z ↦ ‖siteLiftPlus Φ Λ Z‖) n
    _ ≤ (∑ Z ∈ F, ‖siteLiftPlus Φ Λ Z‖) ^ n := pow_le_pow_left₀
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.sum_le_sum_of_subset_of_nonneg hTF fun _ _ _ ↦ norm_nonneg _) n

private lemma norm_trace_four_mul_le {m : Type*} [Fintype m] [DecidableEq m]
    (P Q A B : Matrix m m ℂ) :
    ‖(P * Q * A * B).trace‖ ≤ (Fintype.card m : ℝ) * ‖P‖ * ‖Q‖ * ‖A‖ * ‖B‖ := by
  have hdim : (0 : ℝ) ≤ Fintype.card m := Nat.cast_nonneg _
  calc ‖(P * Q * A * B).trace‖
      ≤ (Fintype.card m : ℝ) * ‖P * Q * A * B‖ := Matrix.norm_trace_le_card_mul_l2_opNorm _
    _ ≤ (Fintype.card m : ℝ) * (‖P * Q * A‖ * ‖B‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) hdim
    _ ≤ (Fintype.card m : ℝ) * (‖P * Q‖ * ‖A‖ * ‖B‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) hdim
    _ ≤ (Fintype.card m : ℝ) * (‖P‖ * ‖Q‖ * ‖A‖ * ‖B‖) := by
        gcongr; exact norm_mul_le _ _
    _ = (Fintype.card m : ℝ) * ‖P‖ * ‖Q‖ * ‖A‖ * ‖B‖ := by ring

private lemma neg_ofReal_smul_matrix {m : Type*} (β : ℝ) (M : Matrix m m ℂ) :
    (-β : ℂ) • M = -((β : ℝ) • M) := by
  ext i j
  simp [Complex.real_smul]

private def clusterRemSum {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ X : Finset (Site D)) (k : ℕ)
    {s : ℕ} (f₁ : Fin s → Finset (Site D)) (m' : ℕ) :
    Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ :=
  ∑ f₂ ∈ Fintype.piFinset (fun _ : Fin m' ↦
      (activeSubsets Φ Λ k).filter fun Z ↦ Disjoint Z (clusterSpan X f₁)),
    (List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₂ j)).prod

private lemma norm_clusterRemSum_le {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ X : Finset (Site D)) (k : ℕ)
    {s : ℕ} (f₁ : Fin s → Finset (Site D)) (m' : ℕ) :
    ‖clusterRemSum Φ Λ X k f₁ m'‖ ≤ (∑ Z ∈ activeSubsets Φ Λ k, ‖siteLiftPlus Φ Λ Z‖) ^ m' :=
  (norm_sum_le _ _).trans (sum_piFinset_prod_norm_le Φ Λ (Finset.filter_subset _ _) m')

private def clusterInnerTerm {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ X Y : Finset (Site D)) (k : ℕ)
    (A B : Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ) (β : ℝ) (s m' : ℕ) : ℂ :=
  ((m'.factorial : ℂ)⁻¹ * (-β : ℂ) ^ m') *
    ∑ f₁ ∈ connectedTuples Φ Λ k X Y s,
      ((List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod *
        clusterRemSum Φ Λ X k f₁ m' * A * B).trace

private lemma norm_clusterInnerTerm_le {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) (Λ X Y : Finset (Site D)) (k : ℕ)
    (A B : Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ) (β : ℝ) (s m' : ℕ) :
    ‖clusterInnerTerm Φ Λ X Y k A B β s m'‖ ≤
      ((Fintype.card ((Λ → S) × (Λ → S)) : ℝ) * ‖A‖ * ‖B‖ *
          (∑ Z ∈ activeSubsets Φ Λ k, ‖siteLiftPlus Φ Λ Z‖) ^ s) *
        ((|β| * ∑ Z ∈ activeSubsets Φ Λ k, ‖siteLiftPlus Φ Λ Z‖) ^ m' / (m'.factorial : ℝ)) := by
  let M : ℝ := ∑ Z ∈ activeSubsets Φ Λ k, ‖siteLiftPlus Φ Λ Z‖
  let dim : ℝ := Fintype.card ((Λ → S) × (Λ → S))
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hdim_nn : 0 ≤ dim := Nat.cast_nonneg _
  have hconn : ∑ f₁ ∈ connectedTuples Φ Λ k X Y s,
      ‖(List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod‖ ≤ M ^ s :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ norm_nonneg _).trans (sum_piFinset_prod_norm_le Φ Λ Finset.Subset.rfl s)
  dsimp only [clusterInnerTerm]
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_neg,
    Complex.norm_real, Real.norm_eq_abs]
  calc ((m'.factorial : ℝ)⁻¹ * |β| ^ m') *
        ‖∑ f₁ ∈ connectedTuples Φ Λ k X Y s,
          ((List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod *
            clusterRemSum Φ Λ X k f₁ m' * A * B).trace‖
      ≤ ((m'.factorial : ℝ)⁻¹ * |β| ^ m') *
          ∑ f₁ ∈ connectedTuples Φ Λ k X Y s,
            dim * ‖(List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod‖ * M ^ m' * ‖A‖ * ‖B‖ := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f₁ _ ↦ ?_)
        exact (norm_trace_four_mul_le _ (clusterRemSum Φ Λ X k f₁ m') A B).trans
          (by have := norm_clusterRemSum_le Φ Λ X k f₁ m'; gcongr)
    _ ≤ ((m'.factorial : ℝ)⁻¹ * |β| ^ m') * (dim * ‖A‖ * ‖B‖ * M ^ m' * M ^ s) := by
        gcongr
        calc ∑ f₁ ∈ connectedTuples Φ Λ k X Y s,
              dim * ‖(List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod‖ * M ^ m' * ‖A‖ * ‖B‖
            = (dim * ‖A‖ * ‖B‖ * M ^ m') * ∑ f₁ ∈ connectedTuples Φ Λ k X Y s,
                ‖(List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod‖ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ (dim * ‖A‖ * ‖B‖ * M ^ m') * M ^ s := by gcongr
    _ = (dim * ‖A‖ * ‖B‖ * M ^ s) * ((|β| * M) ^ m' / (m'.factorial : ℝ)) := by
        rw [mul_pow]; ring

private lemma tsum_clusterInnerTerm_eq {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ X Y : Finset (Site D)} {k : ℕ}
    (hk : IsKLocal Φ k) (A B : Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ)
    (β : ℝ) (s : ℕ) :
    (∑' m' : ℕ, clusterInnerTerm Φ Λ X Y k A B β s m') =
      ∑ f₁ ∈ connectedTuples Φ Λ k X Y s,
        ((List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod *
          NormedSpace.exp (-((β : ℝ) • liftPlus (inclusion Finset.sdiff_subset
            (Φ.localHamiltonian (Λ \ clusterSpan X f₁))))) * A * B).trace := by
  let M : ℝ := ∑ Z ∈ activeSubsets Φ Λ k, ‖siteLiftPlus Φ Λ Z‖
  let dim : ℝ := Fintype.card ((Λ → S) × (Λ → S))
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hdim_nn : 0 ≤ dim := Nat.cast_nonneg _
  let hTerm : (Fin s → Finset (Site D)) → ℕ → ℂ := fun f₁ m' ↦
    ((m'.factorial : ℂ)⁻¹ * (-β : ℂ) ^ m') *
      ((List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod *
        clusterRemSum Φ Λ X k f₁ m' * A * B).trace
  have hF_eq (m' : ℕ) :
      clusterInnerTerm Φ Λ X Y k A B β s m' = ∑ f₁ ∈ connectedTuples Φ Λ k X Y s, hTerm f₁ m' := by
    dsimp only [clusterInnerTerm, hTerm]; rw [Finset.mul_sum]
  have hSumm_term (f₁ : Fin s → Finset (Site D)) : Summable (hTerm f₁) := by
    let Pnorm := ‖(List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod‖
    refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (|β| * M)).mul_left
        (dim * ‖A‖ * ‖B‖ * Pnorm)) fun m' ↦ ?_
    dsimp only [hTerm]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_neg,
      Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ ((m'.factorial : ℝ)⁻¹ * |β| ^ m') * (dim * Pnorm * M ^ m' * ‖A‖ * ‖B‖) := by
          gcongr
          exact (norm_trace_four_mul_le _ (clusterRemSum Φ Λ X k f₁ m') A B).trans
            (by have := norm_clusterRemSum_le Φ Λ X k f₁ m'; gcongr)
      _ = _ := by rw [mul_pow]; ring
  simp_rw [hF_eq]
  rw [Summable.tsum_finsetSum fun f₁ _ ↦ hSumm_term f₁]
  refine Finset.sum_congr rfl fun f₁ _ ↦ ?_
  let P₁ := (List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod
  let L_f1 : Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun W ↦ (P₁ * W * A * B).trace
        map_add' := fun W₁ W₂ ↦ by simp only [mul_add, add_mul, trace_add]
        map_smul' := fun c W ↦ by
          simp only [mul_smul_comm, smul_mul_assoc, trace_smul, RingHom.id_apply] }
      (dim * ‖P₁‖ * ‖A‖ * ‖B‖) fun W ↦
        (norm_trace_four_mul_le P₁ W A B).trans_eq (by ring)
  let S_rem := ∑ Z ∈ (activeSubsets Φ Λ k).filter (fun Z ↦ Disjoint Z (clusterSpan X f₁)),
    siteLiftPlus Φ Λ Z
  have hHasSum_rem : HasSum
      (fun m' : ℕ ↦ (m'.factorial : ℂ)⁻¹ • ((-β : ℂ) • S_rem) ^ m')
      (NormedSpace.exp ((-β : ℂ) • S_rem)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) _
  have hTerm_eq (m' : ℕ) :
      hTerm f₁ m' = L_f1 ((m'.factorial : ℂ)⁻¹ • ((-β : ℂ) • S_rem) ^ m') := by
    dsimp [hTerm, L_f1, P₁, clusterRemSum, S_rem]
    rw [smul_pow, smul_smul, sum_pow_eq_sum_piFinset _ (siteLiftPlus Φ Λ) m',
      mul_smul_comm, smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  simp_rw [hTerm_eq]
  rw [← L_f1.map_tsum hHasSum_rem.summable, hHasSum_rem.tsum_eq]
  have hexpArg : (-β : ℂ) • S_rem =
      -((β : ℝ) • liftPlus (inclusion Finset.sdiff_subset
        (Φ.localHamiltonian (Λ \ clusterSpan X f₁)))) := by
    dsimp only [S_rem]
    rw [← liftPlus_inclusion_localHamiltonian_sdiff_eq_sum hk, neg_ofReal_smul_matrix]
  change (P₁ * NormedSpace.exp ((-β : ℂ) • S_rem) * A * B).trace = _
  rw [hexpArg]

private def antidiagSigmaEquiv : (Σ m : ℕ, Fin (m + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
  left_inv p := by
    have h1 : p.2.1 + (p.1 - p.2.1) = p.1 := Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.2.2)
    exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg (· + 1) h1)).mpr rfl)
  right_inv p := Prod.ext rfl (Nat.add_sub_cancel_left p.1 p.2)

private lemma tsum_antidiagonal_eq_tsum_prod {G : ℕ → ℕ → ℂ}
    (hSumm : Summable fun p : ℕ × ℕ ↦ G p.1 p.2) :
    ∑' m : ℕ, (∑ s ∈ Finset.range (m + 1), G s (m - s)) = ∑' s : ℕ, ∑' m' : ℕ, G s m' := by
  have hSumm_row (s : ℕ) : Summable (G s) :=
    hSumm.comp_injective
      (fun _ _ h ↦ (Prod.ext_iff.mp h).2 : Function.Injective fun m' : ℕ ↦ (s, m'))
  have hS : Summable fun p : Σ m : ℕ, Fin (m + 1) ↦ G p.2.1 (p.1 - p.2.1) :=
    antidiagSigmaEquiv.summable_iff.mpr hSumm
  have hsigma :
      (∑' m : ℕ, ∑ s ∈ Finset.range (m + 1), G s (m - s)) = ∑' p : ℕ × ℕ, G p.1 p.2 := by
    calc (∑' m : ℕ, ∑ s ∈ Finset.range (m + 1), G s (m - s))
        = ∑' m : ℕ, ∑' j : Fin (m + 1), G j.1 (m - j.1) := by
          refine tsum_congr fun m ↦ ?_
          rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun s ↦ G s (m - s)) (m + 1)]
      _ = ∑' p : Σ m : ℕ, Fin (m + 1), G p.2.1 (p.1 - p.2.1) :=
          (hS.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable).symm
      _ = ∑' p : ℕ × ℕ, G p.1 p.2 :=
          antidiagSigmaEquiv.tsum_eq (fun p : ℕ × ℕ ↦ G p.1 p.2)
  rw [hsigma]
  exact hSumm.tsum_prod' hSumm_row

private lemma norm_trace_three_mul_le {m : Type*} [Fintype m] [DecidableEq m]
    (W A B : Matrix m m ℂ) :
    ‖(W * A * B).trace‖ ≤ (Fintype.card m : ℝ) * ‖A‖ * ‖B‖ * ‖W‖ := by
  have hdim : (0 : ℝ) ≤ Fintype.card m := Nat.cast_nonneg _
  calc ‖(W * A * B).trace‖
      ≤ (Fintype.card m : ℝ) * ‖W * A * B‖ := Matrix.norm_trace_le_card_mul_l2_opNorm _
    _ ≤ (Fintype.card m : ℝ) * (‖W * A‖ * ‖B‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) hdim
    _ ≤ (Fintype.card m : ℝ) * (‖W‖ * ‖A‖ * ‖B‖) := by
        gcongr; exact norm_mul_le _ _
    _ = (Fintype.card m : ℝ) * ‖A‖ * ‖B‖ * ‖W‖ := by ring

private lemma exp_trace_series_eq {m : Type*} [Fintype m] [DecidableEq m] {ι : Type*}
    (F : Finset ι) (M : ι → Matrix m m ℂ) (A B : Matrix m m ℂ) (β : ℝ) :
    (NormedSpace.exp ((-β : ℂ) • ∑ Z ∈ F, M Z) * A * B).trace =
      ∑' k : ℕ, (k.factorial : ℂ)⁻¹ * (-β : ℂ) ^ k *
        ∑ f ∈ Fintype.piFinset (fun _ : Fin k ↦ F),
          ((List.ofFn fun r ↦ M (f r)).prod * A * B).trace := by
  let L_tr : Matrix m m ℂ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun W ↦ (W * A * B).trace
        map_add' := fun W₁ W₂ ↦ by simp only [add_mul, trace_add]
        map_smul' := fun c W ↦ by simp only [smul_mul, trace_smul, RingHom.id_apply] }
      ((Fintype.card m : ℝ) * ‖A‖ * ‖B‖) fun W ↦ norm_trace_three_mul_le W A B
  have hHasSum : HasSum
      (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • ((-β : ℂ) • ∑ Z ∈ F, M Z) ^ k)
      (NormedSpace.exp ((-β : ℂ) • ∑ Z ∈ F, M Z)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) _
  change L_tr (NormedSpace.exp ((-β : ℂ) • ∑ Z ∈ F, M Z)) = _
  rw [← hHasSum.tsum_eq, L_tr.map_tsum hHasSum.summable]
  refine tsum_congr fun k ↦ ?_
  change (((k.factorial : ℂ)⁻¹ • ((-β : ℂ) • ∑ Z ∈ F, M Z) ^ k) * A * B).trace = _
  rw [smul_pow, smul_smul, sum_pow_eq_sum_piFinset F M k, Finset.smul_sum,
    Finset.sum_mul, Finset.sum_mul, trace_sum]
  simp_rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Finset.mul_sum]

/-- Reachability cluster expansion factorization (`Thermal_area_main.tex:1020`,
`Eq. decomp_cl_and_cl-co`):
for any `k`-local interaction `Φ`, inverse temperature `β : ℝ`, and local observables
`OX, OY`, `corFun Λ ρ_β (inclusion hX OX) (inclusion hY OY)` factors into connected cluster
tuples weighted by complement Gibbs exponentials. -/
theorem clusterExpansion_corFun_eq {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {Λ X Y : Finset (Site D)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {k : ℕ} (hk : IsKLocal Φ k)
    (β : ℝ) (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ) :
    corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
        (inclusion hX OX) (inclusion hY OY) =
      (((Complex.re (NormedSpace.exp (-((β : ℝ) • Φ.localHamiltonian Λ))).trace) ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑' s : ℕ, ((-β : ℂ) ^ s / (s.factorial : ℂ)) *
          ∑ f₁ ∈ connectedTuples Φ Λ k X Y s,
            ((List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod *
              NormedSpace.exp (-((β : ℝ) • liftPlus (inclusion Finset.sdiff_subset
                (Φ.localHamiltonian (Λ \ clusterSpan X f₁))))) *
              liftLeft (inclusion hX OX) * liftMinus (inclusion hY OY)).trace := by
  let F := activeSubsets Φ Λ k
  let A := liftLeft (inclusion hX OX)
  let B := liftMinus (inclusion hY OY)
  let dim : ℝ := Fintype.card ((Λ → S) × (Λ → S))
  let M : ℝ := ∑ Z ∈ F, ‖siteLiftPlus Φ Λ Z‖
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hDim_nn : 0 ≤ dim := Nat.cast_nonneg _
  rw [corFun_gibbsDensity_eq_trace_liftPlus_exp (Φ.isHermitian_localHamiltonian Λ) β]
  congr 1
  have hArg : -((β : ℝ) • liftPlus (Φ.localHamiltonian Λ)) =
      (-β : ℂ) • ∑ Z ∈ F, siteLiftPlus Φ Λ Z := by
    rw [liftPlus_localHamiltonian_eq_sum hk, neg_ofReal_smul_matrix]
  let G (s m' : ℕ) : ℂ := ((s.factorial : ℂ)⁻¹ * (-β : ℂ) ^ s) *
    clusterInnerTerm Φ Λ X Y k A B β s m'
  have hSumm_prod : Summable fun p : ℕ × ℕ ↦
      (dim * ‖A‖ * ‖B‖) *
        (((|β| * M) ^ p.1 / (p.1.factorial : ℝ)) * ((|β| * M) ^ p.2 / (p.2.factorial : ℝ))) :=
    ((Real.summable_pow_div_factorial (|β| * M)).mul_of_nonneg
      (Real.summable_pow_div_factorial (|β| * M)) (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)).mul_left (dim * ‖A‖ * ‖B‖)
  have hSumm_G : Summable fun p : ℕ × ℕ ↦ G p.1 p.2 := by
    refine Summable.of_norm_bounded hSumm_prod fun ⟨s, m'⟩ ↦ ?_
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_neg,
      Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ ((s.factorial : ℝ)⁻¹ * |β| ^ s) *
          ((dim * ‖A‖ * ‖B‖ * M ^ s) * ((|β| * M) ^ m' / (m'.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left (norm_clusterInnerTerm_le Φ Λ X Y k A B β s m') (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hlevel (m : ℕ) :
      (m.factorial : ℂ)⁻¹ * (-β : ℂ) ^ m *
        ∑ f ∈ Fintype.piFinset (fun _ : Fin m ↦ F),
          ((List.ofFn fun r ↦ siteLiftPlus Φ Λ (f r)).prod * A * B).trace =
        ∑ s ∈ Finset.range (m + 1), G s (m - s) := by
    rw [clusterExpansion_level_sum hX hY OX OY (-β : ℂ) m]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [G, clusterInnerTerm, clusterRemSum]
    rw [mul_assoc]
  rw [hArg, exp_trace_series_eq F (siteLiftPlus Φ Λ) A B β, tsum_congr hlevel,
    tsum_antidiagonal_eq_tsum_prod hSumm_G]
  refine tsum_congr fun s ↦ ?_
  have hSumm_inner : Summable (clusterInnerTerm Φ Λ X Y k A B β s) := Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (|β| * M)).mul_left (dim * ‖A‖ * ‖B‖ * M ^ s))
    (norm_clusterInnerTerm_le Φ Λ X Y k A B β s)
  dsimp only [G]
  rw [hSumm_inner.tsum_mul_left, tsum_clusterInnerTerm_eq hk A B β s, div_eq_inv_mul,
    mul_comm (s.factorial : ℂ)⁻¹ ((-β : ℂ) ^ s)]

end ExpansionTheorem

end Papers.arxiv_2404_04172
