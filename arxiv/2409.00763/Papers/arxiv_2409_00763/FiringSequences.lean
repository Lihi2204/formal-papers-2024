module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Lyons, McCabe Olsen,
   "Self-Reachable Chip Configurations on Trees", arXiv:2409.00763 (v1),
   https://arxiv.org/abs/2409.00763v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ChipFiring.Reachability

/-!
# Self-Reachable Configurations and General Firing Sequence Results (`arXiv:2409.00763v1`)

This module formalizes the self-reachability definitions of Section 2 and all general
firing-sequence results of Section 3 from Benjamin Lyons and McCabe Olsen,
*Self-Reachable Chip Configurations on Trees*, `arXiv:2409.00763v1`
(`main.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_00763.IsSelfReachable`, `Papers.arxiv_2409_00763.selfReachableConfigs`,
  `Papers.arxiv_2409_00763.selfReachableFinset`,
  `Papers.arxiv_2409_00763.card_selfReachableFinset_eq_of_iso`
- `Papers.arxiv_2409_00763.fireSeq_eq_of_count_eq`
- `Papers.arxiv_2409_00763.fireSeqInt_add_of_nonneg`, `Papers.arxiv_2409_00763.fireSeq_add`
- `Papers.arxiv_2409_00763.isLegalFiringSeq_of_le_on_mem`
- `Papers.arxiv_2409_00763.isLegalFiringSeq_append_and_symm_of_disjoint`
- `Papers.arxiv_2409_00763.fireSeq_eq_self_of_count_eq_one`
- `Papers.arxiv_2409_00763.eraseFirstOccurrences`,
  `Papers.arxiv_2409_00763.eraseFirstOccurrences_legal_and_fireSeq_eq`
- `Papers.arxiv_2409_00763.leaf_pair_legal_and_fireSeq_induce`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.00763v1`):
- Section 2 (`\label{sec:background}`, `lines 115–173`), `\label{selfreachableconfig}`
  (`lines 168–172`): `IsSelfReachable`, `selfReachableConfigs`, `selfReachableFinset`.
- Section 3 (`\label{sec:firingGen}`, `lines 301–512`):
  - `\label{abelianprocess}` (`lines 314–316`): `fireSeq_eq_of_count_eq`.
  - `\label{AdditivityOfFiring}` (`lines 339–344`): `fireSeqInt_add_of_nonneg`, `fireSeq_add`.
  - `\label{LegalityProp}` (`lines 361–367`): `isLegalFiringSeq_of_le_on_mem`.
  - `\label{AbelianProcessII}` (`lines 385–387`):
    `isLegalFiringSeq_append_and_symm_of_disjoint`.
  - `\label{firingsequenceeachvertexonce}` (`lines 411–413`): `fireSeq_eq_self_of_count_eq_one`.
  - `\label{firingsequencealgorithm}` (`lines 433–440`): `eraseFirstOccurrences`,
    `eraseFirstOccurrences_legal_and_fireSeq_eq`.
  - `\label{treeinductionbasis}` (`lines 471–480`): `leaf_pair_legal_and_fireSeq_induce`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_00763

open SimpleGraph

/-! ### 1. Self-Reachable Chip Configurations (Section 2) -/

section SelfReachableDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A chip configuration `s : V → ℕ` on a finite simple graph `G` is *self-reachable* if `s` can
be reached from itself via a nonempty legal firing sequence. -/
def IsSelfReachable (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℕ) : Prop :=
  s ∈ G.reachableConfigs s

/-- Definitional characterization of `IsSelfReachable`. -/
theorem isSelfReachable_def (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℕ) :
    IsSelfReachable G s ↔ s ∈ G.reachableConfigs s := Iff.rfl

@[simp, grind =]
theorem isSelfReachable_iff (G : SimpleGraph V) [DecidableRel G.Adj] {s : V → ℕ} :
    IsSelfReachable G s ↔
      ∃ Φ : List V, Φ ≠ [] ∧ G.IsLegalFiringSeq s Φ ∧ G.fireSeq Φ s = s := Iff.rfl

/-- On a nonempty subsingleton vertex type, every chip configuration is self-reachable. -/
theorem isSelfReachable_of_subsingleton [Nonempty V] [Subsingleton V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : V → ℕ) :
    IsSelfReachable G s := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hdeg : G.degree v₀ = 0 := by
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    exact ((G.mem_neighborFinset v₀ w).mp hw).ne (Subsingleton.elim v₀ w)
  have hfire : G.fire s v₀ = s := by
    ext w
    rw [Subsingleton.elim w v₀, G.fire_apply_self, hdeg, Nat.sub_zero]
  exact ⟨[v₀], List.cons_ne_nil v₀ [], ⟨by rw [isLegalFiring_iff, hdeg]; exact Nat.zero_le _,
    trivial⟩, hfire⟩

/-- Graph isomorphisms preserve self-reachability of chip configurations. -/
theorem isSelfReachable_comp_iso_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (e : G ≃g G') {s : W → ℕ} :
    IsSelfReachable G (s ∘ e) ↔ IsSelfReachable G' s :=
  Iso.mem_reachableConfigs_iff e

/-- The set of self-reachable chip configurations on `G` with total chip sum `ℓ`. -/
def selfReachableConfigs (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ) : Set (V → ℕ) :=
  {s | IsSelfReachable G s ∧ ∑ v, s v = ℓ}

/-- Definitional unfolding of `selfReachableConfigs`. -/
theorem selfReachableConfigs_def (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ) :
    selfReachableConfigs G ℓ = {s | IsSelfReachable G s ∧ ∑ v, s v = ℓ} := rfl

@[simp, grind =]
theorem mem_selfReachableConfigs_iff (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : ℕ}
    {s : V → ℕ} :
    s ∈ selfReachableConfigs G ℓ ↔ IsSelfReachable G s ∧ ∑ v, s v = ℓ := Iff.rfl

/-- For every fixed chip count `ℓ : ℕ`, the set `selfReachableConfigs G ℓ` is finite. -/
theorem finite_selfReachableConfigs (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ) :
    (selfReachableConfigs G ℓ).Finite := by
  have hbound : (Set.pi Set.univ fun _ : V ↦ Set.Iic ℓ).Finite :=
    Set.Finite.pi fun _ ↦ Set.finite_Iic ℓ
  refine hbound.subset fun s hs v _ ↦ ?_
  rw [Set.mem_Iic, ← hs.2]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)

/-- The finite set of self-reachable chip configurations on `G` with total chip sum `ℓ`. -/
noncomputable def selfReachableFinset (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ) :
    Finset (V → ℕ) :=
  (finite_selfReachableConfigs G ℓ).toFinset

@[simp, grind =]
theorem mem_selfReachableFinset_iff (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : ℕ}
    {s : V → ℕ} :
    s ∈ selfReachableFinset G ℓ ↔ IsSelfReachable G s ∧ ∑ v, s v = ℓ := by
  simp [selfReachableFinset]

/-- `Set.ncard (selfReachableConfigs G ℓ)` equals `(selfReachableFinset G ℓ).card`. -/
theorem ncard_selfReachableConfigs_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ) :
    (selfReachableConfigs G ℓ).ncard = (selfReachableFinset G ℓ).card := by
  rw [selfReachableFinset, Set.ncard_eq_toFinset_card _ (finite_selfReachableConfigs G ℓ)]

/-- Isomorphic finite simple graphs have the same number of self-reachable configurations at every
total chip sum `ℓ`. -/
theorem card_selfReachableFinset_eq_of_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (e : G ≃g G') (ℓ : ℕ) :
    (selfReachableFinset G ℓ).card = (selfReachableFinset G' ℓ).card := by
  refine Finset.card_bij (fun s _ ↦ s ∘ e.symm) ?_ ?_ ?_
  · intro s hs
    rw [mem_selfReachableFinset_iff] at hs ⊢
    refine ⟨(isSelfReachable_comp_iso_iff e (s := s ∘ e.symm)).mp ?_, ?_⟩
    · have heq : (s ∘ e.symm) ∘ e = s := by
        ext v
        simp
      rw [heq]
      exact hs.1
    · rw [← hs.2]
      exact Equiv.sum_comp e.symm.toEquiv s
  · intro s₁ _ s₂ _ h
    ext v
    have hv := congr_fun h (e v)
    simpa using hv
  · intro t ht
    refine ⟨t ∘ e, ?_, ?_⟩
    · rw [mem_selfReachableFinset_iff] at ht ⊢
      exact ⟨(isSelfReachable_comp_iso_iff e).mpr ht.1,
        (Equiv.sum_comp e.toEquiv t).trans ht.2⟩
    · ext w
      simp

end SelfReachableDefs

/-! ### 2. General Firing Sequence Lemmas (Section 3) -/

section FiringSequences

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If two legal firing sequences `Φ` and `Ψ` starting from `c` fire every vertex the same number
of times, they produce the same chip configuration. -/
theorem fireSeq_eq_of_count_eq (G : SimpleGraph V) [DecidableRel G.Adj] {c : V → ℕ}
    {Φ Ψ : List V} (hΦ : G.IsLegalFiringSeq c Φ) (hΨ : G.IsLegalFiringSeq c Ψ)
    (hcount : ∀ v, Φ.count v = Ψ.count v) :
    G.fireSeq Φ c = G.fireSeq Ψ c := by
  ext v
  have h1 := congr_fun hΦ.coe_fireSeq_eq_fireSeqInt v
  have h2 := congr_fun hΨ.coe_fireSeq_eq_fireSeqInt v
  have h3 := congr_fun (G.fireSeqInt_eq_of_count_eq hcount (fun w ↦ (c w : ℤ))) v
  omega

/-- For any chip configuration `c : V → ℕ`, any integer perturbation `x : V → ℤ` keeping `c + x`
entrywise nonnegative, and any firing sequence `Φ : List V`, applying the Laplacian firing update
`G.fireSeqInt Φ` to the shifted chip configuration `(c + x).toNat` shifts `G.fireSeqInt Φ c` by
`x`. -/
theorem fireSeqInt_add_of_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ)
    (x : V → ℤ) (hx : ∀ v, 0 ≤ (c v : ℤ) + x v) (Φ : List V) :
    G.fireSeqInt Φ (fun v ↦ (((c v : ℤ) + x v).toNat : ℤ)) =
      G.fireSeqInt Φ (fun v ↦ (c v : ℤ)) + x := by
  have hfun : (fun v ↦ (((c v : ℤ) + x v).toNat : ℤ)) = (fun v ↦ (c v : ℤ)) + x := by
    ext v
    rw [Pi.add_apply, Int.toNat_of_nonneg (hx v)]
  rw [hfun, G.fireSeqInt_add]

/-- When `d : V → ℕ` satisfies `(d v : ℤ) = (c v : ℤ) + x v` and `Φ` is legal from both `c` and
`d`, the coerced sequential firing `G.fireSeq Φ d` equals `G.fireSeq Φ c + x`. -/
theorem fireSeq_add (G : SimpleGraph V) [DecidableRel G.Adj] {c d : V → ℕ} (x : V → ℤ)
    (hx : ∀ v, (d v : ℤ) = (c v : ℤ) + x v) {Φ : List V}
    (hc : G.IsLegalFiringSeq c Φ) (hd : G.IsLegalFiringSeq d Φ) :
    ∀ v, (G.fireSeq Φ d v : ℤ) = (G.fireSeq Φ c v : ℤ) + x v := by
  intro v
  have h1 := congr_fun hd.coe_fireSeq_eq_fireSeqInt v
  have h2 := congr_fun hc.coe_fireSeq_eq_fireSeqInt v
  have hnonneg : ∀ w, 0 ≤ (c w : ℤ) + x w := fun w ↦ by
    rw [← hx w]
    exact Nat.cast_nonneg _
  have hd_eq : (fun w ↦ (d w : ℤ)) = fun w ↦ (((c w : ℤ) + x w).toNat : ℤ) := by
    ext w
    rw [Int.toNat_of_nonneg (hnonneg w), hx w]
  have h3 := congr_fun (hd_eq ▸ fireSeqInt_add_of_nonneg G c x hnonneg Φ) v
  rw [Pi.add_apply] at h3
  omega

/-- If `Φ` is a legal firing sequence starting from `c` and `d` has at least as many chips as `c`
on every vertex appearing in `Φ`, then `Φ` is also a legal firing sequence starting from `d`. -/
theorem isLegalFiringSeq_of_le_on_mem (G : SimpleGraph V) [DecidableRel G.Adj] {c d : V → ℕ}
    {Φ : List V} (hΦ : G.IsLegalFiringSeq c Φ) (hcd : ∀ v ∈ Φ, c v ≤ d v) :
    G.IsLegalFiringSeq d Φ := by
  rw [G.isLegalFiringSeq_iff_forall_take]
  intro i hi
  have hi_c : (G.degree Φ[i] : ℤ) ≤ G.fireSeqInt (Φ.take i) (fun w ↦ (c w : ℤ)) Φ[i] :=
    (G.isLegalFiringSeq_iff_forall_take c Φ).mp hΦ i hi
  let x : V → ℤ := fun w ↦ (d w : ℤ) - (c w : ℤ)
  have hx_nonneg : ∀ w, 0 ≤ (c w : ℤ) + x w := fun w ↦ by
    simp only [x]
    have : 0 ≤ (d w : ℤ) := Nat.cast_nonneg _
    omega
  have hd_eq : (fun w ↦ (((c w : ℤ) + x w).toNat : ℤ)) = fun w ↦ (d w : ℤ) := by
    ext w
    simp [x]
  have hadd :=
    congr_fun (hd_eq ▸ fireSeqInt_add_of_nonneg G c x hx_nonneg (Φ.take i)) Φ[i]
  have hv_mem : Φ[i] ∈ Φ := List.getElem_mem hi
  have hnonneg : 0 ≤ x Φ[i] := by
    simp only [x]
    have := hcd Φ[i] hv_mem
    omega
  rw [hadd, Pi.add_apply]
  omega

private theorem fire_ge_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] {c : V → ℕ} {v w : V}
    (hvw : w ≠ v) :
    c w ≤ G.fire c v w := by
  by_cases hadj : G.Adj v w
  · rw [G.fire_apply_of_adj c hadj]
    omega
  · rw [G.fire_apply_of_ne_not_adj c hvw hadj]

/-- Executing a firing sequence `Φ` avoiding `w` never decreases the chip count at `w`. -/
theorem le_fireSeq_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj] {c : V → ℕ} {Φ : List V}
    {w : V} (hw : w ∉ Φ) :
    c w ≤ G.fireSeq Φ c w := by
  induction Φ generalizing c with
  | nil => simp
  | cons v rest ih =>
    have hvw : w ≠ v := fun h ↦ hw (h ▸ List.mem_cons_self)
    have hrest : w ∉ rest := fun h ↦ hw (List.mem_cons_of_mem v h)
    rw [G.fireSeq_cons]
    exact le_trans (fire_ge_of_ne G hvw) (ih hrest)

/-- If `Φ` and `Ψ` are legal firing sequences starting from `c` with disjoint vertex supports,
then both `Φ ++ Ψ` and `Ψ ++ Φ` are legal firing sequences starting from `c`. -/
theorem isLegalFiringSeq_append_and_symm_of_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : V → ℕ} {Φ Ψ : List V} (hΦ : G.IsLegalFiringSeq c Φ) (hΨ : G.IsLegalFiringSeq c Ψ)
    (hdisj : List.Disjoint Φ Ψ) :
    G.IsLegalFiringSeq c (Φ ++ Ψ) ∧ G.IsLegalFiringSeq c (Ψ ++ Φ) := by
  have hfwd : ∀ {A B : List V}, G.IsLegalFiringSeq c A → G.IsLegalFiringSeq c B →
      List.Disjoint A B → G.IsLegalFiringSeq c (A ++ B) := by
    intro A B hA hB hAB
    rw [G.isLegalFiringSeq_append]
    refine ⟨hA, isLegalFiringSeq_of_le_on_mem G hB fun v hvB ↦ ?_⟩
    exact le_fireSeq_of_notMem G (fun hvA ↦ hAB hvA hvB)
  exact ⟨hfwd hΦ hΨ hdisj, hfwd hΨ hΦ hdisj.symm⟩

/-- Any legal firing sequence on `G` that fires each vertex exactly once returns `c` to itself. -/
theorem fireSeq_eq_self_of_count_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] {c : V → ℕ}
    {Φ : List V} (hΦ : G.IsLegalFiringSeq c Φ) (hcount : ∀ v, Φ.count v = 1) :
    G.fireSeq Φ c = c := by
  ext v
  have h1 := congr_fun hΦ.coe_fireSeq_eq_fireSeqInt v
  have h2 := congr_fun (G.fireSeqInt_eq_self_of_count_eq_one hcount (fun w ↦ (c w : ℤ))) v
  omega

end FiringSequences

/-! ### 3. First-Occurrence Erasure Algorithm (Section 3, Lemma `firingsequencealgorithm`) -/

section EraseFirstOccurrences

variable {V : Type*} [DecidableEq V]

/-- Auxiliary left-to-right scan erasing the first occurrence in `Φ : List V` of every vertex not
yet recorded in `seen : Finset V`. -/
def eraseFirstOccAux (seen : Finset V) (Φ : List V) : List V :=
  match Φ with
  | [] => []
  | v :: rest =>
    if v ∈ seen then v :: eraseFirstOccAux seen rest
    else eraseFirstOccAux (insert v seen) rest

@[simp]
theorem eraseFirstOccAux_nil (seen : Finset V) :
    eraseFirstOccAux seen [] = [] := rfl

@[simp]
theorem eraseFirstOccAux_cons (seen : Finset V) (v : V) (rest : List V) :
    eraseFirstOccAux seen (v :: rest) =
      if v ∈ seen then v :: eraseFirstOccAux seen rest
      else eraseFirstOccAux (insert v seen) rest := rfl

/-- Erase the first occurrence of each distinct vertex appearing in a firing sequence `Φ : List V`,
retaining all subsequent occurrences in their original relative order. -/
def eraseFirstOccurrences (Φ : List V) : List V :=
  eraseFirstOccAux ∅ Φ

/-- Definitional unfolding of `eraseFirstOccurrences`. -/
theorem eraseFirstOccurrences_def (Φ : List V) :
    eraseFirstOccurrences Φ = eraseFirstOccAux ∅ Φ := rfl

@[simp]
theorem eraseFirstOccurrences_nil :
    eraseFirstOccurrences ([] : List V) = [] := rfl

private theorem count_eraseFirstOccAux (seen : Finset V) (Φ : List V) (u : V) :
    (eraseFirstOccAux seen Φ).count u =
      if u ∈ seen then Φ.count u else Φ.count u - 1 := by
  induction Φ generalizing seen with
  | nil => simp
  | cons v rest ih =>
    rw [eraseFirstOccAux_cons]
    by_cases hv : v ∈ seen
    · simp only [hv, ↓reduceIte, List.count_cons, ih seen]
      by_cases hu : u = v
      · subst hu
        simp [hv]
      · simp [Ne.symm hu]
    · simp only [hv, ↓reduceIte, ih (insert v seen)]
      by_cases huv : u = v
      · subst huv
        simp [hv]
      · simp [Finset.mem_insert, huv, List.count_cons_of_ne (Ne.symm huv)]

/-- Erasing the first occurrence of each vertex decrements every vertex count by `1` (with
`0 - 1 = 0` for vertices absent from `Φ`). -/
@[simp, grind =]
theorem count_eraseFirstOccurrences (Φ : List V) (u : V) :
    (eraseFirstOccurrences Φ).count u = Φ.count u - 1 := by
  simp [eraseFirstOccurrences_def, count_eraseFirstOccAux]

/-- A vertex remains in `eraseFirstOccurrences Φ` if and only if it appears at least twice in
`Φ`. -/
theorem mem_eraseFirstOccurrences_iff {Φ : List V} {u : V} :
    u ∈ eraseFirstOccurrences Φ ↔ 2 ≤ Φ.count u := by
  rw [← List.count_pos_iff, count_eraseFirstOccurrences]
  omega

private theorem length_eraseFirstOccAux (seen : Finset V) (Φ : List V) :
    (eraseFirstOccAux seen Φ).length + (Φ.toFinset \ seen).card = Φ.length := by
  induction Φ generalizing seen with
  | nil => simp
  | cons v rest ih =>
    rw [eraseFirstOccAux_cons]
    by_cases hv : v ∈ seen
    · have hsdiff : (v :: rest).toFinset \ seen = rest.toFinset \ seen := by
        ext x
        simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert]
        grind
      simp only [hv, ↓reduceIte, List.length_cons, hsdiff]
      have h := ih seen
      omega
    · simp only [hv, ↓reduceIte, List.length_cons]
      have hsdiff :
          (v :: rest).toFinset \ seen = insert v (rest.toFinset \ insert v seen) := by
        ext x
        simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert]
        grind
      have hnotmem : v ∉ rest.toFinset \ insert v seen := by simp
      rw [hsdiff, Finset.card_insert_of_notMem hnotmem]
      have h := ih (insert v seen)
      omega

/-- The length of `eraseFirstOccurrences Φ` equals `Φ.length - Φ.toFinset.card`. -/
theorem length_eraseFirstOccurrences (Φ : List V) :
    (eraseFirstOccurrences Φ).length = Φ.length - Φ.toFinset.card := by
  have h := length_eraseFirstOccAux (∅ : Finset V) Φ
  rw [Finset.sdiff_empty] at h
  rw [eraseFirstOccurrences_def]
  omega

private theorem exists_append_of_eraseFirstOccAux_eq_append {seen : Finset V} {Φ p₁ p₂ : List V}
    {v : V} (h : eraseFirstOccAux seen Φ = p₁ ++ v :: p₂) :
    ∃ q₁ q₂ : List V,
      Φ = q₁ ++ v :: q₂ ∧
      (v ∈ seen ∨ v ∈ q₁) ∧
      ∀ u : V, q₁.count u = p₁.count u + if u ∉ seen ∧ u ∈ q₁ then 1 else 0 := by
  induction Φ generalizing seen p₁ with
  | nil =>
    simp at h
  | cons w rest ih =>
    rw [eraseFirstOccAux_cons] at h
    by_cases hw : w ∈ seen
    · simp only [hw, ↓reduceIte] at h
      cases p₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨[], rest, rfl, Or.inl hw, fun u ↦ ?_⟩
        simp
      | cons x p₁' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, hrest⟩ := h
        obtain ⟨q₁, q₂, rfl, hv_mem, hcount⟩ := ih hrest
        refine ⟨w :: q₁, q₂, rfl, hv_mem.imp id (List.mem_cons_of_mem w), fun u ↦ ?_⟩
        by_cases huw : u = w
        · subst huw
          simp only [List.count_cons_self, hcount u, hw, not_true_eq_false, false_and, ↓reduceIte,
            add_zero]
        · simp only [List.count_cons_of_ne (Ne.symm huw), hcount u, List.mem_cons, huw, false_or]
    · simp only [hw, ↓reduceIte] at h
      obtain ⟨q₁, q₂, rfl, hv_mem, hcount⟩ := ih h
      refine ⟨w :: q₁, q₂, rfl, ?_, fun u ↦ ?_⟩
      · rcases hv_mem with hvin | hvin
        · rcases Finset.mem_insert.mp hvin with rfl | hvs
          · exact Or.inr List.mem_cons_self
          · exact Or.inl hvs
        · exact Or.inr (List.mem_cons_of_mem w hvin)
      · by_cases huw : u = w
        · subst huw
          simp only [List.count_cons_self, hcount u, Finset.mem_insert_self, not_true_eq_false,
            false_and, ↓reduceIte, add_zero, hw, not_false_eq_true, List.mem_cons, true_or,
            and_self]
        · simp only [List.count_cons_of_ne (Ne.symm huw), hcount u, Finset.mem_insert, huw,
            false_or, List.mem_cons]

private theorem exists_append_of_eraseFirstOccurrences_eq_append {Φ p₁ p₂ : List V} {v : V}
    (h : eraseFirstOccurrences Φ = p₁ ++ v :: p₂) :
    ∃ q₁ q₂ : List V,
      Φ = q₁ ++ v :: q₂ ∧
      v ∈ q₁ ∧
      ∀ u : V, q₁.count u = p₁.count u + if u ∈ q₁ then 1 else 0 := by
  obtain ⟨q₁, q₂, hΦ, hv, hcount⟩ := exists_append_of_eraseFirstOccAux_eq_append h
  refine ⟨q₁, q₂, hΦ, ?_, fun u ↦ ?_⟩
  · rcases hv with h0 | hq
    · simp at h0
    · exact hq
  · simpa using hcount u

private theorem fireSeqInt_eraseFirstOccurrences_of_forall_mem [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Φ : List V} (hmem : ∀ v : V, v ∈ Φ) (c : V → ℤ) :
    G.fireSeqInt (eraseFirstOccurrences Φ) c = G.fireSeqInt Φ c := by
  have hvec : firingVector Φ = firingVector (eraseFirstOccurrences Φ) + 1 := by
    ext v
    have hpos : 1 ≤ Φ.count v := List.count_pos_iff.mpr (hmem v)
    simp only [Pi.add_apply, Pi.one_apply, firingVector_apply, count_eraseFirstOccurrences]
    omega
  rw [G.fireSeqInt_def, G.fireSeqInt_def, hvec, Matrix.mulVec_add,
    G.lapMatrix_mulVec_one_eq_zero ℤ, add_zero]

/-- If `Φ` is a legal firing sequence starting from `c` that contains every vertex of `G` at least
once, then removing the first occurrence of every vertex yields a legal firing sequence from `c`
with the same resulting chip configuration. -/
theorem eraseFirstOccurrences_legal_and_fireSeq_eq [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {c : V → ℕ} {Φ : List V} (hΦ : G.IsLegalFiringSeq c Φ)
    (hmem : ∀ v : V, v ∈ Φ) :
    G.IsLegalFiringSeq c (eraseFirstOccurrences Φ) ∧
      G.fireSeq Φ c = G.fireSeq (eraseFirstOccurrences Φ) c := by
  have hleg_er : G.IsLegalFiringSeq c (eraseFirstOccurrences Φ) := by
    rw [G.isLegalFiringSeq_iff_forall_take]
    intro i hi
    let v := (eraseFirstOccurrences Φ)[i]
    have hsplit :
        eraseFirstOccurrences Φ =
          (eraseFirstOccurrences Φ).take i ++ v :: (eraseFirstOccurrences Φ).drop (i + 1) := by
      dsimp only [v]
      rw [List.cons_getElem_drop_succ, List.take_append_drop]
    obtain ⟨q₁, q₂, hΦ_eq, hv_in_q₁, hcount⟩ :=
      exists_append_of_eraseFirstOccurrences_eq_append hsplit
    have hq₁_leg :
        G.IsLegalFiringSeq c q₁ ∧ G.IsLegalFiringSeq (G.fireSeq q₁ c) (v :: q₂) := by
      rwa [hΦ_eq, G.isLegalFiringSeq_append] at hΦ
    have hv_deg : (G.degree v : ℤ) ≤ G.fireSeqInt q₁ (fun w ↦ (c w : ℤ)) v := by
      have h1 : G.degree v ≤ G.fireSeq q₁ c v :=
        ((G.isLegalFiringSeq_cons _ _ _).mp hq₁_leg.2).1
      have h2 := congr_fun hq₁_leg.1.coe_fireSeq_eq_fireSeqInt v
      omega
    let ind : V → ℤ := fun u ↦ if u ∈ q₁ then 1 else 0
    have hf_eq :
        firingVector q₁ = firingVector ((eraseFirstOccurrences Φ).take i) + ind := by
      ext u
      simp only [Pi.add_apply, firingVector_apply, ind, hcount u]
      split_ifs <;> simp
    have hlap_le :
        Matrix.mulVec (G.lapMatrix ℤ) (firingVector ((eraseFirstOccurrences Φ).take i)) v ≤
          Matrix.mulVec (G.lapMatrix ℤ) (firingVector q₁) v := by
      rw [hf_eq, Matrix.mulVec_add, Pi.add_apply]
      have hind_nonneg : 0 ≤ Matrix.mulVec (G.lapMatrix ℤ) ind v := by
        rw [G.lapMatrix_mulVec_apply']
        refine Finset.sum_nonneg fun u _ ↦ ?_
        simp only [ind, hv_in_q₁, ↓reduceIte]
        split_ifs <;> omega
      omega
    rw [G.fireSeqInt_def] at hv_deg ⊢
    simp only [Pi.sub_apply] at hv_deg ⊢
    exact le_trans hv_deg (sub_le_sub_left hlap_le _)
  refine ⟨hleg_er, ?_⟩
  ext w
  have hcast := congr_fun (hΦ.coe_fireSeq_eq_fireSeqInt.trans
    ((fireSeqInt_eraseFirstOccurrences_of_forall_mem G hmem _).symm.trans
      hleg_er.coe_fireSeq_eq_fireSeqInt.symm)) w
  exact Int.ofNat.inj hcast

end EraseFirstOccurrences

/-! ### 4. Leaf-Pair Firing on Vertex-Deleted Graphs (Section 3, Lemma `treeinductionbasis`) -/

section LeafInductionBasis

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Around a degree-1 vertex `u` adjacent to `v` in `G`, if `1 ≤ c u` and firing `v` is legal on
the vertex-deleted induced graph `G.induce {u}ᶜ` from the restricted configuration, then `[u, v]`
is legal on `G` from `c`, restricts on `{u}ᶜ` to firing `v` on `G.induce {u}ᶜ`, and leaves `c u`
unchanged at `u`. -/
theorem leaf_pair_legal_and_fireSeq_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hdeg : G.degree u = 1) (hadj : G.Adj u v)
    {c : V → ℕ} (hcu : 1 ≤ c u)
    (hleg_ind : (G.induce ({u}ᶜ : Set V)).IsLegalFiring
      (fun x : ↥({u}ᶜ : Set V) ↦ c x.1) ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩) :
    G.IsLegalFiringSeq c [u, v] ∧
      (∀ w : ↥({u}ᶜ : Set V),
        G.fireSeq [u, v] c w.1 =
          (G.induce ({u}ᶜ : Set V)).fire (fun x ↦ c x.1)
            ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩ w) ∧
      G.fireSeq [u, v] c u = c u := by
  let S : Set V := {u}ᶜ
  let G' : SimpleGraph S := G.induce S
  let vS : S := ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩
  have hnb_u : G.neighborFinset u = {v} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨(G.mem_neighborFinset u v).mpr hadj, fun w hw ↦ ?_⟩
    obtain ⟨w₀, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
    exact (huniq w ((G.mem_neighborFinset u w).mp hw)).trans (huniq v hadj).symm
  have hdeg_v : G.degree v = G'.degree vS + 1 := by
    have hinj : Function.Injective (Subtype.val : S → V) := Subtype.val_injective
    have himg : (G'.neighborFinset vS).image Subtype.val = (G.neighborFinset v).erase u := by
      ext w
      simp only [Finset.mem_image, Finset.mem_erase, G'.mem_neighborFinset, G.mem_neighborFinset]
      constructor
      · rintro ⟨⟨x, hx⟩, hxv, rfl⟩
        exact ⟨Set.mem_compl_singleton_iff.mp hx, hxv⟩
      · rintro ⟨hwu, hwv⟩
        exact ⟨⟨w, Set.mem_compl_singleton_iff.mpr hwu⟩, hwv, rfl⟩
    rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective (G'.neighborFinset vS) hinj, himg,
      Finset.card_erase_add_one ((G.mem_neighborFinset v u).mpr hadj.symm)]
  have hleg_u : G.IsLegalFiring c u := by
    rw [isLegalFiring_iff, hdeg]
    exact hcu
  have hleg_v : G.IsLegalFiring (G.fire c u) v := by
    rw [isLegalFiring_iff, G.fire_apply_of_adj c hadj, hdeg_v]
    rw [isLegalFiring_iff] at hleg_ind
    change G'.degree vS ≤ c v at hleg_ind
    omega
  refine ⟨⟨hleg_u, hleg_v, trivial⟩, ?_, ?_⟩
  · intro w
    rw [G.fireSeq_cons, G.fireSeq_cons, G.fireSeq_nil]
    by_cases hwv : w = vS
    · subst hwv
      rw [G.fire_apply_self, G.fire_apply_of_adj c hadj, hdeg_v]
      change c v + 1 - (G'.degree vS + 1) = G'.fire (fun x ↦ c x.1) vS vS
      rw [G'.fire_apply_self]
      dsimp only [vS]
      omega
    · have hwv_val : w.1 ≠ v := fun h ↦ hwv (Subtype.ext h)
      have hwu_val : w.1 ≠ u := Set.mem_compl_singleton_iff.mp w.2
      have hwnu : ¬G.Adj u w.1 := by
        intro huw
        have hmem : w.1 ∈ G.neighborFinset u := (G.mem_neighborFinset u w.1).mpr huw
        rw [hnb_u, Finset.mem_singleton] at hmem
        exact hwv_val hmem
      by_cases hadj_w : G.Adj v w.1
      · have hadj_w' : G'.Adj vS w := hadj_w
        rw [G.fire_apply_of_adj _ hadj_w, G.fire_apply_of_ne_not_adj c hwu_val hwnu]
        exact (G'.fire_apply_of_adj (fun x ↦ c x.1) hadj_w').symm
      · have hnadj_w' : ¬G'.Adj vS w := hadj_w
        rw [G.fire_apply_of_ne_not_adj _ hwv_val hadj_w,
          G.fire_apply_of_ne_not_adj c hwu_val hwnu]
        exact (G'.fire_apply_of_ne_not_adj (fun x ↦ c x.1) hwv hnadj_w').symm
  · rw [G.fireSeq_cons, G.fireSeq_cons, G.fireSeq_nil,
      G.fire_apply_of_adj _ hadj.symm, G.fire_apply_self, hdeg]
    omega

end LeafInductionBasis

end Papers.arxiv_2409_00763
