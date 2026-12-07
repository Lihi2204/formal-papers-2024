module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannik Irmai, Lucas Fabian Naumann, Bjoern
   Andres, "Chorded cycle facets of the clique partitioning polytope", arXiv:2411.03407 (v3),
   https://arxiv.org/abs/2411.03407. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03407.Polytope

/-!
# Zero Lifting for the Clique Partitioning Polytope

Formalization of zero-lifting of valid and facet-inducing inequalities for the clique partitioning
polytope $\mathrm{CP}_n$:

- **Zero-lifting of edges and edge vectors**: `liftEdge`, `liftEdgeIntVec`, `liftEdgeVec`,
  embedding $E_n \hookrightarrow E_m$ and extending edge vectors by $0$ on $E_m \setminus E_n$.
- **Partition restriction and extension**: `restrictPartition`, `extendPartitionSingleton`, and
  `extendPartitionMerge`, relating characteristic vectors of partitions on $V_n$ and $V_m$.
- **Validity and facet preservation**: preservation of valid inequalities
  (`validInequality_liftEdgeVec_iff`), a counterexample at $n = 2, m = 3$ showing that
  $x_{\{0,1\}} \le 1$ induces a facet of $\mathrm{CP}_2$ (`inducesFacet_one_two`) whose zero-lifting
  does not induce a facet of $\mathrm{CP}_3$ (`not_inducesFacet_liftEdgeVec_one_two_three`), the
  repaired zero-lifting theorem for all $n \ge 3$ (`zeroLifting_step`, `zeroLifting`,
  `zeroLifting_int`), downward facet reflection (`inducesFacet_of_liftEdgeVec`), and the exact
  characterization for $n = 2$ (`zeroLifting_two`).

## Main declarations

- `liftEdge`, `liftEdgeIntVec`, `liftEdgeVec`: edge embedding and zero-lifting of edge vectors.
- `restrictPartition`, `extendPartitionSingleton`, `extendPartitionMerge`: partition restriction and
  extensions by singletons or merging into an existing part.
- `validInequality_liftEdgeVec_iff`: zero-lifting preserves validity for all $n \le m$.
- `inducesFacet_one_two`, `not_inducesFacet_liftEdgeVec_one_two_three`: counterexample at
  $n = 2, m = 3$.
- `zeroLifting_step`, `zeroLifting`, `zeroLifting_int`: zero-lifting preserves facet-inducing
  inequalities whenever $n \ge 3$.
- `inducesFacet_of_liftEdgeVec`, `zeroLifting_two`: downward facet reflection and full
  characterization for $n = 2$.

## Source correspondence

- `sections/preliminaries.tex` (`arXiv:2411.03407v3`, Section 3):
  Zero Lifting of facet-inducing inequalities on $\mathrm{CP}_n$.

## Formalization notes

See `README.md#formalization-notes` for the $n = 2$ boundary case of Zero Lifting.
-/

@[expose] public section

open Finset Set

namespace Papers.arxiv_2411_03407

/-! ### 1. Zero-lifting of edges and edge vectors -/

section LiftEdge

/-- Mapping an edge of $K_n$ along `Fin.castLE hnm` yields an edge of $K_m$. -/
theorem mem_edgeSet_liftEdge {n m : ℕ} (hnm : n ≤ m) {u : Sym2 (Fin n)}
    (hu : u ∈ (CompleteGraph n).edgeSet) :
    Sym2.map (Fin.castLE hnm) u ∈ (CompleteGraph m).edgeSet := by
  induction u using Sym2.ind with
  | _ i j =>
    rw [(CompleteGraph n).mem_edgeSet] at hu
    change s(Fin.castLE hnm i, Fin.castLE hnm j) ∈ (CompleteGraph m).edgeSet
    rw [(CompleteGraph m).mem_edgeSet]
    exact fun h ↦ hu (Fin.castLE_injective hnm h)

/-- Embed an edge of $K_n$ into $K_m$ for $n \le m$ via `Fin.castLE`. -/
def liftEdge {n m : ℕ} (hnm : n ≤ m) (e : CompleteEdge n) : CompleteEdge m :=
  ⟨Sym2.map (Fin.castLE hnm) e.1, mem_edgeSet_liftEdge hnm e.2⟩

/-- Definitional unfolding of `liftEdge`. -/
theorem liftEdge_def {n m : ℕ} (hnm : n ≤ m) (e : CompleteEdge n) :
    liftEdge hnm e = ⟨Sym2.map (Fin.castLE hnm) e.1, mem_edgeSet_liftEdge hnm e.2⟩ := rfl

/-- Underlying unordered pair of `liftEdge hnm e`. -/
@[simp]
theorem coe_liftEdge {n m : ℕ} (hnm : n ≤ m) (e : CompleteEdge n) :
    ((liftEdge hnm e : CompleteEdge m) : Sym2 (Fin m)) =
      Sym2.map (Fin.castLE hnm) e.1 := rfl

/-- Action of `liftEdge` on an explicit edge `edgePair i j hij`. -/
@[simp]
theorem liftEdge_edgePair {n m : ℕ} (hnm : n ≤ m) (i j : Fin n) (hij : i ≠ j) :
    liftEdge hnm (edgePair i j hij) =
      edgePair (Fin.castLE hnm i) (Fin.castLE hnm j)
        (fun h ↦ hij (Fin.castLE_injective hnm h)) := rfl

/-- The edge embedding `liftEdge hnm` is injective. -/
theorem liftEdge_injective {n m : ℕ} (hnm : n ≤ m) :
    Function.Injective (liftEdge hnm) := by
  intro e₁ e₂ h
  induction e₁ using CompleteEdge.ind with
  | h i₁ j₁ hij₁ =>
    induction e₂ using CompleteEdge.ind with
    | h i₂ j₂ hij₂ =>
      simp only [liftEdge_edgePair, edgePair_eq_iff,
        (Fin.castLE_injective hnm).eq_iff] at h ⊢
      exact h

/-- Lifting an edge along `le_rfl` is the identity. -/
@[simp]
theorem liftEdge_refl {n : ℕ} (e : CompleteEdge n) :
    liftEdge le_rfl e = e := by
  induction e using CompleteEdge.ind with
  | h i j hij =>
    simp [liftEdge_edgePair]

/-- Composition of edge embeddings `liftEdge`. -/
theorem liftEdge_trans {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) (e : CompleteEdge n) :
    liftEdge hmk (liftEdge hnm e) = liftEdge (hnm.trans hmk) e := by
  induction e using CompleteEdge.ind with
  | h i j hij =>
    simp [liftEdge_edgePair]

/-- Characterization of when an edge `edgePair i j hij` of $K_m$ lies in the image of
`liftEdge hnm`. -/
theorem mem_range_liftEdge_edgePair_iff {n m : ℕ} (hnm : n ≤ m)
    (i j : Fin m) (hij : i ≠ j) :
    edgePair i j hij ∈ Set.range (liftEdge hnm) ↔ i.1 < n ∧ j.1 < n := by
  constructor
  · rintro ⟨e, he⟩
    induction e using CompleteEdge.ind with
    | h i' j' hij' =>
      rw [liftEdge_edgePair, edgePair_eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨i'.2, j'.2⟩
      · exact ⟨j'.2, i'.2⟩
  · rintro ⟨hi, hj⟩
    have hij' : (⟨i.1, hi⟩ : Fin n) ≠ ⟨j.1, hj⟩ :=
      fun h ↦ hij (Fin.ext (Fin.mk.inj h))
    refine ⟨edgePair ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij', ?_⟩
    rw [liftEdge_edgePair, edgePair_eq_iff]
    exact Or.inl ⟨Fin.ext rfl, Fin.ext rfl⟩

/-- Symmetry helper for the `Sym2.lift` kernel used in `liftEdgeIntVec` and `liftEdgeVec`. -/
theorem liftEdge_symm_aux {n m : ℕ} (hnm : n ≤ m) {β : Type*} [Zero β]
    (a : CompleteEdge n → β) (i j : Fin m) :
    (if hi : i.1 < n then
      if hj : j.1 < n then
        if hij : (⟨i.1, hi⟩ : Fin n) ≠ ⟨j.1, hj⟩ then
          a (edgePair ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij)
        else 0
      else 0
    else 0) =
    (if hj : j.1 < n then
      if hi : i.1 < n then
        if hji : (⟨j.1, hj⟩ : Fin n) ≠ ⟨i.1, hi⟩ then
          a (edgePair ⟨j.1, hj⟩ ⟨i.1, hi⟩ hji)
        else 0
      else 0
    else 0) := by
  by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
  · simp only [hi, hj, dite_true]
    by_cases hij : (⟨i.1, hi⟩ : Fin n) ≠ ⟨j.1, hj⟩
    · have hji : (⟨j.1, hj⟩ : Fin n) ≠ ⟨i.1, hi⟩ :=
        fun h ↦ hij (Fin.castLE_injective hnm (congrArg (Fin.castLE hnm) h.symm))
      rw [dite_eq_left hij, dite_eq_left hji, edgePair_symm]
    · have hji : ¬ ((⟨j.1, hj⟩ : Fin n) ≠ ⟨i.1, hi⟩) := fun h ↦ hij h.symm
      rw [dite_eq_right hij, dite_eq_right hji]
  · simp only [hi, hj, dite_true, dite_false]
  · simp only [hi, hj, dite_true, dite_false]
  · simp only [hi, hj, dite_false]

/-- Zero-lifting of an integer edge vector $a \in \mathbb{Z}^{E_n}$ to $\mathbb{Z}^{E_m}$ for
$n \le m$: agrees with $a$ on $E_n$ and vanishes on $E_m \setminus E_n$. -/
def liftEdgeIntVec {n m : ℕ} (hnm : n ≤ m) (a : CompleteEdge n → ℤ) :
    CompleteEdge m → ℤ :=
  fun e ↦
    Sym2.lift
      ⟨fun i j ↦
        if hi : i.1 < n then
          if hj : j.1 < n then
            if hij : (⟨i.1, hi⟩ : Fin n) ≠ ⟨j.1, hj⟩ then
              a (edgePair ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij)
            else 0
          else 0
        else 0,
       liftEdge_symm_aux hnm a⟩
      e.1

/-- Definitional unfolding of `liftEdgeIntVec`. -/
theorem liftEdgeIntVec_def {n m : ℕ} (hnm : n ≤ m) (a : CompleteEdge n → ℤ)
    (e : CompleteEdge m) :
    liftEdgeIntVec hnm a e =
      Sym2.lift
        ⟨fun i j ↦
          if hi : i.1 < n then
            if hj : j.1 < n then
              if hij : (⟨i.1, hi⟩ : Fin n) ≠ ⟨j.1, hj⟩ then
                a (edgePair ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij)
              else 0
            else 0
          else 0,
         liftEdge_symm_aux hnm a⟩
        e.1 := rfl

/-- Zero-lifting of a real edge vector $a \in \mathbb{R}^{E_n}$ to $\mathbb{R}^{E_m}$ for
$n \le m$: agrees with $a$ on $E_n$ and vanishes on $E_m \setminus E_n$. -/
def liftEdgeVec {n m : ℕ} (hnm : n ≤ m) (a : CompleteEdge n → ℝ) :
    CompleteEdge m → ℝ :=
  fun e ↦
    Sym2.lift
      ⟨fun i j ↦
        if hi : i.1 < n then
          if hj : j.1 < n then
            if hij : (⟨i.1, hi⟩ : Fin n) ≠ ⟨j.1, hj⟩ then
              a (edgePair ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij)
            else 0
          else 0
        else 0,
       liftEdge_symm_aux hnm a⟩
      e.1

/-- Definitional unfolding of `liftEdgeVec`. -/
theorem liftEdgeVec_def {n m : ℕ} (hnm : n ≤ m) (a : CompleteEdge n → ℝ)
    (e : CompleteEdge m) :
    liftEdgeVec hnm a e =
      Sym2.lift
        ⟨fun i j ↦
          if hi : i.1 < n then
            if hj : j.1 < n then
              if hij : (⟨i.1, hi⟩ : Fin n) ≠ ⟨j.1, hj⟩ then
                a (edgePair ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij)
              else 0
            else 0
          else 0,
         liftEdge_symm_aux hnm a⟩
        e.1 := rfl

/-- Evaluation of `liftEdgeVec` on an embedded edge `liftEdge hnm e`. -/
@[simp]
theorem liftEdgeVec_liftEdge {n m : ℕ} (hnm : n ≤ m) (a : CompleteEdge n → ℝ)
    (e : CompleteEdge n) :
    liftEdgeVec hnm a (liftEdge hnm e) = a e := by
  induction e using CompleteEdge.ind with
  | h i j hij =>
    rw [liftEdge_edgePair, liftEdgeVec_def, coe_edgePair, Sym2.lift_mk]
    dsimp only
    have hi : (Fin.castLE hnm i).1 < n := i.2
    have hj : (Fin.castLE hnm j).1 < n := j.2
    have hij' : (⟨(Fin.castLE hnm i).1, hi⟩ : Fin n) ≠ ⟨(Fin.castLE hnm j).1, hj⟩ :=
      fun h ↦ hij (Fin.ext (Fin.mk.inj h))
    rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left hij']
    congr 1

/-- Evaluation of `liftEdgeIntVec` on an embedded edge `liftEdge hnm e`. -/
@[simp]
theorem liftEdgeIntVec_liftEdge {n m : ℕ} (hnm : n ≤ m) (a : CompleteEdge n → ℤ)
    (e : CompleteEdge n) :
    liftEdgeIntVec hnm a (liftEdge hnm e) = a e := by
  induction e using CompleteEdge.ind with
  | h i j hij =>
    rw [liftEdge_edgePair, liftEdgeIntVec_def, coe_edgePair, Sym2.lift_mk]
    dsimp only
    have hi : (Fin.castLE hnm i).1 < n := i.2
    have hj : (Fin.castLE hnm j).1 < n := j.2
    have hij' : (⟨(Fin.castLE hnm i).1, hi⟩ : Fin n) ≠ ⟨(Fin.castLE hnm j).1, hj⟩ :=
      fun h ↦ hij (Fin.ext (Fin.mk.inj h))
    rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left hij']
    congr 1

/-- Outside the image of `liftEdge hnm`, `liftEdgeVec hnm a` vanishes. -/
theorem liftEdgeVec_of_not_mem_range {n m : ℕ} (hnm : n ≤ m) (a : CompleteEdge n → ℝ)
    {e : CompleteEdge m} (he : e ∉ Set.range (liftEdge hnm)) :
    liftEdgeVec hnm a e = 0 := by
  induction e using CompleteEdge.ind with
  | h i j hij =>
    rw [mem_range_liftEdge_edgePair_iff] at he
    rw [liftEdgeVec_def, coe_edgePair, Sym2.lift_mk]
    dsimp only
    by_cases hi : i.1 < n
    · have hj : ¬ (j.1 < n) := fun hj ↦ he ⟨hi, hj⟩
      rw [dite_eq_left hi, dite_eq_right hj]
    · rw [dite_eq_right hi]

/-- Outside the image of `liftEdge hnm`, `liftEdgeIntVec hnm a` vanishes. -/
theorem liftEdgeIntVec_of_not_mem_range {n m : ℕ} (hnm : n ≤ m) (a : CompleteEdge n → ℤ)
    {e : CompleteEdge m} (he : e ∉ Set.range (liftEdge hnm)) :
    liftEdgeIntVec hnm a e = 0 := by
  induction e using CompleteEdge.ind with
  | h i j hij =>
    rw [mem_range_liftEdge_edgePair_iff] at he
    rw [liftEdgeIntVec_def, coe_edgePair, Sym2.lift_mk]
    dsimp only
    by_cases hi : i.1 < n
    · have hj : ¬ (j.1 < n) := fun hj ↦ he ⟨hi, hj⟩
      rw [dite_eq_left hi, dite_eq_right hj]
    · rw [dite_eq_right hi]

/-- Dot product against a zero-lifted edge vector reduces to the restriction to $E_n$. -/
theorem liftEdgeVec_dotProduct {n m : ℕ} (hnm : n ≤ m)
    (a : CompleteEdge n → ℝ) (x : CompleteEdge m → ℝ) :
    liftEdgeVec hnm a ⬝ᵥ x = a ⬝ᵥ (fun e ↦ x (liftEdge hnm e)) := by
  classical
  simp only [dotProduct]
  let s : Finset (CompleteEdge m) := Finset.univ.image (liftEdge hnm)
  rw [← Finset.sum_sdiff (Finset.subset_univ s)]
  have hzero : ∑ e ∈ Finset.univ \ s, liftEdgeVec hnm a e * x e = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [Finset.mem_sdiff] at he
    have hnot : e ∉ Set.range (liftEdge hnm) := by
      rintro ⟨e', rfl⟩
      exact he.2 (Finset.mem_image_of_mem _ (Finset.mem_univ e'))
    rw [liftEdgeVec_of_not_mem_range hnm a hnot, zero_mul]
  rw [hzero, zero_add, Finset.sum_image]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [liftEdgeVec_liftEdge]
  · intro e₁ _ e₂ _ h
    exact liftEdge_injective hnm h

/-- Real zero-lifting of an integer edge vector agrees with casting `liftEdgeIntVec`. -/
theorem liftEdgeVec_eq_intCast {n m : ℕ} (hnm : n ≤ m) (a : CompleteEdge n → ℤ)
    (e : CompleteEdge m) :
    liftEdgeVec hnm (fun e' ↦ (a e' : ℝ)) e = (liftEdgeIntVec hnm a e : ℝ) := by
  by_cases he : e ∈ Set.range (liftEdge hnm)
  · obtain ⟨e', rfl⟩ := he
    simp
  · rw [liftEdgeVec_of_not_mem_range hnm _ he,
      liftEdgeIntVec_of_not_mem_range hnm _ he, Int.cast_zero]

/-- Zero-lifting along `le_rfl` is the identity. -/
@[simp]
theorem liftEdgeVec_refl {n : ℕ} (a : CompleteEdge n → ℝ) :
    liftEdgeVec le_rfl a = a := by
  ext e
  conv_lhs => rw [← liftEdge_refl e]
  exact liftEdgeVec_liftEdge le_rfl a e

/-- Transitivity of zero-lifting across $n \le m \le k$. -/
theorem liftEdgeVec_trans {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k)
    (a : CompleteEdge n → ℝ) :
    liftEdgeVec hmk (liftEdgeVec hnm a) = liftEdgeVec (hnm.trans hmk) a := by
  ext e
  by_cases he : e ∈ Set.range (liftEdge (hnm.trans hmk))
  · obtain ⟨e', rfl⟩ := he
    rw [liftEdgeVec_liftEdge, ← liftEdge_trans hnm hmk e',
      liftEdgeVec_liftEdge, liftEdgeVec_liftEdge]
  · rw [liftEdgeVec_of_not_mem_range (hnm.trans hmk) a he]
    by_cases hem : e ∈ Set.range (liftEdge hmk)
    · obtain ⟨e'', rfl⟩ := hem
      rw [liftEdgeVec_liftEdge]
      refine liftEdgeVec_of_not_mem_range hnm a ?_
      rintro ⟨e', rfl⟩
      exact he ⟨e', (liftEdge_trans hnm hmk e').symm⟩
    · exact liftEdgeVec_of_not_mem_range hmk _ hem

/-- Zero-lifting of a vector vanishes identically if and only if the vector is zero. -/
theorem liftEdgeVec_eq_zero_iff {n m : ℕ} (hnm : n ≤ m) (a : CompleteEdge n → ℝ) :
    liftEdgeVec hnm a = 0 ↔ a = 0 := by
  constructor
  · intro h
    ext e
    have he := congrFun h (liftEdge hnm e)
    simpa using he
  · rintro rfl
    ext e
    by_cases he : e ∈ Set.range (liftEdge hnm)
    · obtain ⟨e', rfl⟩ := he
      simp
    · exact liftEdgeVec_of_not_mem_range hnm 0 he

/-- Scalar multiplication commutes with zero-lifting. -/
theorem liftEdgeVec_smul {n m : ℕ} (hnm : n ≤ m) (c : ℝ) (a : CompleteEdge n → ℝ) :
    liftEdgeVec hnm (c • a) = c • liftEdgeVec hnm a := by
  ext e
  by_cases he : e ∈ Set.range (liftEdge hnm)
  · obtain ⟨e', rfl⟩ := he
    simp
  · simp [liftEdgeVec_of_not_mem_range hnm _ he]

end LiftEdge

/-! ### 2. Partition restriction and extension -/

section PartitionLift

/-- Setoid on `Fin n` induced by restricting a partition of $V_m$ along `Fin.castLE hnm`. -/
def restrictSetoid {n m : ℕ} (hnm : n ≤ m)
    (P : Finpartition (Finset.univ : Finset (Fin m))) : Setoid (Fin n) where
  r i j := inSamePart P (Fin.castLE hnm i) (Fin.castLE hnm j)
  iseqv :=
    { refl := fun i ↦ inSamePart_self P (Fin.castLE hnm i)
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

/-- Decidability of `restrictSetoid hnm P` inherited from `decidableInSamePart`. -/
instance decidableRestrictSetoid {n m : ℕ} (hnm : n ≤ m)
    (P : Finpartition (Finset.univ : Finset (Fin m))) :
    DecidableRel (restrictSetoid hnm P).r :=
  fun i j ↦ decidableInSamePart P (Fin.castLE hnm i) (Fin.castLE hnm j)

/-- Restrict a node partition of $V_m$ to $V_n$ along `Fin.castLE hnm` for $n \le m$. -/
noncomputable def restrictPartition {n m : ℕ} (hnm : n ≤ m)
    (P : Finpartition (Finset.univ : Finset (Fin m))) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofSetoid (restrictSetoid hnm P)

/-- Two vertices of $V_n$ lie in the same part of `restrictPartition hnm P` if and only if
their embeddings lie in the same part of $P$. -/
@[simp]
theorem inSamePart_restrictPartition {n m : ℕ} (hnm : n ≤ m)
    (P : Finpartition (Finset.univ : Finset (Fin m))) (i j : Fin n) :
    inSamePart (restrictPartition hnm P) i j ↔
      inSamePart P (Fin.castLE hnm i) (Fin.castLE hnm j) := by
  rw [inSamePart_iff_part_eq,
    ← (restrictPartition hnm P).mem_part_iff_part_eq_part
      (Finset.mem_univ i) (Finset.mem_univ j)]
  dsimp [restrictPartition]
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  exact inSamePart_comm P _ _

/-- Characteristic vector of `restrictPartition hnm P` matches `partitionVec P` on lifted
edges. -/
theorem partitionVec_restrictPartition {n m : ℕ} (hnm : n ≤ m)
    (P : Finpartition (Finset.univ : Finset (Fin m))) (e : CompleteEdge n) :
    partitionVec P (liftEdge hnm e) = partitionVec (restrictPartition hnm P) e := by
  induction e using CompleteEdge.ind with
  | h i j hij =>
    simp [liftEdge_edgePair, partitionVec_edgePair, inSamePart_restrictPartition]

/-- Inner product of a zero-lifted edge vector with `partitionVec P` equals the inner product
with `partitionVec (restrictPartition hnm P)`. -/
theorem liftEdgeVec_dotProduct_partitionVec {n m : ℕ} (hnm : n ≤ m)
    (a : CompleteEdge n → ℝ) (P : Finpartition (Finset.univ : Finset (Fin m))) :
    liftEdgeVec hnm a ⬝ᵥ partitionVec P = a ⬝ᵥ partitionVec (restrictPartition hnm P) := by
  rw [liftEdgeVec_dotProduct]
  simp_rw [partitionVec_restrictPartition]

/-- Setoid on `Fin m` extending a partition $P$ of $V_n$ by singletons on $V_m \setminus V_n$. -/
def extendSingletonSetoid {n m : ℕ} (hnm : n ≤ m)
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Setoid (Fin m) where
  r i j :=
    i = j ∨ ∃ (i' j' : Fin n),
      Fin.castLE hnm i' = i ∧ Fin.castLE hnm j' = j ∧ inSamePart P i' j'
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro i j (rfl | ⟨i', j', hi', hj', h⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨j', i', hj', hi', h.symm⟩
      trans := by
        rintro i j k (rfl | ⟨i', j₁, hi', hj₁, h₁⟩) (rfl | ⟨j₂, k', hj₂, hk', h₂⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨j₂, k', hj₂, hk', h₂⟩
        · exact Or.inr ⟨i', j₁, hi', hj₁, h₁⟩
        · have hj : j₁ = j₂ := Fin.castLE_injective hnm (hj₁.trans hj₂.symm)
          subst hj
          exact Or.inr ⟨i', k', hi', hk', h₁.trans h₂⟩ }

/-- Extend a node partition $P$ of $V_n$ to $V_m$ ($n \le m$) by placing each vertex with index
$\ge n$ into its own singleton part. -/
noncomputable def extendPartitionSingleton {n m : ℕ} (hnm : n ≤ m)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Finpartition (Finset.univ : Finset (Fin m)) := by
  classical
  exact Finpartition.ofSetoid (extendSingletonSetoid hnm P)

/-- Characterization of `inSamePart` for `extendPartitionSingleton`. -/
@[simp]
theorem inSamePart_extendPartitionSingleton {n m : ℕ} (hnm : n ≤ m)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (i j : Fin m) :
    inSamePart (extendPartitionSingleton hnm P) i j ↔
      i = j ∨ ∃ (i' j' : Fin n),
        Fin.castLE hnm i' = i ∧ Fin.castLE hnm j' = j ∧ inSamePart P i' j' := by
  classical
  rw [inSamePart_iff_part_eq,
    ← (extendPartitionSingleton hnm P).mem_part_iff_part_eq_part
      (Finset.mem_univ i) (Finset.mem_univ j)]
  dsimp [extendPartitionSingleton]
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  change (j = i ∨ ∃ (j' i' : Fin n),
    Fin.castLE hnm j' = j ∧ Fin.castLE hnm i' = i ∧ inSamePart P j' i') ↔ _
  constructor
  · rintro (rfl | ⟨j', i', hj', hi', h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i', j', hi', hj', h.symm⟩
  · rintro (rfl | ⟨i', j', hi', hj', h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨j', i', hj', hi', h.symm⟩

/-- Restricting `extendPartitionSingleton hnm P` back to $V_n$ recovers $P$. -/
@[simp]
theorem restrictPartition_extendPartitionSingleton {n m : ℕ} (hnm : n ≤ m)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    restrictPartition hnm (extendPartitionSingleton hnm P) = P := by
  apply partitionVec_injective
  ext e
  rw [← partitionVec_restrictPartition]
  induction e using CompleteEdge.ind with
  | h i j hij =>
    have hij' : Fin.castLE hnm i ≠ Fin.castLE hnm j :=
      fun h ↦ hij (Fin.castLE_injective hnm h)
    have hiff : inSamePart (extendPartitionSingleton hnm P)
        (Fin.castLE hnm i) (Fin.castLE hnm j) ↔ inSamePart P i j := by
      rw [inSamePart_extendPartitionSingleton]
      constructor
      · rintro (h | ⟨i', j', hi', hj', h⟩)
        · exact absurd h hij'
        · obtain rfl : i' = i := Fin.castLE_injective hnm hi'
          obtain rfl : j' = j := Fin.castLE_injective hnm hj'
          exact h
      · intro h
        exact Or.inr ⟨i, j, rfl, rfl, h⟩
    simp only [liftEdge_edgePair, partitionVec_edgePair]
    by_cases h1 : inSamePart (extendPartitionSingleton hnm P)
        (Fin.castLE hnm i) (Fin.castLE hnm j)
    · have h2 := hiff.mp h1
      simp [h1, h2]
    · have h2 := mt hiff.mpr h1
      simp [h1, h2]

/-- Dot product of `liftEdgeVec hnm a` with `partitionVec (extendPartitionSingleton hnm P)`
equals `a ⬝ᵥ partitionVec P`. -/
@[simp]
theorem liftEdgeVec_dotProduct_extendPartitionSingleton {n m : ℕ} (hnm : n ≤ m)
    (a : CompleteEdge n → ℝ) (P : Finpartition (Finset.univ : Finset (Fin n))) :
    liftEdgeVec hnm a ⬝ᵥ partitionVec (extendPartitionSingleton hnm P) =
      a ⬝ᵥ partitionVec P := by
  rw [liftEdgeVec_dotProduct_partitionVec, restrictPartition_extendPartitionSingleton]

/-- Dot product of any vector $b \in \mathbb{R}^{E_m}$ with
`partitionVec (extendPartitionSingleton hnm P)` equals the dot product of the restriction of $b$
to $E_n$ with `partitionVec P`. -/
theorem dotProduct_partitionVec_extendPartitionSingleton {n m : ℕ} (hnm : n ≤ m)
    (b : CompleteEdge m → ℝ) (P : Finpartition (Finset.univ : Finset (Fin n))) :
    b ⬝ᵥ partitionVec (extendPartitionSingleton hnm P) =
      (fun e ↦ b (liftEdge hnm e)) ⬝ᵥ partitionVec P := by
  classical
  simp only [dotProduct]
  let s : Finset (CompleteEdge m) := Finset.univ.image (liftEdge hnm)
  rw [← Finset.sum_sdiff (Finset.subset_univ s)]
  have hzero :
      ∑ e ∈ Finset.univ \ s, b e * partitionVec (extendPartitionSingleton hnm P) e = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [Finset.mem_sdiff] at he
    have hnot : e ∉ Set.range (liftEdge hnm) := by
      rintro ⟨e', rfl⟩
      exact he.2 (Finset.mem_image_of_mem _ (Finset.mem_univ e'))
    induction e using CompleteEdge.ind with
    | h i j hij =>
      rw [mem_range_liftEdge_edgePair_iff] at hnot
      have hfalse : ¬ inSamePart (extendPartitionSingleton hnm P) i j := by
        rw [inSamePart_extendPartitionSingleton]
        rintro (rfl | ⟨i', j', rfl, rfl, _⟩)
        · exact hij rfl
        · exact hnot ⟨i'.2, j'.2⟩
      simp [partitionVec_edgePair, hfalse]
  rw [hzero, zero_add, Finset.sum_image]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [partitionVec_restrictPartition, restrictPartition_extendPartitionSingleton]
  · intro e₁ _ e₂ _ h
    exact liftEdge_injective hnm h

/-- Equivalence relation on `Fin (n + 1)` merging `Fin.last n` into `U`. -/
def mergeRel {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (U : Finset (Fin n)) (i j : Fin (n + 1)) : Prop :=
  if hi : i.1 < n then
    if hj : j.1 < n then inSamePart P ⟨i.1, hi⟩ ⟨j.1, hj⟩ else ⟨i.1, hi⟩ ∈ U
  else if hj : j.1 < n then ⟨j.1, hj⟩ ∈ U else True

/-- Symmetry of `mergeRel`. -/
theorem mergeRel_symm {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (U : Finset (Fin n)) {i j : Fin (n + 1)} (h : mergeRel P U i j) :
    mergeRel P U j i := by
  dsimp only [mergeRel] at h ⊢
  by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
  · simp only [hi, hj, dite_true] at h ⊢
    exact h.symm
  · simp only [hi, hj, dite_true, dite_false] at h ⊢
    exact h
  · simp only [hi, hj, dite_true, dite_false] at h ⊢
    exact h
  · simp [hi, hj]

/-- Transitivity of `mergeRel`. -/
theorem mergeRel_trans {n : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    {U : Finset (Fin n)} (hU : U ∈ P.parts) {i j k : Fin (n + 1)}
    (hij : mergeRel P U i j) (hjk : mergeRel P U j k) :
    mergeRel P U i k := by
  dsimp only [mergeRel] at hij hjk ⊢
  by_cases hi : i.1 < n <;> by_cases hj : j.1 < n <;> by_cases hk : k.1 < n
  · simp only [hi, hj, hk, dite_true] at hij hjk ⊢
    exact hij.trans hjk
  · simp only [hi, hj, hk, dite_true, dite_false] at hij hjk ⊢
    rw [inSamePart_iff_part_eq, P.part_eq_of_mem hU hjk] at hij
    rw [← hij]
    exact (P.mem_part_self (a := ⟨i.1, hi⟩)).mpr (Finset.mem_univ _)
  · simp only [hi, hj, hk, dite_true, dite_false] at hij hjk ⊢
    exact ⟨U, hU, hij, hjk⟩
  · simp only [hi, hj, hk, dite_true, dite_false] at hij hjk ⊢
    exact hij
  · simp only [hi, hj, hk, dite_true, dite_false] at hij hjk ⊢
    rw [inSamePart_iff_part_eq, P.part_eq_of_mem hU hij] at hjk
    rw [hjk]
    exact (P.mem_part_self (a := ⟨k.1, hk⟩)).mpr (Finset.mem_univ _)
  · simp [hi, hk]
  · simp only [hi, hj, hk, dite_true, dite_false] at hij hjk ⊢
    exact hjk
  · simp [hi, hk]

/-- Setoid on `Fin (n + 1)` merging `Fin.last n` into `U`. -/
def extendMergeSetoid {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (U : Finset (Fin n)) (hU : U ∈ P.parts) :
    Setoid (Fin (n + 1)) where
  r := mergeRel P U
  iseqv :=
    { refl := fun i ↦ by
        dsimp only [mergeRel]
        by_cases hi : i.1 < n <;> simp [hi]
      symm := mergeRel_symm P U
      trans := mergeRel_trans hU }

/-- Extend a node partition $P$ of $V_n$ to $V_{n+1}$ by merging vertex $n$ (`Fin.last n`) into
an existing part $U \in P$. -/
noncomputable def extendPartitionMerge {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (U : Finset (Fin n)) (hU : U ∈ P.parts) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) := by
  classical
  exact Finpartition.ofSetoid (extendMergeSetoid P U hU)

/-- Characterization of `inSamePart` for `extendPartitionMerge`. -/
@[simp]
theorem inSamePart_extendPartitionMerge {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (U : Finset (Fin n)) (hU : U ∈ P.parts)
    (i j : Fin (n + 1)) :
    inSamePart (extendPartitionMerge P U hU) i j ↔ mergeRel P U i j := by
  classical
  rw [inSamePart_iff_part_eq,
    ← (extendPartitionMerge P U hU).mem_part_iff_part_eq_part
      (Finset.mem_univ i) (Finset.mem_univ j)]
  dsimp [extendPartitionMerge]
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  exact ⟨mergeRel_symm P U, mergeRel_symm P U⟩

/-- Restricting `extendPartitionMerge P U hU` back to $V_n$ recovers $P$. -/
@[simp]
theorem restrictPartition_extendPartitionMerge {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (U : Finset (Fin n)) (hU : U ∈ P.parts) :
    restrictPartition (Nat.le_succ n) (extendPartitionMerge P U hU) = P := by
  apply partitionVec_injective
  ext e
  rw [← partitionVec_restrictPartition]
  induction e using CompleteEdge.ind with
  | h i j hij =>
    simp [liftEdge_edgePair, partitionVec_edgePair, mergeRel, i.2, j.2]

/-- In `extendPartitionMerge P U hU`, vertex `Fin.castSucc i` lies in the same part as
`Fin.last n` if and only if $i \in U$. -/
theorem inSamePart_extendPartitionMerge_last {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (U : Finset (Fin n)) (hU : U ∈ P.parts)
    (i : Fin n) :
    inSamePart (extendPartitionMerge P U hU) (Fin.castSucc i) (Fin.last n) ↔ i ∈ U := by
  simp [mergeRel, i.2]

end PartitionLift

/-! ### 3. Validity, counterexample at $n = 2$, and Zero Lifting for $n \ge 3$ -/

section ZeroLifting

/-- Zero-lifting preserves validity of linear inequalities on $\mathrm{CP}_n$ for all
$n \le m$. -/
theorem validInequality_liftEdgeVec_iff {n m : ℕ} (hnm : n ≤ m)
    (a : CompleteEdge n → ℝ) (α : ℝ) :
    ValidInequality (liftEdgeVec hnm a) α ↔ ValidInequality a α := by
  rw [validInequality_iff_forall_partition, validInequality_iff_forall_partition]
  constructor
  · intro h P
    have hP := h (extendPartitionSingleton hnm P)
    rwa [liftEdgeVec_dotProduct_extendPartitionSingleton] at hP
  · intro h P
    rw [liftEdgeVec_dotProduct_partitionVec]
    exact h (restrictPartition hnm P)

/-- Every facet-inducing inequality $a^\top x \le \alpha$ is satisfied at equality by the
characteristic vector $x^P$ of at least one node partition $P$. -/
theorem exists_partition_mem_inducedFace {n : ℕ} {a : CompleteEdge n → ℝ} {α : ℝ}
    (ha : InducesFacet a α) :
    ∃ P : Finpartition (Finset.univ : Finset (Fin n)), a ⬝ᵥ partitionVec P = α := by
  by_contra hno
  push Not at hno
  have hS : {P : Finpartition (Finset.univ : Finset (Fin n)) |
      a ⬝ᵥ partitionVec P = α} = ∅ := by
    ext P
    simpa using hno P
  have hface := inducedFace_eq_convexHull_partitions ha.1
  rw [hS, Set.image_empty, convexHull_empty] at hface
  obtain ⟨x, hx⟩ := ha.2.2.1
  rw [hface] at hx
  exact hx

/-- A facet-inducing inequality $a^\top x \le \alpha$ has nonzero normal vector $a \ne 0$. -/
theorem ne_zero_of_inducesFacet {n : ℕ} {a : CompleteEdge n → ℝ} {α : ℝ}
    (ha : InducesFacet a α) : a ≠ 0 := by
  rintro rfl
  obtain ⟨x₀, _, hx₀⟩ := ha.2.2.1
  have hα : α = 0 := by simpa using hx₀.symm
  subst hα
  apply ha.2.2.2.1
  ext x
  simp

/-- Scaling a facet-inducing inequality by a strictly positive scalar preserves facet
induction. -/
theorem InducesFacet.smul {n : ℕ} {a : CompleteEdge n → ℝ} {α c : ℝ}
    (hc : 0 < c) (ha : InducesFacet a α) :
    InducesFacet (c • a) (c * α) := by
  rw [inducesFacet_iff]
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · rw [smul_dotProduct, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ha.1 x hx) hc.le
  · have hface : InducedFace (c • a) (c * α) = InducedFace a α := by
      ext x
      simp only [mem_inducedFace_iff, smul_dotProduct, smul_eq_mul]
      exact and_congr_right fun _ ↦ mul_left_cancel_iff_of_pos hc
    rw [hface]
    exact ha.2

private lemma completeEdge_two_eq (e : CompleteEdge 2) :
    e = edgePair 0 1 (by decide) := by
  induction e using CompleteEdge.ind with
  | h i j hij =>
    rw [edgePair_eq_iff]
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    have hij' : i ≠ j := fun h ↦ hij (Fin.ext h)
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- On $K_2$, the inequality $x_{\{0,1\}} \le 1$ induces a facet of $\mathrm{CP}_2$. -/
theorem inducesFacet_one_two :
    InducesFacet (fun _ : CompleteEdge 2 ↦ (1 : ℝ)) 1 := by
  let a : CompleteEdge 2 → ℝ := fun _ ↦ 1
  let e₀₁ : CompleteEdge 2 := edgePair 0 1 (by decide)
  have hvalid : ValidInequality a 1 := by
    rw [validInequality_iff_forall_partition]
    intro P
    have hsum : a ⬝ᵥ partitionVec P = partitionVec P e₀₁ := by
      simp only [dotProduct]
      rw [Finset.sum_eq_single e₀₁]
      · dsimp only [a]
        rw [one_mul]
      · intro e _ he
        exact absurd (completeEdge_two_eq e) he
      · intro hmem
        exact absurd (Finset.mem_univ e₀₁) hmem
    rw [hsum]
    exact (partitionVec_boxInequalities P e₀₁).2
  have hne : ∃ P : Finpartition (Finset.univ : Finset (Fin 2)),
      a ⬝ᵥ partitionVec P = 1 := by
    refine ⟨⊤, ?_⟩
    have htop_mem : (Finset.univ : Finset (Fin 2)) ∈
        (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts := by
      change (Finset.univ : Finset (Fin 2)) ∈ ({Finset.univ} : Finset (Finset (Fin 2)))
      exact Finset.mem_singleton.mpr rfl
    have hsame : inSamePart (⊤ : Finpartition (Finset.univ : Finset (Fin 2))) 0 1 :=
      ⟨Finset.univ, htop_mem, Finset.mem_univ 0, Finset.mem_univ 1⟩
    have hsum : a ⬝ᵥ partitionVec (⊤ : Finpartition (Finset.univ : Finset (Fin 2))) =
        partitionVec (⊤ : Finpartition (Finset.univ : Finset (Fin 2))) e₀₁ := by
      simp only [dotProduct]
      rw [Finset.sum_eq_single e₀₁]
      · dsimp only [a]
        rw [one_mul]
      · intro e _ he
        exact absurd (completeEdge_two_eq e) he
      · intro hmem
        exact absurd (Finset.mem_univ e₀₁) hmem
    rw [hsum, partitionVec_edgePair_eq_one_iff]
    exact hsame
  have ha_ne : a ≠ 0 := by
    intro h
    have h0 := congrFun h e₀₁
    dsimp only [a, Pi.zero_apply] at h0
    exact one_ne_zero h0
  refine inducesFacet_of_unique_partition_normal hvalid hne ha_ne ?_
  intro b β _ _
  refine ⟨b e₀₁, ?_⟩
  ext e
  rw [completeEdge_two_eq e]
  dsimp only [a, Pi.smul_apply, smul_eq_mul]
  rw [mul_one]

/-- Counterexample to unguarded zero lifting at $n = 2, m = 3$: lifting $x_{\{0,1\}} \le 1$
from $K_2$ to $K_3$ does not induce a facet of $\mathrm{CP}_3$, because every partition in
its induced face satisfies $x_{\{0,2\}} - x_{\{1,2\}} = 0$. -/
theorem not_inducesFacet_liftEdgeVec_one_two_three :
    ¬ InducesFacet
      (liftEdgeVec (by omega : 2 ≤ 3) (fun _ : CompleteEdge 2 ↦ (1 : ℝ))) 1 := by
  let h23 : 2 ≤ 3 := by omega
  let a₁ : CompleteEdge 2 → ℝ := fun _ ↦ 1
  let a₃ : CompleteEdge 3 → ℝ := liftEdgeVec h23 a₁
  let e₀₁ : CompleteEdge 3 := edgePair 0 1 (by decide)
  let e₀₂ : CompleteEdge 3 := edgePair 0 2 (by decide)
  let e₁₂ : CompleteEdge 3 := edgePair 1 2 (by decide)
  let b : CompleteEdge 3 → ℝ := Pi.single e₀₂ 1 - Pi.single e₁₂ 1
  have hvalid : ValidInequality a₃ 1 :=
    (validInequality_liftEdgeVec_iff h23 a₁ 1).mpr inducesFacet_one_two.1
  have heq : ∀ P : Finpartition (Finset.univ : Finset (Fin 3)),
      a₃ ⬝ᵥ partitionVec P = 1 → b ⬝ᵥ partitionVec P = 0 := by
    intro P hP
    have he₀₁ : liftEdge h23 (edgePair 0 1 (by decide)) = e₀₁ := Subtype.ext rfl
    have hdot : a₃ ⬝ᵥ partitionVec P = partitionVec P e₀₁ := by
      rw [liftEdgeVec_dotProduct]
      simp only [dotProduct]
      rw [Finset.sum_eq_single (edgePair 0 1 (by decide))]
      · dsimp only [a₁]
        rw [one_mul, he₀₁]
      · intro e _ he
        exact absurd (completeEdge_two_eq e) he
      · intro hmem
        exact absurd (Finset.mem_univ (edgePair 0 1 (by decide))) hmem
    rw [hdot, partitionVec_edgePair_eq_one_iff] at hP
    have hcomm : inSamePart P 0 2 ↔ inSamePart P 1 2 :=
      ⟨fun h ↦ hP.symm.trans h, fun h ↦ hP.trans h⟩
    have hvec : partitionVec P e₀₂ = partitionVec P e₁₂ := by
      simp only [e₀₂, e₁₂, partitionVec_edgePair]
      by_cases h02 : inSamePart P 0 2
      · simp [h02, hcomm.mp h02]
      · simp [h02, mt hcomm.mpr h02]
    simp [b, sub_dotProduct, hvec]
  have hnot : ¬ ∃ c : ℝ, b = c • a₃ := by
    rintro ⟨c, hc⟩
    have hval := congrFun hc e₀₂
    have hne : e₀₂ ≠ e₁₂ := by
      rw [ne_eq, edgePair_eq_iff]
      decide
    have hnot_range : e₀₂ ∉ Set.range (liftEdge h23) := by
      rw [mem_range_liftEdge_edgePair_iff]
      decide
    simp [b, a₃, hne, liftEdgeVec_of_not_mem_range h23 a₁ hnot_range] at hval
  exact not_inducesFacet_of_partition_equation hvalid heq hnot

private def lastEdge (n : ℕ) (v : Fin n) : CompleteEdge (n + 1) :=
  edgePair (Fin.castSucc v) (Fin.last n) (Fin.castSucc_ne_last v)

private lemma lastEdge_injective (n : ℕ) : Function.Injective (lastEdge n) := by
  intro v₁ v₂ h
  dsimp [lastEdge] at h
  rw [edgePair_eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Fin.castSucc_injective n h1
  · exact absurd h1 (Fin.castSucc_ne_last v₁)

private lemma lastEdge_not_mem_range (n : ℕ) (v : Fin n) :
    lastEdge n v ∉ Set.range (liftEdge (Nat.le_succ n)) := by
  dsimp [lastEdge]
  rw [mem_range_liftEdge_edgePair_iff]
  simp

private lemma eq_liftEdge_or_lastEdge {n : ℕ} (e : CompleteEdge (n + 1)) :
    (∃ e₀ : CompleteEdge n, e = liftEdge (Nat.le_succ n) e₀) ∨
      (∃ v : Fin n, e = lastEdge n v) := by
  by_cases he : e ∈ Set.range (liftEdge (Nat.le_succ n))
  · obtain ⟨e₀, rfl⟩ := he
    exact Or.inl ⟨e₀, rfl⟩
  · refine Or.inr ?_
    induction e using CompleteEdge.ind with
    | h i j hij =>
      rw [mem_range_liftEdge_edgePair_iff] at he
      by_cases hi : i.1 < n
      · have hj : ¬ (j.1 < n) := fun hj ↦ he ⟨hi, hj⟩
        have hj_val : j.1 = n := by
          have hj_lt := j.2
          omega
        have hj_last : j = Fin.last n := Fin.ext (hj_val.trans (Fin.val_last n).symm)
        have hi_cast : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
        refine ⟨⟨i.1, hi⟩, ?_⟩
        dsimp [lastEdge]
        rw [edgePair_eq_iff]
        exact Or.inl ⟨hi_cast, hj_last⟩
      · have hi_val : i.1 = n := by
          have hi_lt := i.2
          omega
        have hi_last : i = Fin.last n := Fin.ext (hi_val.trans (Fin.val_last n).symm)
        have hj : j.1 < n := by
          by_contra hj_not
          have hj_val : j.1 = n := by
            have hj_lt := j.2
            omega
          exact hij (Fin.ext (hi_val.trans hj_val.symm))
        have hj_cast : j = Fin.castSucc ⟨j.1, hj⟩ := Fin.ext rfl
        refine ⟨⟨j.1, hj⟩, ?_⟩
        dsimp [lastEdge]
        rw [edgePair_eq_iff]
        exact Or.inr ⟨hi_last, hj_cast⟩

private lemma sum_completeEdge_succ (n : ℕ) (f : CompleteEdge (n + 1) → ℝ) :
    (∑ e : CompleteEdge (n + 1), f e) =
      (∑ e₀ : CompleteEdge n, f (liftEdge (Nat.le_succ n) e₀)) +
        (∑ v : Fin n, f (lastEdge n v)) := by
  classical
  let s₁ : Finset (CompleteEdge (n + 1)) := Finset.univ.image (liftEdge (Nat.le_succ n))
  let s₂ : Finset (CompleteEdge (n + 1)) := Finset.univ.image (lastEdge n)
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    rintro e he₁ he₂
    rw [Finset.mem_image] at he₁ he₂
    obtain ⟨e₀, _, rfl⟩ := he₁
    obtain ⟨v, _, hv⟩ := he₂
    exact lastEdge_not_mem_range n v ⟨e₀, hv.symm⟩
  have hunion : s₁ ∪ s₂ = Finset.univ := by
    ext e
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    refine ⟨fun _ ↦ Finset.mem_univ e, fun _ ↦ ?_⟩
    rcases eq_liftEdge_or_lastEdge e with ⟨e₀, rfl⟩ | ⟨v, rfl⟩
    · exact Or.inl ⟨e₀, Finset.mem_univ e₀, rfl⟩
    · exact Or.inr ⟨v, Finset.mem_univ v, rfl⟩
  rw [← hunion, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ liftEdge_injective (Nat.le_succ n) h),
    Finset.sum_image (fun _ _ _ _ h ↦ lastEdge_injective n h)]

private lemma dotProduct_partitionVec_extendPartitionMerge {n : ℕ}
    (b : CompleteEdge (n + 1) → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (U : Finset (Fin n)) (hU : U ∈ P.parts) :
    b ⬝ᵥ partitionVec (extendPartitionMerge P U hU) =
      (fun e ↦ b (liftEdge (Nat.le_succ n) e)) ⬝ᵥ partitionVec P +
        ∑ v ∈ U, b (lastEdge n v) := by
  simp only [dotProduct]
  rw [sum_completeEdge_succ]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [partitionVec_restrictPartition, restrictPartition_extendPartitionMerge]
  · have hterm : ∀ v : Fin n,
        b (lastEdge n v) * partitionVec (extendPartitionMerge P U hU) (lastEdge n v) =
          if v ∈ U then b (lastEdge n v) else 0 := by
      intro v
      dsimp only [lastEdge]
      rw [partitionVec_edgePair]
      by_cases hv : v ∈ U
      · have hsame : inSamePart (extendPartitionMerge P U hU)
            (Fin.castSucc v) (Fin.last n) :=
          (inSamePart_extendPartitionMerge_last P U hU v).mpr hv
        simp [hv, hsame]
      · have hsame : ¬ inSamePart (extendPartitionMerge P U hU)
            (Fin.castSucc v) (Fin.last n) :=
          mt (inSamePart_extendPartitionMerge_last P U hU v).mp hv
        simp [hv, hsame]
    simp_rw [hterm, ← Finset.sum_filter]
    congr 1
    ext v
    simp

private def incVec (n : ℕ) (u v : Fin n) (e : CompleteEdge n) : ℝ :=
  if e.1 = s(u, v) then 1 else 0

private lemma incVec_self {n : ℕ} (u : Fin n) (e : CompleteEdge n) :
    incVec n u u e = 0 := by
  dsimp only [incVec]
  induction e using CompleteEdge.ind with
  | h i j hij =>
    rw [coe_edgePair]
    by_cases h : s(i, j) = s(u, u)
    · exfalso
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hij rfl
      · exact hij rfl
    · simp [h]

private lemma incVec_eq_single {n : ℕ} {u v : Fin n} (hvu : v ≠ u) :
    incVec n u v = Pi.single (edgePair u v (Ne.symm hvu)) (1 : ℝ) := by
  ext e
  dsimp only [incVec]
  induction e using CompleteEdge.ind with
  | h i j hij =>
    rw [coe_edgePair, Pi.single_apply]
    by_cases h1 : s(i, j) = s(u, v)
    · have h2 : edgePair i j hij = edgePair u v (Ne.symm hvu) := by
        rw [edgePair_eq_iff]
        exact Sym2.eq_iff.mp h1
      simp [h1, h2]
    · have h2 : edgePair i j hij ≠ edgePair u v (Ne.symm hvu) := by
        rw [ne_eq, edgePair_eq_iff, ← Sym2.eq_iff]
        exact h1
      simp [h1, h2]

private lemma sum_incVec_eq_z {n : ℕ} (w : Fin n → ℝ) (u : Fin n) (e : CompleteEdge n) :
    (∑ v : Fin n, w v * incVec n u v e) =
      Sym2.lift
        ⟨fun i j ↦ if i = u then w j else if j = u then w i else 0,
         fun i j ↦ by
           by_cases hi : i = u <;> by_cases hj : j = u
           · subst hi hj; rfl
           · subst hi; simp [hj]
           · subst hj; simp [hi]
           · simp [hi, hj]⟩
        e.1 := by
  induction e using CompleteEdge.ind with
  | h i j hij =>
    rw [coe_edgePair, Sym2.lift_mk]
    dsimp only
    by_cases hi : i = u <;> by_cases hj : j = u
    · subst hi hj
      exact absurd rfl hij
    · rcases hi with rfl
      simp only [hj, ite_true, ite_false]
      rw [Finset.sum_eq_single j]
      · have h1 : incVec n i j (edgePair i j hij) = 1 := by
          rw [incVec_eq_single (Ne.symm hij), Pi.single_eq_same]
        rw [h1, mul_one]
      · intro v _ hvj
        by_cases hvi : v = i
        · subst v
          rw [incVec_self, mul_zero]
        · have hne : edgePair i j hij ≠ edgePair i v (Ne.symm hvi) := by
            rw [ne_eq, edgePair_eq_iff]
            rintro (⟨_, rfl⟩ | ⟨hiv, _⟩)
            · exact hvj rfl
            · exact hvi hiv.symm
          rw [incVec_eq_single hvi, Pi.single_eq_of_ne hne, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ j) hmem
    · rcases hj with rfl
      simp only [hi, ite_true, ite_false]
      rw [Finset.sum_eq_single i]
      · have heq : edgePair j i (Ne.symm hij) = edgePair i j hij := edgePair_symm i j hij
        rw [incVec_eq_single hij, heq, Pi.single_eq_same, mul_one]
      · intro v _ hvi
        by_cases hvj : v = j
        · subst v
          rw [incVec_self, mul_zero]
        · have hne : edgePair i j hij ≠ edgePair j v (Ne.symm hvj) := by
            rw [ne_eq, edgePair_eq_iff]
            rintro (⟨hij', _⟩ | ⟨hiv, _⟩)
            · exact hij hij'
            · exact hvi hiv.symm
          rw [incVec_eq_single hvj, Pi.single_eq_of_ne hne, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
    · simp only [hi, hj, ite_false]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hvu : v = u
      · subst v
        rw [incVec_self, mul_zero]
      · have hne : edgePair i j hij ≠ edgePair u v (Ne.symm hvu) := by
          rw [ne_eq, edgePair_eq_iff]
          rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
          · exact hi rfl
          · exact hj rfl
        rw [incVec_eq_single hvu, Pi.single_eq_of_ne hne, mul_zero]

/-- Single-step zero lifting ($n \mapsto n + 1$): for $n \ge 3$, if $a^\top x \le \alpha$
induces a facet of $\mathrm{CP}_n$, then its zero-lifting induces a facet of
$\mathrm{CP}_{n+1}$. -/
theorem zeroLifting_step {n : ℕ} (hn : 3 ≤ n) {a : CompleteEdge n → ℝ} {α : ℝ}
    (ha : InducesFacet a α) :
    InducesFacet (liftEdgeVec (Nat.le_succ n) a) α := by
  let hsn : n ≤ n + 1 := Nat.le_succ n
  let a' : CompleteEdge (n + 1) → ℝ := liftEdgeVec hsn a
  have hvalid : ValidInequality a' α :=
    (validInequality_liftEdgeVec_iff hsn a α).mpr ha.1
  obtain ⟨P₀, hP₀⟩ := exists_partition_mem_inducedFace ha
  have hne : ∃ P' : Finpartition (Finset.univ : Finset (Fin (n + 1))),
      a' ⬝ᵥ partitionVec P' = α :=
    ⟨extendPartitionSingleton hsn P₀, by
      rw [liftEdgeVec_dotProduct_extendPartitionSingleton, hP₀]⟩
  have ha_ne : a' ≠ 0 :=
    mt (liftEdgeVec_eq_zero_iff hsn a).mp (ne_zero_of_inducesFacet ha)
  refine inducesFacet_of_unique_partition_normal hvalid hne ha_ne ?_
  intro b β hb hsub
  let b₀ : CompleteEdge n → ℝ := fun e ↦ b (liftEdge hsn e)
  have hb₀ : ValidInequality b₀ β := by
    rw [validInequality_iff_forall_partition]
    intro P
    rw [← dotProduct_partitionVec_extendPartitionSingleton hsn b P]
    exact hb (partitionVec (extendPartitionSingleton hsn P))
      (partitionVec_mem_cliquePartitionPolytope _)
  have hconv₀ : Convex ℝ (InducedFace b₀ β) := by
    intro x hx y hy r s hr hs hrs
    refine ⟨convex_cliquePartitionPolytope n hx.1 hy.1 hr hs hrs, ?_⟩
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hx.2, hy.2]
    linear_combination β * hrs
  have hsub₀ : InducedFace a α ⊆ InducedFace b₀ β := by
    rw [inducedFace_eq_convexHull_partitions ha.1]
    refine convexHull_min ?_ hconv₀
    rintro _ ⟨P, hP, rfl⟩
    change a ⬝ᵥ partitionVec P = α at hP
    refine ⟨partitionVec_mem_cliquePartitionPolytope P, ?_⟩
    rw [← dotProduct_partitionVec_extendPartitionSingleton hsn b P]
    refine hsub (extendPartitionSingleton hsn P) ?_
    rw [liftEdgeVec_dotProduct_extendPartitionSingleton]
    exact hP
  obtain ⟨c, hbc, _⟩ := eq_of_inducesFacet_subset ha hb₀ hsub₀
  let w : Fin n → ℝ := fun v ↦ b (lastEdge n v)
  have hw_part : ∀ P : Finpartition (Finset.univ : Finset (Fin n)),
      a ⬝ᵥ partitionVec P = α → ∀ U ∈ P.parts, ∑ v ∈ U, w v = 0 := by
    intro P hP U hU
    have hsing : b ⬝ᵥ partitionVec (extendPartitionSingleton hsn P) = β := by
      refine hsub (extendPartitionSingleton hsn P) ?_
      rw [liftEdgeVec_dotProduct_extendPartitionSingleton]
      exact hP
    have hmerge : b ⬝ᵥ partitionVec (extendPartitionMerge P U hU) = β := by
      refine hsub (extendPartitionMerge P U hU) ?_
      rw [liftEdgeVec_dotProduct_partitionVec, restrictPartition_extendPartitionMerge]
      exact hP
    rw [dotProduct_partitionVec_extendPartitionSingleton] at hsing
    rw [dotProduct_partitionVec_extendPartitionMerge] at hmerge
    change b₀ ⬝ᵥ partitionVec P + ∑ v ∈ U, w v = β at hmerge
    change b₀ ⬝ᵥ partitionVec P = β at hsing
    linarith
  have hw_total : ∑ v : Fin n, w v = 0 := by
    calc
      ∑ v : Fin n, w v = ∑ v ∈ P₀.parts.biUnion id, w v := by
        rw [P₀.biUnion_parts]
      _ = ∑ U ∈ P₀.parts, ∑ v ∈ U, w v :=
        Finset.sum_biUnion P₀.disjoint
      _ = 0 := Finset.sum_eq_zero fun U hU ↦ hw_part P₀ hP₀ U hU
  let z : Fin n → CompleteEdge n → ℝ := fun u e ↦
    Sym2.lift
      ⟨fun i j ↦ if i = u then w j else if j = u then w i else 0,
       fun i j ↦ by
         by_cases hi : i = u <;> by_cases hj : j = u
         · subst hi hj; rfl
         · subst hi; simp [hj]
         · subst hj; simp [hi]
         · simp [hi, hj]⟩
      e.1
  have hz_eq : ∀ (u : Fin n) (P : Finpartition (Finset.univ : Finset (Fin n))),
      a ⬝ᵥ partitionVec P = α → z u ⬝ᵥ partitionVec P = -w u := by
    intro u P hP
    have hz_sum : z u ⬝ᵥ partitionVec P =
        ∑ v : Fin n, w v * (incVec n u v ⬝ᵥ partitionVec P) := by
      simp only [dotProduct]
      have h1 : (∑ e : CompleteEdge n, z u e * partitionVec P e) =
          ∑ e : CompleteEdge n, (∑ v : Fin n, w v * incVec n u v e) * partitionVec P e := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [sum_incVec_eq_z]
      rw [h1]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      ring
    rw [hz_sum]
    have hterm : ∀ v : Fin n, w v * (incVec n u v ⬝ᵥ partitionVec P) =
        (if v ∈ P.part u then w v else 0) - (if v = u then w v else 0) := by
      intro v
      by_cases hvu : v = u
      · subst hvu
        have h0 : incVec n v v ⬝ᵥ partitionVec P = 0 := by
          simp only [dotProduct, incVec_self, zero_mul, Finset.sum_const_zero]
        have hu_mem : v ∈ P.part v := (P.mem_part_self (a := v)).mpr (Finset.mem_univ v)
        simp [h0, hu_mem]
      · have hdot : incVec n u v ⬝ᵥ partitionVec P =
            partitionVec P (edgePair u v (Ne.symm hvu)) := by
          rw [incVec_eq_single hvu, single_dotProduct, one_mul]
        rw [hdot, partitionVec_edgePair]
        have hsame_iff : inSamePart P u v ↔ v ∈ P.part u := by
          rw [inSamePart_iff_part_eq, eq_comm]
          exact (P.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u)).symm
        by_cases hmem : v ∈ P.part u
        · have hsame : inSamePart P u v := hsame_iff.mpr hmem
          simp [hsame, hmem, hvu]
        · have hsame : ¬ inSamePart P u v := mt hsame_iff.mp hmem
          simp [hsame, hmem, hvu]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_filter]
    have hfilter_part : (Finset.univ.filter fun v ↦ v ∈ P.part u) = P.part u := by
      ext v
      simp
    have hfilter_eq : (Finset.univ.filter fun v ↦ v = u) = {u} := by
      ext v
      simp
    rw [hfilter_part, hfilter_eq, Finset.sum_singleton]
    have hpart_zero : ∑ v ∈ P.part u, w v = 0 :=
      hw_part P hP (P.part u) (P.part_mem.mpr (Finset.mem_univ u))
    linarith
  have hlam : ∀ u : Fin n, ∃ l : ℝ, z u = l • a := by
    intro u
    by_contra hnot
    exact not_inducesFacet_of_partition_equation ha.1 (hz_eq u) hnot ha
  have hw_zero : ∀ u : Fin n, w u = 0 := by
    by_contra hne_w
    push Not at hne_w
    obtain ⟨u₀, hu₀⟩ := hne_w
    have hv_ex : ∃ v₀ : Fin n, v₀ ≠ u₀ ∧ w v₀ ≠ 0 := by
      by_contra hno_v
      push Not at hno_v
      have hsum_u₀ : ∑ v : Fin n, w v = w u₀ :=
        Finset.sum_eq_single u₀ (fun v _ hv ↦ hno_v v hv)
          (fun hmem ↦ absurd (Finset.mem_univ u₀) hmem)
      exact hu₀ (hsum_u₀.symm.trans hw_total)
    obtain ⟨v₀, hv₀_ne, hv₀⟩ := hv_ex
    have hk_pos : 0 < ((Finset.univ.erase u₀).erase v₀).card := by
      have h1 : ((Finset.univ : Finset (Fin n)).erase u₀).card ≤
          (Finset.univ : Finset (Fin n)).card := Finset.card_erase_le
      have h2 : ((Finset.univ.erase u₀).erase v₀).card ≤
          ((Finset.univ : Finset (Fin n)).erase u₀).card := Finset.card_erase_le
      have h3 : (Finset.univ : Finset (Fin n)).card - 1 ≤
          ((Finset.univ : Finset (Fin n)).erase u₀).card :=
        Finset.pred_card_le_card_erase
      have h4 : ((Finset.univ : Finset (Fin n)).erase u₀).card - 1 ≤
          ((Finset.univ.erase u₀).erase v₀).card :=
        Finset.pred_card_le_card_erase
      rw [Finset.card_fin] at h3
      omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hk_pos
    have hkv₀ : k ≠ v₀ := (Finset.mem_erase.mp hk).1
    have hku₀ : k ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    obtain ⟨l₀, hl₀⟩ := hlam u₀
    obtain ⟨lk, hlk⟩ := hlam k
    have ha_uv : a (edgePair u₀ v₀ (Ne.symm hv₀_ne)) ≠ 0 := by
      have hval := congrFun hl₀ (edgePair u₀ v₀ (Ne.symm hv₀_ne))
      have hz_val : z u₀ (edgePair u₀ v₀ (Ne.symm hv₀_ne)) = w v₀ := by
        simp [z]
      rw [hz_val, Pi.smul_apply, smul_eq_mul] at hval
      intro ha0
      rw [ha0, mul_zero] at hval
      exact hv₀ hval
    have hlk_zero : lk = 0 := by
      have hval := congrFun hlk (edgePair u₀ v₀ (Ne.symm hv₀_ne))
      have hz_val : z k (edgePair u₀ v₀ (Ne.symm hv₀_ne)) = 0 := by
        simp [z, Ne.symm hku₀, Ne.symm hkv₀]
      rw [hz_val, Pi.smul_apply, smul_eq_mul] at hval
      exact (mul_eq_zero.mp hval.symm).resolve_right ha_uv
    have hwu₀ : w u₀ = 0 := by
      have hval := congrFun hlk (edgePair k u₀ hku₀)
      have hz_val : z k (edgePair k u₀ hku₀) = w u₀ := by
        simp [z]
      rw [hz_val, Pi.smul_apply, smul_eq_mul, hlk_zero, zero_mul] at hval
      exact hval
    exact hu₀ hwu₀
  refine ⟨c, ?_⟩
  ext e
  rcases eq_liftEdge_or_lastEdge e with ⟨e₀, rfl⟩ | ⟨v, rfl⟩
  · have hb_e₀ := congrFun hbc e₀
    simp only [b₀, Pi.smul_apply, smul_eq_mul] at hb_e₀ ⊢
    rw [liftEdgeVec_liftEdge, hb_e₀]
  · have hv0 : b (lastEdge n v) = 0 := hw_zero v
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hv0, liftEdgeVec_of_not_mem_range hsn a (lastEdge_not_mem_range n v), mul_zero]

/-- Zero Lifting Theorem: for $n \ge 3$ and $n \le m$, if $a^\top x \le \alpha$ induces a
facet of $\mathrm{CP}_n$, then its zero-lifting induces a facet of $\mathrm{CP}_m$. -/
theorem zeroLifting {n m : ℕ} (hn : 3 ≤ n) (hnm : n ≤ m)
    {a : CompleteEdge n → ℝ} {α : ℝ} (ha : InducesFacet a α) :
    InducesFacet (liftEdgeVec hnm a) α := by
  induction m, hnm using Nat.le_induction with
  | base =>
    simpa using ha
  | succ k hnk ih =>
    rw [← liftEdgeVec_trans hnk (Nat.le_succ k) a]
    exact zeroLifting_step (hn.trans hnk) ih

/-- Integer Zero Lifting Theorem: for $n \ge 3$ and $n \le m$, if an integer inequality
$a^\top x \le \alpha$ induces a facet of $\mathrm{CP}_n$, then its integer zero-lifting
induces a facet of $\mathrm{CP}_m$. -/
theorem zeroLifting_int {n m : ℕ} (hn : 3 ≤ n) (hnm : n ≤ m)
    {a : CompleteEdge n → ℤ} {α : ℤ}
    (ha : InducesFacet (fun e ↦ (a e : ℝ)) (α : ℝ)) :
    InducesFacet (fun e ↦ (liftEdgeIntVec hnm a e : ℝ)) (α : ℝ) := by
  have heq : (fun e ↦ (liftEdgeIntVec hnm a e : ℝ)) =
      liftEdgeVec hnm (fun e ↦ (a e : ℝ)) := by
    ext e
    exact (liftEdgeVec_eq_intCast hnm a e).symm
  rw [heq]
  exact zeroLifting hn hnm ha

/-- Downward reflection of facets: if the zero-lifting of $a^\top x \le \alpha$ to
$\mathrm{CP}_m$ ($n \le m$) induces a facet of $\mathrm{CP}_m$, then $a^\top x \le \alpha$
induces a facet of $\mathrm{CP}_n$. -/
theorem inducesFacet_of_liftEdgeVec {n m : ℕ} (hnm : n ≤ m)
    {a : CompleteEdge n → ℝ} {α : ℝ} (h : InducesFacet (liftEdgeVec hnm a) α) :
    InducesFacet a α := by
  have hvalid : ValidInequality a α :=
    (validInequality_liftEdgeVec_iff hnm a α).mp h.1
  obtain ⟨P', hP'⟩ := exists_partition_mem_inducedFace h
  have hne : ∃ P : Finpartition (Finset.univ : Finset (Fin n)),
      a ⬝ᵥ partitionVec P = α :=
    ⟨restrictPartition hnm P', by
      rw [← liftEdgeVec_dotProduct_partitionVec, hP']⟩
  have ha_ne : a ≠ 0 := by
    intro ha0
    have h0 : liftEdgeVec hnm a = 0 := (liftEdgeVec_eq_zero_iff hnm a).mpr ha0
    exact ne_zero_of_inducesFacet h h0
  refine inducesFacet_of_unique_partition_normal hvalid hne ha_ne ?_
  intro b β hb hsub
  let b' : CompleteEdge m → ℝ := liftEdgeVec hnm b
  have hb' : ValidInequality b' β :=
    (validInequality_liftEdgeVec_iff hnm b β).mpr hb
  have hconv' : Convex ℝ (InducedFace b' β) := by
    intro x hx y hy r s hr hs hrs
    refine ⟨convex_cliquePartitionPolytope m hx.1 hy.1 hr hs hrs, ?_⟩
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hx.2, hy.2]
    linear_combination β * hrs
  have hsub' : InducedFace (liftEdgeVec hnm a) α ⊆ InducedFace b' β := by
    rw [inducedFace_eq_convexHull_partitions h.1]
    refine convexHull_min ?_ hconv'
    rintro _ ⟨P, hP, rfl⟩
    change liftEdgeVec hnm a ⬝ᵥ partitionVec P = α at hP
    refine ⟨partitionVec_mem_cliquePartitionPolytope P, ?_⟩
    rw [liftEdgeVec_dotProduct_partitionVec] at hP ⊢
    exact hsub (restrictPartition hnm P) hP
  obtain ⟨c, hbc, _⟩ := eq_of_inducesFacet_subset h hb' hsub'
  refine ⟨c, ?_⟩
  ext e
  have he := congrFun hbc (liftEdge hnm e)
  simpa [b'] using he

/-- Exact characterization of zero lifting for $n = 2$: for $m \ge 2$ and a facet-inducing
inequality $a^\top x \le \alpha$ of $\mathrm{CP}_2$, its zero-lifting induces a facet of
$\mathrm{CP}_m$ if and only if $a_{\{0,1\}} < 0$ or $m = 2$. -/
theorem zeroLifting_two {m : ℕ} (hm : 2 ≤ m)
    {a : CompleteEdge 2 → ℝ} {α : ℝ} (ha : InducesFacet a α) :
    InducesFacet (liftEdgeVec hm a) α ↔
      a (edgePair 0 1 (by decide)) < 0 ∨ m = 2 := by
  let e₀₁ : CompleteEdge 2 := edgePair 0 1 (by decide)
  change InducesFacet (liftEdgeVec hm a) α ↔ a e₀₁ < 0 ∨ m = 2
  have ha0_ne : a e₀₁ ≠ 0 := by
    intro h0
    apply ne_zero_of_inducesFacet ha
    ext e
    rw [completeEdge_two_eq e]
    exact h0
  have hdot_two : ∀ P : Finpartition (Finset.univ : Finset (Fin 2)),
      a ⬝ᵥ partitionVec P = a e₀₁ * partitionVec P e₀₁ := by
    intro P
    simp only [dotProduct]
    rw [Finset.sum_eq_single e₀₁]
    · intro e _ he
      exact absurd (completeEdge_two_eq e) he
    · intro hmem
      exact absurd (Finset.mem_univ e₀₁) hmem
  have h0_le_α : 0 ≤ α := by
    have hbot := ha.1 (partitionVec (⊥ : Finpartition (Finset.univ : Finset (Fin 2))))
      (partitionVec_mem_cliquePartitionPolytope ⊥)
    simpa using hbot
  have ha0_le_α : a e₀₁ ≤ α := by
    have htop := ha.1 (partitionVec (⊤ : Finpartition (Finset.univ : Finset (Fin 2))))
      (partitionVec_mem_cliquePartitionPolytope ⊤)
    have htop_mem : (Finset.univ : Finset (Fin 2)) ∈
        (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts := by
      change (Finset.univ : Finset (Fin 2)) ∈ ({Finset.univ} : Finset (Finset (Fin 2)))
      exact Finset.mem_singleton.mpr rfl
    have hsame : inSamePart (⊤ : Finpartition (Finset.univ : Finset (Fin 2))) 0 1 :=
      ⟨Finset.univ, htop_mem, Finset.mem_univ 0, Finset.mem_univ 1⟩
    have h1 : partitionVec (⊤ : Finpartition (Finset.univ : Finset (Fin 2))) e₀₁ = 1 :=
      (partitionVec_edgePair_eq_one_iff _ 0 1 (by decide)).mpr hsame
    rw [hdot_two, h1, mul_one] at htop
    exact htop
  obtain ⟨P₀, hP₀⟩ := exists_partition_mem_inducedFace ha
  rw [hdot_two] at hP₀
  have hα_cases : (α = 0 ∧ a e₀₁ < 0) ∨ (α = a e₀₁ ∧ 0 < a e₀₁) := by
    rcases partitionVec_isBinaryVec P₀ e₀₁ with h0 | h1
    · rw [h0, mul_zero] at hP₀
      have hα0 : α = 0 := hP₀.symm
      rw [hα0] at ha0_le_α
      exact Or.inl ⟨hα0, lt_of_le_of_ne ha0_le_α ha0_ne⟩
    · rw [h1, mul_one] at hP₀
      have hαa : α = a e₀₁ := hP₀.symm
      rw [hαa] at h0_le_α
      exact Or.inr ⟨hαa, lt_of_le_of_ne h0_le_α ha0_ne.symm⟩
  constructor
  · intro h
    by_cases hm2 : m = 2
    · exact Or.inr hm2
    · refine Or.inl ?_
      by_contra ha_nonneg
      have ha_pos : 0 < a e₀₁ := lt_of_le_of_ne (not_lt.mp ha_nonneg) ha0_ne.symm
      have hα_eq : α = a e₀₁ := by
        rcases hα_cases with ⟨_, hlt⟩ | ⟨heq, _⟩
        · exact absurd ha_pos (not_lt.mpr hlt.le)
        · exact heq
      have h23 : 2 ≤ 3 := by omega
      have h3m : 3 ≤ m := by omega
      have htrans : liftEdgeVec hm a = liftEdgeVec h3m (liftEdgeVec h23 a) :=
        (liftEdgeVec_trans h23 h3m a).symm
      have h3 : InducesFacet (liftEdgeVec h23 a) α :=
        inducesFacet_of_liftEdgeVec h3m (htrans ▸ h)
      let c₀ : ℝ := a e₀₁
      have hc₀_pos : 0 < c₀ := ha_pos
      have ha_smul : a = c₀ • (fun _ : CompleteEdge 2 ↦ (1 : ℝ)) := by
        ext e
        rw [completeEdge_two_eq e]
        dsimp only [Pi.smul_apply, smul_eq_mul]
        rw [mul_one]
      have h3_scaled := h3.smul (inv_pos.mpr hc₀_pos)
      conv_lhs at h3_scaled => rw [ha_smul, liftEdgeVec_smul, smul_smul]
      rw [inv_mul_cancel₀ hc₀_pos.ne', one_smul, hα_eq] at h3_scaled
      change InducesFacet (liftEdgeVec h23 (fun _ : CompleteEdge 2 ↦ (1 : ℝ)))
        (c₀⁻¹ * c₀) at h3_scaled
      rw [inv_mul_cancel₀ hc₀_pos.ne'] at h3_scaled
      exact not_inducesFacet_liftEdgeVec_one_two_three h3_scaled
  · rintro (ha_neg | rfl)
    · have hα_eq : α = 0 := by
        rcases hα_cases with ⟨heq, _⟩ | ⟨_, hgt⟩
        · exact heq
        · exact absurd ha_neg (not_lt.mpr hgt.le)
      let c₀ : ℝ := -a e₀₁
      have hneg_pos : 0 < c₀ := neg_pos.mpr ha_neg
      have ha_smul : a = c₀ • (-Pi.single e₀₁ (1 : ℝ)) := by
        ext e
        rw [completeEdge_two_eq e]
        dsimp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        rw [Pi.single_eq_same, mul_neg_one]
        dsimp only [c₀]
        ring
      have h23 : 2 ≤ 3 := by omega
      let e₃ : CompleteEdge 3 := liftEdge h23 e₀₁
      have hsingle_eq : liftEdgeVec h23 (-Pi.single e₀₁ (1 : ℝ)) = -Pi.single e₃ (1 : ℝ) := by
        ext e
        by_cases he : e = e₃
        · subst he
          simp [e₃]
        · have hnot : e ∉ Set.range (liftEdge h23) := by
            rintro ⟨e', rfl⟩
            exact he (congrArg (liftEdge h23) (completeEdge_two_eq e'))
          rw [liftEdgeVec_of_not_mem_range h23 _ hnot, Pi.neg_apply,
            Pi.single_eq_of_ne he, neg_zero]
      have h3 : InducesFacet (liftEdgeVec h23 (-Pi.single e₀₁ (1 : ℝ))) 0 := by
        rw [hsingle_eq]
        exact inducesFacet_neg_single_three e₃
      have hm_single : InducesFacet (liftEdgeVec hm (-Pi.single e₀₁ (1 : ℝ))) 0 := by
        by_cases hm2 : m = 2
        · subst hm2
          have h2 : InducesFacet (-Pi.single e₀₁ (1 : ℝ)) 0 :=
            inducesFacet_of_liftEdgeVec h23 h3
          simpa using h2
        · have h3m : 3 ≤ m := by omega
          rw [← liftEdgeVec_trans h23 h3m (-Pi.single e₀₁ (1 : ℝ))]
          exact zeroLifting (le_refl 3) h3m h3
      have h_scaled := hm_single.smul hneg_pos
      rw [← liftEdgeVec_smul, ← ha_smul, mul_zero, ← hα_eq] at h_scaled
      exact h_scaled
    · simpa using ha

end ZeroLifting

end Papers.arxiv_2411_03407
