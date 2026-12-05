module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brigt Håvardstun, Jan Kratochvíl, Joakim
   Sunde, Jan Arne Telle, "On a Combinatorial Problem Arising in Machine Teaching",
   arXiv:2402.04907, https://arxiv.org/abs/2402.04907. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04907.Basic

/-!
# Recurrences for $h_q(n, k)$ and $m_q(n, k)$ and Reduction to the Sufficient Condition

This module formalizes Section 3 of *On a Combinatorial Problem Arising in Machine Teaching*
(`arXiv:2402.04907`), establishing the recurrence relations for `canonicalProjSum` and
`minProjUniqueRowSum` and proving that the minimization identity of the sufficient condition implies
the main theorem `minProjUniqueRowSum q n k = canonicalProjSum q n k`.

## Main declarations

* `Papers.arxiv_2402_04907.canonicalProjSum_succ_of_le`:
  $h_q(m + 1, r) = h_q(m, r) + h_{q - 1}(m, r)$ for $1 \le q$ and $r \le 2^m$.
* `Papers.arxiv_2402_04907.canonicalProjSum_recurrence_three`: three-term expansion
  $h_q(m + 1, k) = h_q(m, \lceil k / 2 \rceil) + h_{q - 1}(m, \lceil k / 2 \rceil) +
  h_{q - 1}(m, \lfloor k / 2 \rfloor)$.
* `Papers.arxiv_2402_04907.canonicalProjSum_recurrence`: recurrence
  $h_q(n, k) = h_q(n, \lceil k / 2 \rceil) + h_{q - 1}(n - 1, \lfloor k / 2 \rfloor)$ for $k \ge 2$.
* `Papers.arxiv_2402_04907.Icc_ceil_half_sub_one_nonempty`:
  nonemptiness of `[⌈k / 2⌉, k - 1]` when `k ≥ 2`.
* `Papers.arxiv_2402_04907.minProjUniqueRowSum_ge_exists_add` and
  `Papers.arxiv_2402_04907.minProjUniqueRowSum_ge_min_add`: lower-bound recurrence
  $m_q(n, k) \ge \min_{\lceil k / 2 \rceil \le x \le k - 1} (m_q(n, x) + m_{q - 1}(n - 1, k - x))$
  for $k \ge 2$.
* `Papers.arxiv_2402_04907.main_of_sufficient_condition`: strong induction showing that the
  sufficient condition implies $m_q(n, k) = h_q(n, k)$ for all $1 \le q \le n$ and
  $1 \le k \le 2^n$.

## Source correspondence

* `main.tex`:
  * `\label{h_reccurence}`: `canonicalProjSum_recurrence_three`, `canonicalProjSum_recurrence`
    (with `k = 1` already in `Basic.lean` as `canonicalProjSum_one`).
  * `\label{m_reccurence}`: `minProjUniqueRowSum_ge_exists_add`, `minProjUniqueRowSum_ge_min_add`
    (stating `2 ≤ k` explicitly so the minimization interval `[⌈k / 2⌉, k - 1]` is nonempty).
  * `\label{equivalent}`: `main_of_sufficient_condition`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_04907

section ColumnOperations

/-- Deleting a coordinate via `c.succAbove` as a `Finset` embedding. -/
private def succAboveEmb {m : ℕ} (c : Fin (m + 1)) : Fin m ↪ Fin (m + 1) :=
  ⟨c.succAbove, Fin.succAbove_right_injective⟩

@[simp]
private lemma succAboveEmb_apply {m : ℕ} (c : Fin (m + 1)) (j : Fin m) :
    succAboveEmb c j = c.succAbove j := rfl

private lemma notMem_map_succAboveEmb {m : ℕ} (c : Fin (m + 1)) (Q' : Finset (Fin m)) :
    c ∉ Q'.map (succAboveEmb c) := by
  simp only [Finset.mem_map, succAboveEmb_apply, not_exists, not_and]
  intro j _
  exact Fin.succAbove_ne c j

private lemma map_succAboveEmb_filter {m : ℕ} (c : Fin (m + 1)) (Q : Finset (Fin (m + 1))) :
    (Finset.univ.filter (fun j : Fin m ↦ c.succAbove j ∈ Q)).map (succAboveEmb c) =
      Q.erase c := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, succAboveEmb_apply,
    Finset.mem_erase]
  rcases Fin.eq_self_or_eq_succAbove c x with rfl | ⟨j, rfl⟩
  · simp [Fin.succAbove_ne]
  · constructor
    · rintro ⟨j', hj', heq⟩
      obtain rfl := Fin.succAbove_right_injective heq
      exact ⟨Fin.succAbove_ne c j', hj'⟩
    · rintro ⟨_, hj⟩
      exact ⟨j, hj, rfl⟩

private lemma sum_powersetCard_split_coord {m q : ℕ} (hq : 1 ≤ q) (c : Fin (m + 1))
    (f : Finset (Fin (m + 1)) → ℕ) :
    ∑ Q ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard q, f Q =
      (∑ Q' ∈ (Finset.univ : Finset (Fin m)).powersetCard q, f (Q'.map (succAboveEmb c))) +
        (∑ Q' ∈ (Finset.univ : Finset (Fin m)).powersetCard (q - 1),
          f (insert c (Q'.map (succAboveEmb c)))) := by
  classical
  rw [← Finset.sum_filter_not_add_sum_filter
    ((Finset.univ : Finset (Fin (m + 1))).powersetCard q) (fun Q ↦ c ∈ Q)]
  congr 1
  · refine (Finset.sum_bij (fun Q' _ ↦ Q'.map (succAboveEmb c)) ?_ ?_ ?_ ?_).symm
    · intro Q' hQ'
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      rw [Finset.mem_powersetCard] at hQ'
      exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hQ'.2]⟩,
        notMem_map_succAboveEmb c Q'⟩
    · intro Q₁ _ Q₂ _ h
      exact Finset.map_injective (succAboveEmb c) h
    · intro Q hQ
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hQ
      let Q' := Finset.univ.filter (fun j : Fin m ↦ c.succAbove j ∈ Q)
      have hmap : Q'.map (succAboveEmb c) = Q := by
        rw [map_succAboveEmb_filter, Finset.erase_eq_of_notMem hQ.2]
      refine ⟨Q', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hmap⟩
      have hcard : (Q'.map (succAboveEmb c)).card = Q'.card := Finset.card_map _
      rw [hmap, hQ.1.2] at hcard
      exact hcard.symm
    · intro Q' _
      rfl
  · refine (Finset.sum_bij (fun Q' _ ↦ insert c (Q'.map (succAboveEmb c))) ?_ ?_ ?_ ?_).symm
    · intro Q' hQ'
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      rw [Finset.mem_powersetCard] at hQ'
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self c _⟩
      rw [Finset.card_insert_of_notMem (notMem_map_succAboveEmb c Q'), Finset.card_map, hQ'.2]
      omega
    · intro Q₁ _ Q₂ _ h
      have herase := congrArg (fun s ↦ s.erase c) h
      simp only [Finset.erase_insert (notMem_map_succAboveEmb c _)] at herase
      exact Finset.map_injective (succAboveEmb c) herase
    · intro Q hQ
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hQ
      let Q' := Finset.univ.filter (fun j : Fin m ↦ c.succAbove j ∈ Q)
      have hmap : Q'.map (succAboveEmb c) = Q.erase c := map_succAboveEmb_filter c Q
      have hins : insert c (Q'.map (succAboveEmb c)) = Q := by
        rw [hmap, Finset.insert_erase hQ.2]
      refine ⟨Q', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hins⟩
      have hcard : (Q'.map (succAboveEmb c)).card = (Q.erase c).card := by rw [hmap]
      rw [Finset.card_map, Finset.card_erase_of_mem hQ.2, hQ.1.2] at hcard
      exact hcard
    · intro Q' _
      rfl

private lemma uniqueRowCount_colSubmatrix_map_succAbove {r m : ℕ}
    (M : Matrix (Fin r) (Fin (m + 1)) Bool) (c : Fin (m + 1)) (Q' : Finset (Fin m)) :
    uniqueRowCount (colSubmatrix M (Q'.map (succAboveEmb c))) =
      uniqueRowCount (colSubmatrix (fun i (j : Fin m) ↦ M i (c.succAbove j)) Q') := by
  let f : Q' → ↥(Q'.map (succAboveEmb c)) :=
    fun j ↦ ⟨c.succAbove j.1, Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro j₁ j₂ h
      exact Subtype.ext (Fin.succAbove_right_injective (congrArg Subtype.val h))
    · rintro ⟨x, hx⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨⟨j, hj⟩, rfl⟩
  let e : Q' ≃ ↥(Q'.map (succAboveEmb c)) := Equiv.ofBijective f hbij
  have hsub : (colSubmatrix M (Q'.map (succAboveEmb c))).submatrix id e =
      colSubmatrix (fun i (j : Fin m) ↦ M i (c.succAbove j)) Q' := by
    ext i j
    rfl
  rw [← hsub, uniqueRowCount_submatrix_col_equiv]

private lemma uniqueRowCount_colSubmatrix_insert_const_col {r m : ℕ}
    (M : Matrix (Fin r) (Fin (m + 1)) Bool) (c : Fin (m + 1)) (b : Bool)
    (hc : ∀ i : Fin r, M i c = b) (Q' : Finset (Fin m)) :
    uniqueRowCount (colSubmatrix M (insert c (Q'.map (succAboveEmb c)))) =
      uniqueRowCount (colSubmatrix (fun i (j : Fin m) ↦ M i (c.succAbove j)) Q') := by
  let Q := insert c (Q'.map (succAboveEmb c))
  let M' : Matrix (Fin r) (Fin m) Bool := fun i j ↦ M i (c.succAbove j)
  let ψ : (Q → Bool) → (Q' → Bool) :=
    fun s j ↦ s ⟨c.succAbove j.1,
      Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩)⟩
  have hinj : Set.InjOn ψ (Set.range (fun i : Fin r ↦ colSubmatrix M Q i)) := by
    rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ h
    ext ⟨x, hx⟩
    dsimp only [Q] at hx
    simp only [Finset.mem_insert, Finset.mem_map, succAboveEmb_apply] at hx
    rcases hx with hxc | ⟨j, hj, rfl⟩
    · change M i₁ x = M i₂ x
      rw [hxc, hc i₁, hc i₂]
    · exact congr_fun h ⟨j, hj⟩
  have himg : ψ '' Set.range (fun i : Fin r ↦ colSubmatrix M Q i) =
      Set.range (fun i : Fin r ↦ colSubmatrix M' Q' i) := by
    ext s
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨colSubmatrix M Q i, ⟨i, rfl⟩, rfl⟩
  rw [uniqueRowCount_def, uniqueRowCount_def, ← himg, hinj.ncard_image]

/-- When column `c` of a matrix `M` is constant, removing column `c` decomposes `projUniqueRowSum`
into the sum of the `q`- and `(q - 1)`-projection sums of the remaining columns. -/
theorem projUniqueRowSum_eq_add_of_const_col {r m q : ℕ} (hq : 1 ≤ q)
    (M : Matrix (Fin r) (Fin (m + 1)) Bool) (c : Fin (m + 1)) (b : Bool)
    (hc : ∀ i : Fin r, M i c = b) :
    projUniqueRowSum q M =
      projUniqueRowSum q (fun i (j : Fin m) ↦ M i (c.succAbove j)) +
        projUniqueRowSum (q - 1) (fun i (j : Fin m) ↦ M i (c.succAbove j)) := by
  let M' : Matrix (Fin r) (Fin m) Bool := fun i j ↦ M i (c.succAbove j)
  change projUniqueRowSum q M = projUniqueRowSum q M' + projUniqueRowSum (q - 1) M'
  rw [projUniqueRowSum_def, projUniqueRowSum_def, projUniqueRowSum_def,
    sum_powersetCard_split_coord hq c]
  congr 1
  · refine Finset.sum_congr rfl fun Q' _ ↦ ?_
    exact uniqueRowCount_colSubmatrix_map_succAbove M c Q'
  · refine Finset.sum_congr rfl fun Q' _ ↦ ?_
    exact uniqueRowCount_colSubmatrix_insert_const_col M c b hc Q'

private lemma uniqueRowCount_colSubmatrix_insert_last {k y z m : ℕ}
    (A : Matrix (Fin k) (Fin (m + 1)) Bool)
    (T : Matrix (Fin y) (Fin m) Bool)
    (B : Matrix (Fin z) (Fin m) Bool)
    (h0 : Set.range (fun i : Fin y ↦ Fin.snoc (T i) false) =
      {r ∈ Set.range (fun i : Fin k ↦ A i) | r (Fin.last m) = false})
    (h1 : Set.range (fun i : Fin z ↦ Fin.snoc (B i) true) =
      {r ∈ Set.range (fun i : Fin k ↦ A i) | r (Fin.last m) = true})
    (Q' : Finset (Fin m)) :
    uniqueRowCount (colSubmatrix A (insert (Fin.last m) (Q'.map (succAboveEmb (Fin.last m))))) =
      uniqueRowCount (colSubmatrix T Q') + uniqueRowCount (colSubmatrix B Q') := by
  let Q := insert (Fin.last m) (Q'.map (succAboveEmb (Fin.last m)))
  let res : (Fin (m + 1) → Bool) → (Q → Bool) := fun r j ↦ r j.1
  let R₀ : Set (Q → Bool) := res '' {r ∈ Set.range (fun i : Fin k ↦ A i) | r (Fin.last m) = false}
  let R₁ : Set (Q → Bool) := res '' {r ∈ Set.range (fun i : Fin k ↦ A i) | r (Fin.last m) = true}
  have hrange : Set.range (fun i : Fin k ↦ colSubmatrix A Q i) = R₀ ∪ R₁ := by
    ext s
    simp only [Set.mem_range, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, R₀, R₁]
    constructor
    · rintro ⟨i, rfl⟩
      cases hlast : A i (Fin.last m)
      · exact Or.inl ⟨A i, ⟨⟨i, rfl⟩, hlast⟩, rfl⟩
      · exact Or.inr ⟨A i, ⟨⟨i, rfl⟩, hlast⟩, rfl⟩
    · rintro (⟨_, ⟨⟨i, rfl⟩, _⟩, rfl⟩ | ⟨_, ⟨⟨i, rfl⟩, _⟩, rfl⟩)
      · exact ⟨i, rfl⟩
      · exact ⟨i, rfl⟩
  have hdisj : Disjoint R₀ R₁ := by
    rw [Set.disjoint_left]
    rintro s ⟨r₀, ⟨_, hr₀⟩, rfl⟩ ⟨r₁, ⟨_, hr₁⟩, hs⟩
    have hmem : Fin.last m ∈ Q := Finset.mem_insert_self _ _
    have hval := congr_fun hs ⟨Fin.last m, hmem⟩
    change r₁ (Fin.last m) = r₀ (Fin.last m) at hval
    rw [hr₀, hr₁] at hval
    simp at hval
  let Tstar : Matrix (Fin y) (Fin (m + 1)) Bool := fun i ↦ Fin.snoc (T i) false
  let Bstar : Matrix (Fin z) (Fin (m + 1)) Bool := fun i ↦ Fin.snoc (B i) true
  have hR₀_eq : R₀ = Set.range (fun i : Fin y ↦ colSubmatrix Tstar Q i) := by
    dsimp only [R₀]
    rw [← h0]
    ext s
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.snoc (T i) false, ⟨i, rfl⟩, rfl⟩
  have hR₁_eq : R₁ = Set.range (fun i : Fin z ↦ colSubmatrix Bstar Q i) := by
    dsimp only [R₁]
    rw [← h1]
    ext s
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.snoc (B i) true, ⟨i, rfl⟩, rfl⟩
  have hc₀ : ∀ i : Fin y, Tstar i (Fin.last m) = false :=
    fun i ↦ Fin.snoc_last (α := fun _ ↦ Bool) false (T i)
  have hc₁ : ∀ i : Fin z, Bstar i (Fin.last m) = true :=
    fun i ↦ Fin.snoc_last (α := fun _ ↦ Bool) true (B i)
  have hT_sub : (fun i (j : Fin m) ↦ Tstar i ((Fin.last m).succAbove j)) = T := by
    ext i j
    simp [Tstar, Fin.succAbove_last]
  have hB_sub : (fun i (j : Fin m) ↦ Bstar i ((Fin.last m).succAbove j)) = B := by
    ext i j
    simp [Bstar, Fin.succAbove_last]
  have hn0 : R₀.ncard = uniqueRowCount (colSubmatrix T Q') := by
    rw [hR₀_eq, ← uniqueRowCount_def,
      uniqueRowCount_colSubmatrix_insert_const_col Tstar (Fin.last m) false hc₀ Q', hT_sub]
  have hn1 : R₁.ncard = uniqueRowCount (colSubmatrix B Q') := by
    rw [hR₁_eq, ← uniqueRowCount_def,
      uniqueRowCount_colSubmatrix_insert_const_col Bstar (Fin.last m) true hc₁ Q', hB_sub]
  rw [uniqueRowCount_def, hrange, Set.ncard_union_eq hdisj R₀.toFinite R₁.toFinite, hn0, hn1]

private lemma uniqueRowCount_colSubmatrix_map_last_le {k y m : ℕ}
    (A : Matrix (Fin k) (Fin (m + 1)) Bool)
    (T : Matrix (Fin y) (Fin m) Bool)
    (h0 : Set.range (fun i : Fin y ↦ Fin.snoc (T i) false) ⊆
      Set.range (fun i : Fin k ↦ A i))
    (Q' : Finset (Fin m)) :
    uniqueRowCount (colSubmatrix T Q') ≤
      uniqueRowCount (colSubmatrix A (Q'.map (succAboveEmb (Fin.last m)))) := by
  rw [uniqueRowCount_colSubmatrix_map_succAbove A (Fin.last m) Q']
  rw [uniqueRowCount_def, uniqueRowCount_def]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨i, rfl⟩
  have hmem : Fin.snoc (T i) false ∈ Set.range (fun i' : Fin k ↦ A i') := h0 ⟨i, rfl⟩
  obtain ⟨i', hi'⟩ := hmem
  refine ⟨i', ?_⟩
  ext j
  change A i' ((Fin.last m).succAbove j.1) = T i j.1
  rw [Fin.succAbove_last]
  have hj := congr_fun hi' j.1.castSucc
  dsimp only at hj
  rw [Fin.snoc_castSucc] at hj
  exact hj

private lemma distinctRowMatrices_submatrix_col_equiv {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) Bool} (hM : M ∈ distinctRowMatrices n k)
    (σ : Equiv.Perm (Fin n)) :
    M.submatrix id σ ∈ distinctRowMatrices n k := by
  intro i₁ i₂ h
  apply hM
  ext j
  have hj := congr_fun h (σ.symm j)
  simpa using hj

private def flipCol {k n : ℕ} (M : Matrix (Fin k) (Fin n) Bool) (c : Fin n) :
    Matrix (Fin k) (Fin n) Bool :=
  fun i j ↦ if j = c then !(M i j) else M i j

private lemma flipCol_mem_distinctRowMatrices {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) Bool} (hM : M ∈ distinctRowMatrices n k) (c : Fin n) :
    flipCol M c ∈ distinctRowMatrices n k := by
  intro i₁ i₂ h
  apply hM
  ext j
  have hj := congr_fun h j
  dsimp [flipCol] at hj
  split_ifs at hj with hc
  · exact Bool.not_inj hj
  · exact hj

private lemma projUniqueRowSum_flipCol {k n : ℕ} (q : ℕ)
    (M : Matrix (Fin k) (Fin n) Bool) (c : Fin n) :
    projUniqueRowSum q (flipCol M c) = projUniqueRowSum q M := by
  rw [projUniqueRowSum_def, projUniqueRowSum_def]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  let g : (Q → Bool) → (Q → Bool) := fun r j ↦ if j.1 = c then !(r j) else r j
  have hinj : Function.Injective g := by
    intro r₁ r₂ h
    ext j
    have hj := congr_fun h j
    dsimp [g] at hj
    split_ifs at hj
    · exact Bool.not_inj hj
    · exact hj
  have himg : Set.range (fun i : Fin k ↦ colSubmatrix (flipCol M c) Q i) =
      g '' Set.range (fun i : Fin k ↦ colSubmatrix M Q i) := by
    ext s
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨colSubmatrix M Q i, ⟨i, rfl⟩, ?_⟩
      ext j
      rfl
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      ext j
      rfl
  rw [uniqueRowCount_def, uniqueRowCount_def, himg, Set.ncard_image_of_injective _ hinj]

end ColumnOperations

section CanonicalRecurrence

private lemma bigBinVec_succ_zero_of_lt {m x : ℕ} (hx : x < 2 ^ m) :
    bigBinVec (m + 1) x 0 = false := by
  rw [bigBinVec_apply]
  simp only [Fin.val_zero, Nat.add_sub_cancel, tsub_zero]
  cases hbit : x.testBit m with
  | false => rfl
  | true => exact absurd (Nat.ge_two_pow_of_testBit hbit) (by omega)

private lemma bigBinVec_succ_succ {m x : ℕ} (j : Fin m) :
    bigBinVec (m + 1) x j.succ = bigBinVec m x j := by
  simp only [bigBinVec_apply, Fin.val_succ]
  congr 1
  omega

/-- Adding a leading zero column to $H_{m, r}$ when $r \le 2^m$ splits the canonical projection sum
as $h_q(m + 1, r) = h_q(m, r) + h_{q - 1}(m, r)$. -/
theorem canonicalProjSum_succ_of_le {q m r : ℕ} (hq : 1 ≤ q) (hr : r ≤ 2 ^ m) :
    canonicalProjSum q (m + 1) r = canonicalProjSum q m r + canonicalProjSum (q - 1) m r := by
  let M₀ : Matrix (Fin r) (Fin (m + 1)) Bool :=
    fun i j ↦ Fin.cases (motive := fun _ ↦ Bool) false (canonicalMatrix m r i) j
  have hrange : Set.range (fun i : Fin r ↦ M₀ i) =
      Set.range (fun i : Fin r ↦ canonicalMatrix (m + 1) r i) := by
    have hr' : r ≤ 2 ^ (m + 1) := hr.trans (by rw [pow_succ']; omega)
    rw [range_canonicalMatrix_eq_image_bigBinVec r (m + 1) hr']
    ext s
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : canonicalMatrix m r i ∈ bigBinVec m '' {x : ℕ | x < r} := by
        rw [← range_canonicalMatrix_eq_image_bigBinVec r m hr]
        exact ⟨i, rfl⟩
      obtain ⟨x, hx, hrow⟩ := hi
      refine ⟨x, hx, ?_⟩
      ext j
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simpa [M₀] using (bigBinVec_succ_zero_of_lt (lt_of_lt_of_le hx hr)).symm
      · simp only [M₀, Fin.cases_succ, bigBinVec_succ_succ]
        exact congr_fun hrow j'
    · rintro ⟨x, hx, rfl⟩
      have hx_mem : bigBinVec m x ∈ Set.range (fun i : Fin r ↦ canonicalMatrix m r i) := by
        rw [range_canonicalMatrix_eq_image_bigBinVec r m hr]
        exact ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := hx_mem
      refine ⟨i, ?_⟩
      ext j
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simpa [M₀] using bigBinVec_succ_zero_of_lt (lt_of_lt_of_le hx hr)
      · simp only [M₀, Fin.cases_succ, bigBinVec_succ_succ]
        exact congr_fun hi j'
  rw [canonicalProjSum_def, ← projUniqueRowSum_eq_of_row_range_eq q hrange]
  have hc : ∀ i : Fin r, M₀ i 0 = false := fun _ ↦ rfl
  rw [projUniqueRowSum_eq_add_of_const_col hq M₀ 0 false hc]
  have hsub : (fun i (j : Fin m) ↦ M₀ i ((0 : Fin (m + 1)).succAbove j)) =
      canonicalMatrix m r := by
    ext i j
    simp [M₀]
  rw [hsub, canonicalProjSum_def, canonicalProjSum_def]

/-- Three-term expansion of `canonicalProjSum q (m + 1) k` for `1 ≤ q` and `2 ≤ k ≤ 2 ^ (m + 1)`.
-/
theorem canonicalProjSum_recurrence_three {q m k : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k)
    (hk_le : k ≤ 2 ^ (m + 1)) :
    canonicalProjSum q (m + 1) k =
      canonicalProjSum q m ((k + 1) / 2) +
        canonicalProjSum (q - 1) m ((k + 1) / 2) +
          canonicalProjSum (q - 1) m (k / 2) := by
  let A := canonicalMatrix (m + 1) k
  let T := canonicalMatrix m ((k + 1) / 2)
  let B := canonicalMatrix m (k / 2)
  have hA_top : ∀ (i : Fin k) (hi : i.1 < (k + 1) / 2),
      A i = Fin.snoc (T ⟨i.1, hi⟩) false := by
    intro i hi
    ext j
    dsimp [A, T]
    rw [canonicalMatrix_succ_of_gt_one hk]
    dsimp only
    simp only [hi, ↓reduceDIte]
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro j'
      simp [j'.isLt]
  have hA_bot : ∀ (i : Fin k) (hi : ¬ i.1 < (k + 1) / 2),
      A i = Fin.snoc (B ⟨i.1 - (k + 1) / 2, by omega⟩) true := by
    intro i hi
    ext j
    dsimp [A, B]
    rw [canonicalMatrix_succ_of_gt_one hk]
    dsimp only
    simp only [hi, ↓reduceDIte]
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro j'
      simp [j'.isLt]
  have h0 : Set.range (fun i : Fin ((k + 1) / 2) ↦ Fin.snoc (T i) false) =
      {r ∈ Set.range (fun i : Fin k ↦ A i) | r (Fin.last m) = false} := by
    ext r
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      have hle : (k + 1) / 2 ≤ k := by omega
      refine ⟨⟨⟨i, lt_of_lt_of_le hi hle⟩, ?_⟩, Fin.snoc_last (α := fun _ ↦ Bool) false _⟩
      exact hA_top ⟨i, lt_of_lt_of_le hi hle⟩ hi
    · rintro ⟨⟨i, rfl⟩, hlast⟩
      by_cases hi : i.1 < (k + 1) / 2
      · exact ⟨⟨i.1, hi⟩, (hA_top i hi).symm⟩
      · have hbot := congr_fun (hA_bot i hi) (Fin.last m)
        rw [Fin.snoc_last] at hbot
        rw [hbot] at hlast
        simp at hlast
  have h1 : Set.range (fun i : Fin (k / 2) ↦ Fin.snoc (B i) true) =
      {r ∈ Set.range (fun i : Fin k ↦ A i) | r (Fin.last m) = true} := by
    ext r
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      have hsum : (k + 1) / 2 + i < k := by omega
      have hnot : ¬ ((k + 1) / 2 + i < (k + 1) / 2) := by omega
      refine ⟨⟨⟨(k + 1) / 2 + i, hsum⟩, ?_⟩, Fin.snoc_last (α := fun _ ↦ Bool) true _⟩
      have hsub : (⟨(k + 1) / 2 + i - (k + 1) / 2, by omega⟩ : Fin (k / 2)) = ⟨i, hi⟩ :=
        Fin.ext (Nat.add_sub_cancel_left _ _)
      rw [hA_bot ⟨(k + 1) / 2 + i, hsum⟩ hnot, hsub]
    · rintro ⟨⟨i, rfl⟩, hlast⟩
      by_cases hi : i.1 < (k + 1) / 2
      · have htop := congr_fun (hA_top i hi) (Fin.last m)
        rw [Fin.snoc_last] at htop
        rw [htop] at hlast
        simp at hlast
      · exact ⟨⟨i.1 - (k + 1) / 2, by omega⟩, (hA_bot i hi).symm⟩
  have hceil_le : (k + 1) / 2 ≤ 2 ^ m := by rw [pow_succ'] at hk_le; omega
  have hfloor_le : k / 2 ≤ 2 ^ m := by rw [pow_succ'] at hk_le; omega
  have hB_sub_T : Set.range (fun i : Fin (k / 2) ↦ B i) ⊆
      Set.range (fun i : Fin ((k + 1) / 2) ↦ T i) := by
    dsimp [B, T]
    rw [range_canonicalMatrix_eq_image_bigBinVec (k / 2) m hfloor_le,
      range_canonicalMatrix_eq_image_bigBinVec ((k + 1) / 2) m hceil_le]
    rintro _ ⟨x, hx, rfl⟩
    change x < k / 2 at hx
    exact ⟨x, show x < (k + 1) / 2 by omega, rfl⟩
  rw [canonicalProjSum_def, projUniqueRowSum_def,
    sum_powersetCard_split_coord hq (Fin.last m)]
  rw [add_assoc]
  congr 1
  · rw [canonicalProjSum_def, projUniqueRowSum_def]
    refine Finset.sum_congr rfl fun Q' _ ↦ ?_
    rw [uniqueRowCount_colSubmatrix_map_succAbove A (Fin.last m) Q']
    refine uniqueRowCount_eq_of_range_eq ?_
    ext s
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i.1 < (k + 1) / 2
      · refine ⟨⟨i.1, hi⟩, ?_⟩
        ext j
        have hj := congr_fun (hA_top i hi) ((Fin.last m).succAbove j)
        rw [Fin.succAbove_last, Fin.snoc_castSucc] at hj
        change T ⟨i.1, hi⟩ j.1 = A i ((Fin.last m).succAbove j)
        rw [Fin.succAbove_last, hj]
      · have hb : B ⟨i.1 - (k + 1) / 2, by omega⟩ ∈
            Set.range (fun i' : Fin ((k + 1) / 2) ↦ T i') := hB_sub_T ⟨_, rfl⟩
        obtain ⟨i', hi'⟩ := hb
        refine ⟨i', ?_⟩
        ext j
        have hj := congr_fun (hA_bot i hi) ((Fin.last m).succAbove j)
        rw [Fin.succAbove_last, Fin.snoc_castSucc] at hj
        have hi'j := congr_fun hi' j.1
        dsimp only at hi'j
        change T i' j.1 = A i ((Fin.last m).succAbove j)
        rw [Fin.succAbove_last, hj, hi'j]
    · rintro ⟨⟨i, hi⟩, rfl⟩
      have hle : (k + 1) / 2 ≤ k := by omega
      refine ⟨⟨i, lt_of_lt_of_le hi hle⟩, ?_⟩
      ext j
      have hj := congr_fun (hA_top ⟨i, lt_of_lt_of_le hi hle⟩ hi) ((Fin.last m).succAbove j)
      rw [Fin.succAbove_last, Fin.snoc_castSucc] at hj
      change A ⟨i, lt_of_lt_of_le hi hle⟩ ((Fin.last m).succAbove j) = T ⟨i, hi⟩ j.1
      rw [Fin.succAbove_last, hj]
  · rw [canonicalProjSum_def, canonicalProjSum_def, projUniqueRowSum_def, projUniqueRowSum_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Q' _ ↦ ?_
    exact uniqueRowCount_colSubmatrix_insert_last A T B h0 h1 Q'

/-- Recurrence relation for the canonical projection sum `canonicalProjSum q n k` when `1 ≤ q`,
`2 ≤ k`, and `k ≤ 2 ^ n`. -/
theorem canonicalProjSum_recurrence {q n k : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k)
    (hk_le : k ≤ 2 ^ n) :
    canonicalProjSum q n k =
      canonicalProjSum q n ((k + 1) / 2) + canonicalProjSum (q - 1) (n - 1) (k / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero ?_
    rintro rfl
    simp at hk_le
    omega
  have hceil : (k + 1) / 2 ≤ 2 ^ m := by
    rw [pow_succ'] at hk_le
    omega
  rw [canonicalProjSum_recurrence_three hq hk hk_le, ← canonicalProjSum_succ_of_le hq hceil,
    Nat.add_sub_cancel]

end CanonicalRecurrence

section MinProjRecurrence

/-- When `2 ≤ k`, the closed integer interval `[⌈k / 2⌉, k - 1]` is nonempty. -/
theorem Icc_ceil_half_sub_one_nonempty {k : ℕ} (hk : 2 ≤ k) :
    (Finset.Icc ((k + 1) / 2) (k - 1)).Nonempty :=
  ⟨(k + 1) / 2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩

/-- Existential form of the lower-bound recurrence for `minProjUniqueRowSum`: for `1 ≤ q`,
`2 ≤ k`, and `k ≤ 2 ^ n`, some split `x ∈ [⌈k / 2⌉, k - 1]` satisfies
`m_q(n, x) + m_{q - 1}(n - 1, k - x) ≤ m_q(n, k)`. -/
theorem minProjUniqueRowSum_ge_exists_add {q n k : ℕ} (hq : 1 ≤ q)
    (hk : 2 ≤ k) (hk_le : k ≤ 2 ^ n) :
    ∃ x ∈ Finset.Icc ((k + 1) / 2) (k - 1),
      minProjUniqueRowSum q n x + minProjUniqueRowSum (q - 1) (n - 1) (k - x) ≤
        minProjUniqueRowSum q n k := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero ?_
    rintro rfl
    simp at hk_le
    omega
  obtain ⟨A, hA_mem, hA_eq⟩ := exists_eq_minProjUniqueRowSum (q := q) hk_le
  have h01_ne : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hrow_ne : A ⟨0, by omega⟩ ≠ A ⟨1, by omega⟩ := fun h ↦ h01_ne (hA_mem h)
  have hc₀ : ∃ c₀ : Fin (m + 1), A ⟨0, by omega⟩ c₀ ≠ A ⟨1, by omega⟩ c₀ := by
    by_contra hall
    push Not at hall
    exact hrow_ne (funext hall)
  obtain ⟨c₀, hc₀⟩ := hc₀
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap c₀ (Fin.last m)
  let A' : Matrix (Fin k) (Fin (m + 1)) Bool := A.submatrix id σ
  have hA'_mem : A' ∈ distinctRowMatrices (m + 1) k :=
    distinctRowMatrices_submatrix_col_equiv hA_mem σ
  have hA'_sum : projUniqueRowSum q A' = projUniqueRowSum q A :=
    projUniqueRowSum_submatrix_col_equiv q A σ
  have hlast_ne : A' ⟨0, by omega⟩ (Fin.last m) ≠ A' ⟨1, by omega⟩ (Fin.last m) := by
    simpa [A', σ] using hc₀
  let S₀' : Finset (Fin k) := Finset.univ.filter (fun i ↦ A' i (Fin.last m) = false)
  let S₁' : Finset (Fin k) := Finset.univ.filter (fun i ↦ A' i (Fin.last m) = true)
  let A'' : Matrix (Fin k) (Fin (m + 1)) Bool :=
    if S₀'.card < S₁'.card then flipCol A' (Fin.last m) else A'
  have hA''_mem : A'' ∈ distinctRowMatrices (m + 1) k := by
    dsimp [A'']
    split_ifs
    · exact flipCol_mem_distinctRowMatrices hA'_mem (Fin.last m)
    · exact hA'_mem
  have hA''_sum : projUniqueRowSum q A'' = minProjUniqueRowSum q (m + 1) k := by
    rw [← hA_eq, ← hA'_sum]
    dsimp [A'']
    split_ifs
    · exact projUniqueRowSum_flipCol q A' (Fin.last m)
    · rfl
  let S₀ : Finset (Fin k) := Finset.univ.filter (fun i ↦ A'' i (Fin.last m) = false)
  let S₁ : Finset (Fin k) := Finset.univ.filter (fun i ↦ A'' i (Fin.last m) = true)
  have hpart_disj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro i hi₀ hi₁
    simp only [Finset.mem_filter, S₀, S₁] at hi₀ hi₁
    rw [hi₀.2] at hi₁
    simp at hi₁
  have hpart_union : S₀ ∪ S₁ = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S₀, S₁]
    cases A'' i (Fin.last m) <;> simp
  have hcard_sum : S₀.card + S₁.card = k := by
    rw [← Finset.card_union_of_disjoint hpart_disj, hpart_union, Finset.card_fin]
  have hA''_ne : A'' ⟨0, by omega⟩ (Fin.last m) ≠ A'' ⟨1, by omega⟩ (Fin.last m) := by
    dsimp [A'']
    split_ifs
    · simp only [flipCol, ↓reduceIte]
      intro h
      exact hlast_ne (Bool.not_inj h)
    · exact hlast_ne
  have hS₁_ne : S₁.Nonempty := by
    cases h0 : A'' ⟨0, by omega⟩ (Fin.last m)
    · cases h1 : A'' ⟨1, by omega⟩ (Fin.last m)
      · exact absurd (h0.trans h1.symm) hA''_ne
      · exact ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
    · exact ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  have hS_le : S₁.card ≤ S₀.card := by
    dsimp [S₀, S₁, A'']
    split_ifs with hlt
    · have h0_eq : Finset.univ.filter (fun i ↦ flipCol A' (Fin.last m) i (Fin.last m) = false) =
          S₁' := by
        ext i
        simp [S₁', flipCol]
      have h1_eq : Finset.univ.filter (fun i ↦ flipCol A' (Fin.last m) i (Fin.last m) = true) =
          S₀' := by
        ext i
        simp [S₀', flipCol]
      rw [h0_eq, h1_eq]
      exact Nat.le_of_lt hlt
    · exact Nat.le_of_not_lt hlt
  let y := S₀.card
  have hy_mem : y ∈ Finset.Icc ((k + 1) / 2) (k - 1) := by
    rw [Finset.mem_Icc]
    have h1_pos : 1 ≤ S₁.card := Finset.one_le_card.mpr hS₁_ne
    change (k + 1) / 2 ≤ y ∧ y ≤ k - 1
    omega
  have hy_sub : S₁.card = k - y := by omega
  let e₀ : Fin y ≃ S₀ := S₀.equivFin.symm
  let e₁ : Fin (k - y) ≃ S₁ := (S₁.equivFinOfCardEq hy_sub).symm
  let T : Matrix (Fin y) (Fin m) Bool := fun i j ↦ A'' (e₀ i).1 j.castSucc
  let Tstar : Matrix (Fin y) (Fin (m + 1)) Bool := fun i j ↦ A'' (e₀ i).1 j
  let B : Matrix (Fin (k - y)) (Fin m) Bool := fun i j ↦ A'' (e₁ i).1 j.castSucc
  have hTstar_mem : Tstar ∈ distinctRowMatrices (m + 1) y := by
    intro i₁ i₂ h
    have hinj : (e₀ i₁).1 = (e₀ i₂).1 := hA''_mem h
    exact e₀.injective (Subtype.ext hinj)
  have hB_mem : B ∈ distinctRowMatrices m (k - y) := by
    intro i₁ i₂ h
    have heq_row : A'' (e₁ i₁).1 = A'' (e₁ i₂).1 := by
      ext j
      refine Fin.lastCases ?_ (fun j' ↦ congr_fun h j') j
      have h1 := (Finset.mem_filter.mp (e₁ i₁).2).2
      have h2 := (Finset.mem_filter.mp (e₁ i₂).2).2
      exact h1.trans h2.symm
    exact e₁.injective (Subtype.ext (hA''_mem heq_row))
  have hT_snoc : ∀ i : Fin y, Fin.snoc (T i) false = Tstar i := by
    intro i
    ext j
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · have h0i := (Finset.mem_filter.mp (e₀ i).2).2
      simp [Tstar, h0i]
    · simp [T, Tstar]
  have hB_snoc : ∀ i : Fin (k - y), Fin.snoc (B i) true = A'' (e₁ i).1 := by
    intro i
    ext j
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · have h1i := (Finset.mem_filter.mp (e₁ i).2).2
      simp [h1i]
    · simp [B]
  have h0 : Set.range (fun i : Fin y ↦ Fin.snoc (T i) false) =
      {r ∈ Set.range (fun i : Fin k ↦ A'' i) | r (Fin.last m) = false} := by
    ext r
    simp only [hT_snoc, Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨(e₀ i).1, rfl⟩, (Finset.mem_filter.mp (e₀ i).2).2⟩
    · rintro ⟨⟨i, rfl⟩, hlast⟩
      have hi : i ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩
      exact ⟨e₀.symm ⟨i, hi⟩, by simp [Tstar]⟩
  have h1 : Set.range (fun i : Fin (k - y) ↦ Fin.snoc (B i) true) =
      {r ∈ Set.range (fun i : Fin k ↦ A'' i) | r (Fin.last m) = true} := by
    ext r
    simp only [hB_snoc, Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨(e₁ i).1, rfl⟩, (Finset.mem_filter.mp (e₁ i).2).2⟩
    · rintro ⟨⟨i, rfl⟩, hlast⟩
      have hi : i ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩
      exact ⟨e₁.symm ⟨i, hi⟩, by simp⟩
  have h0_sub : Set.range (fun i : Fin y ↦ Fin.snoc (T i) false) ⊆
      Set.range (fun i : Fin k ↦ A'' i) := by
    rw [h0]
    exact fun _ hr ↦ hr.1
  have hTstar_split : projUniqueRowSum q Tstar =
      projUniqueRowSum q T + projUniqueRowSum (q - 1) T := by
    have hc : ∀ i : Fin y, Tstar i (Fin.last m) = false :=
      fun i ↦ (Finset.mem_filter.mp (e₀ i).2).2
    rw [projUniqueRowSum_eq_add_of_const_col hq Tstar (Fin.last m) false hc]
    have hsub : (fun i (j : Fin m) ↦ Tstar i ((Fin.last m).succAbove j)) = T := by
      ext i j
      simp [Tstar, T, Fin.succAbove_last]
    rw [hsub]
  have hsum_ineq : projUniqueRowSum q Tstar + projUniqueRowSum (q - 1) B ≤
      projUniqueRowSum q A'' := by
    rw [hTstar_split, add_assoc]
    conv_rhs => rw [projUniqueRowSum_def, sum_powersetCard_split_coord hq (Fin.last m)]
    have hnot : projUniqueRowSum q T ≤
        ∑ Q' ∈ (Finset.univ : Finset (Fin m)).powersetCard q,
          uniqueRowCount (colSubmatrix A'' (Q'.map (succAboveEmb (Fin.last m)))) := by
      rw [projUniqueRowSum_def]
      refine Finset.sum_le_sum fun Q' _ ↦ ?_
      exact uniqueRowCount_colSubmatrix_map_last_le A'' T h0_sub Q'
    have hin : projUniqueRowSum (q - 1) T + projUniqueRowSum (q - 1) B =
        ∑ Q' ∈ (Finset.univ : Finset (Fin m)).powersetCard (q - 1),
          uniqueRowCount (colSubmatrix A''
            (insert (Fin.last m) (Q'.map (succAboveEmb (Fin.last m))))) := by
      rw [projUniqueRowSum_def, projUniqueRowSum_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun Q' _ ↦ ?_
      exact (uniqueRowCount_colSubmatrix_insert_last A'' T B h0 h1 Q').symm
    omega
  refine ⟨y, hy_mem, ?_⟩
  have hmin1 := minProjUniqueRowSum_le_of_mem (q := q) hTstar_mem
  have hmin2 := minProjUniqueRowSum_le_of_mem (q := q - 1) hB_mem
  rw [Nat.add_sub_cancel, ← hA''_sum]
  omega

/-- Lower-bound recurrence for `minProjUniqueRowSum` over `[⌈k / 2⌉, k - 1]`. -/
theorem minProjUniqueRowSum_ge_min_add {q n k : ℕ} (hq : 1 ≤ q)
    (hk : 2 ≤ k) (hk_le : k ≤ 2 ^ n) :
    (Finset.Icc ((k + 1) / 2) (k - 1)).inf' (Icc_ceil_half_sub_one_nonempty hk)
        (fun x ↦ minProjUniqueRowSum q n x + minProjUniqueRowSum (q - 1) (n - 1) (k - x)) ≤
      minProjUniqueRowSum q n k := by
  obtain ⟨x, hx, hle⟩ := minProjUniqueRowSum_ge_exists_add hq hk hk_le
  exact (Finset.inf'_le
    (fun x ↦ minProjUniqueRowSum q n x + minProjUniqueRowSum (q - 1) (n - 1) (k - x)) hx).trans hle

end MinProjRecurrence

section SufficientCondition

/-- If the minimum of `h_q(n, x) + h_{q - 1}(n - 1, k - x)` over `⌈k / 2⌉ ≤ x ≤ k - 1` is attained
at `x = ⌈k / 2⌉` for all `1 ≤ q ≤ n` and `2 ≤ k ≤ 2 ^ n`, then `m_q(n, k) = h_q(n, k)` for all
`1 ≤ q ≤ n` and `1 ≤ k ≤ 2 ^ n`. -/
theorem main_of_sufficient_condition
    (h_suff : ∀ q n k : ℕ, 1 ≤ q → q ≤ n → (hk : 2 ≤ k) → k ≤ 2 ^ n →
      (Finset.Icc ((k + 1) / 2) (k - 1)).inf' (Icc_ceil_half_sub_one_nonempty hk)
          (fun x ↦ canonicalProjSum q n x + canonicalProjSum (q - 1) (n - 1) (k - x)) =
        canonicalProjSum q n ((k + 1) / 2) + canonicalProjSum (q - 1) (n - 1) (k / 2))
    {q n k : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n) (hk : 1 ≤ k) (hk_le : k ≤ 2 ^ n) :
    minProjUniqueRowSum q n k = canonicalProjSum q n k := by
  induction k using Nat.strongRecOn generalizing q n with
  | ind k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      rw [minProjUniqueRowSum_one_row, canonicalProjSum_one]
    · have hk2 : 2 ≤ k := by omega
      have hn1 : 1 ≤ n := by
        by_contra hn0
        have hn_eq : n = 0 := by omega
        subst hn_eq
        simp at hk_le
        omega
      refine le_antisymm (minProjUniqueRowSum_le_canonicalProjSum hk_le) ?_
      have hmin_le :
          (Finset.Icc ((k + 1) / 2) (k - 1)).inf' (Icc_ceil_half_sub_one_nonempty hk2)
              (fun x ↦ canonicalProjSum q n x + canonicalProjSum (q - 1) (n - 1) (k - x)) ≤
            (Finset.Icc ((k + 1) / 2) (k - 1)).inf' (Icc_ceil_half_sub_one_nonempty hk2)
              (fun x ↦ minProjUniqueRowSum q n x +
                minProjUniqueRowSum (q - 1) (n - 1) (k - x)) := by
        refine Finset.le_inf' (Icc_ceil_half_sub_one_nonempty hk2) _ fun x hx ↦ ?_
        have hx_mem := hx
        rw [Finset.mem_Icc] at hx
        have hx_pos : 1 ≤ x := by omega
        have hx_lt : x < k := by omega
        have hx_le : x ≤ 2 ^ n := hx_lt.le.trans hk_le
        have h1 : minProjUniqueRowSum q n x = canonicalProjSum q n x :=
          ih x hx_lt hq hqn hx_pos hx_le
        have hkx_pos : 1 ≤ k - x := by omega
        have hkx_lt : k - x < k := by omega
        have hkx_le : k - x ≤ 2 ^ (n - 1) := by
          have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
          omega
        have h2 : minProjUniqueRowSum (q - 1) (n - 1) (k - x) =
            canonicalProjSum (q - 1) (n - 1) (k - x) := by
          by_cases hq1 : q = 1
          · subst hq1
            rw [Nat.sub_self, minProjUniqueRowSum_zero_left hkx_pos hkx_le,
              canonicalProjSum_zero_left hkx_pos]
          · exact ih (k - x) hkx_lt (by omega) (by omega) hkx_pos hkx_le
        rw [h1, h2]
        exact Finset.inf'_le
          (fun x ↦ canonicalProjSum q n x + canonicalProjSum (q - 1) (n - 1) (k - x)) hx_mem
      have hrec := canonicalProjSum_recurrence hq hk2 hk_le
      have hsuff := h_suff q n k hq hqn hk2 hk_le
      have hm := minProjUniqueRowSum_ge_min_add hq hk2 hk_le
      omega

/-- Equivalent pointwise-inequality formulation of `main_of_sufficient_condition`. -/
theorem main_of_sufficient_condition_forall
    (h_suff : ∀ q n k : ℕ, 1 ≤ q → q ≤ n → 2 ≤ k → k ≤ 2 ^ n →
      ∀ x ∈ Finset.Icc ((k + 1) / 2) (k - 1),
        canonicalProjSum q n ((k + 1) / 2) + canonicalProjSum (q - 1) (n - 1) (k / 2) ≤
          canonicalProjSum q n x + canonicalProjSum (q - 1) (n - 1) (k - x))
    {q n k : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n) (hk : 1 ≤ k) (hk_le : k ≤ 2 ^ n) :
    minProjUniqueRowSum q n k = canonicalProjSum q n k := by
  refine main_of_sufficient_condition (fun q n k hq hqn hk2 hk_le ↦ ?_) hq hqn hk hk_le
  refine le_antisymm ?_ ?_
  · have hmem : (k + 1) / 2 ∈ Finset.Icc ((k + 1) / 2) (k - 1) :=
      Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle := Finset.inf'_le
      (fun x ↦ canonicalProjSum q n x + canonicalProjSum (q - 1) (n - 1) (k - x)) hmem
    rwa [show k - (k + 1) / 2 = k / 2 by omega] at hle
  · exact Finset.le_inf' (Icc_ceil_half_sub_one_nonempty hk2) _
      (h_suff q n k hq hqn hk2 hk_le)

end SufficientCondition

end Papers.arxiv_2402_04907
