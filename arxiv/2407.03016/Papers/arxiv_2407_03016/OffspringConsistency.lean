module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Paszkiewicz, "The Convex Peano Curve
   Does Exist", arXiv:2407.03016, https://arxiv.org/abs/2407.03016v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03016.OffspringRegularity

/-!
# Offspring Consistency and Preservation of Soul Populations under Anti-Order

$\Theta$-sequence decompositions, block-pair consistency criterion, structural precedence and
self-precedence lemmas, preservation of soul populations under anti-order concatenation, and
genuine-carrier counterexamples to two notational slips in Section 3.2, formalized under standard
Lean axioms.

## Main declarations

* `paritySign`, `thetaNeg`, `thetaPos`, `thetaPosZero`, `thetaPosOne`, `thetaPos_eq_seqAdd`,
  `thetaPosZero_orthogonal_thetaPosOne`, `oddMask_antiOrder_eq_seqBigAdd`,
  `evenMask_antiOrder_eq_seqBigAdd`, `isConsistentSoulSeq_antiOrder_iff`: $\Theta$-sequences,
  parity decompositions, and block-pair consistency criterion.
* `lem3_2_8_I`–`lem3_2_8_VII`, `lem3_2_10`, `seqSelfPrec_of_seqAdd_right`,
  `seqSelfPrec_of_seqAdd_left`, `lem3_2_11`, `lem3_2_12`, `lem3_2_13`,
  `lem3_2_9_alpha`–`lem3_2_9_delta`: structural $\Theta$-precedence and self-precedence lemmas.
* `isSoulPopulation_antiOrder`: main theorem showing that the anti-order of offspring of a soul
  population is a soul population recovering every parent base as a block union.
* `errata_pointwiseDisjoint_refutes_additivity_and_lem3_2_12`,
  `errata_diagonal_dust_refutes_df3_2_1_item4`: genuine-carrier counterexamples on `Plane`.

## Source correspondence

* Main theorem (`isSoulPopulation_antiOrder`): `main.tex` lines
  853–866.
* $\Theta$-sequences, consistency criterion, and structural lemmas: lines 967–1156.

## Formalization Notes

* Replacing support orthogonality $r(i) = \emptyset \vee s(i) = \emptyset$ (line 1603) by pointwise
  disjointness $r(i) \cap s(i) = \emptyset$ (line 791) falsifies both the additivity rule F in
   (line 950) and  (line 1124).
* Writing $\mathbf{s}(\bar{t}, \bar{t})$ in item 4) of  (line 813) evaluates
  $\mathbf{s}$ outside $\tau_0$ ($\bar{t} \setminus \bar{t} = \emptyset \notin \mathcal{T}$) and
  fails for valid dust families even when extended by $\emptyset$ outside $\tau_0$.
-/

public section

namespace Papers.arxiv_2407_03016

/-! ### 1. $\Theta$-decomposition and consistency lemmas -/

private theorem exists_block_idx {M m' : ℕ} (K : Fin M) {idx : Fin (M * m')}
    (hb : K.val * m' ≤ idx.val ∧ idx.val < (K.val + 1) * m') :
    ∃ k : Fin m', idx = ⟨K.val * m' + k.val, mul_add_lt_mul K k⟩ :=
  ⟨⟨idx.val - K.val * m', by rw [Nat.succ_mul] at hb; omega⟩, Fin.ext (by dsimp only; omega)⟩

private theorem blockEmbedNeg_eq_empty_of_not_in_block {M m' : ℕ} (K : Fin M)
    (p : Fin m' → Set Plane) {idx : Fin (M * m')}
    (h : ¬ (K.val * m' ≤ idx.val ∧ idx.val < (K.val + 1) * m')) :
    blockEmbedNeg K p idx = ∅ := by
  rw [blockEmbedNeg_def]; exact blockEmbedPos_eq_empty_of_not_in_block K (seqRev p) h

private theorem seqOrthogonal_of_disjoint_blocks {M m' : ℕ} {f g : Fin (M * m') → Set Plane}
    {K L : ℕ} (hKL : K ≠ L)
    (hf : ∀ idx : Fin (M * m'), idx.val / m' ≠ K → f idx = ∅)
    (hg : ∀ idx : Fin (M * m'), idx.val / m' ≠ L → g idx = ∅) : SeqOrthogonal f g :=
  seqOrthogonal_iff.mpr fun idx ↦
    if hdiv : idx.val / m' = K then Or.inr (hg idx (by omega)) else Or.inl (hf idx hdiv)

private theorem seqUnion_mono {N : ℕ} (a : Fin N → Set Plane) {i₁ i₂ j₁ j₂ : Fin N}
    (hi : i₂ ≤ i₁) (hj : j₁ ≤ j₂) : seqUnion a i₁ j₁ ⊆ seqUnion a i₂ j₂ := by
  intro x hx; obtain ⟨k, hk1, hk2, hxk⟩ := mem_seqUnion_iff.mp hx
  exact mem_seqUnion_iff.mpr ⟨k, hi.trans hk1, hk2.trans hj, hxk⟩

private theorem seqPrec_iff_nonempty {N : ℕ} {base r s : Fin N → Set Plane} :
    seqPrec base r s ↔ ∀ k l : Fin N, k < l → r k ≠ ∅ → s l ≠ ∅ →
      r k = s l ∨ AreSeparated (r k) (s l) ∨
        r k ⊆ (⋃ i ∈ Finset.Ioo k l, base i) ∨ s l ⊆ (⋃ i ∈ Finset.Ioo k l, base i) := by
  rw [seqPrec_iff]; refine ⟨fun h k l hkl _ _ ↦ h k l hkl, fun h k l hkl ↦ ?_⟩
  by_cases hr : r k = ∅; · rw [hr]; exact Or.inr (Or.inl (areSeparated_empty_left _))
  by_cases hs : s l = ∅; · rw [hs]; exact Or.inr (Or.inl (areSeparated_empty_right _))
  exact h k l hkl hr hs

/-- Block orientation sign $p(K)$: `1` for $0$-based even `K` and `-1` for $0$-based odd `K`. -/
def paritySign {M : ℕ} (K : Fin M) : ℤ := if K.val % 2 = 0 then 1 else -1

theorem paritySign_def {M : ℕ} (K : Fin M) :
    paritySign K = if K.val % 2 = 0 then 1 else -1 := by rfl

@[simp] theorem paritySign_two_mul {d : ℕ} (I : Fin d) :
    paritySign (⟨2 * I.val, by omega⟩ : Fin (2 * d)) = 1 := by rw [paritySign_def]; simp

@[simp] theorem paritySign_two_mul_add_one {d : ℕ} (I : Fin d) :
    paritySign (⟨2 * I.val + 1, by omega⟩ : Fin (2 * d)) = -1 := by
  rw [paritySign_def]; dsimp only; split_ifs with h; · exfalso; omega
  rfl

/-- Block-embedded even-parity offspring disturbance $\Theta_{-1}(K)$. -/
def thetaNeg {M m' : ℕ} (t t₁ : Fin M → Set Plane)
    (t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane) (K : Fin M) : Fin (M * m') → Set Plane :=
  blockEmbed (paritySign K) K (evenMask (t₁' (t K, t₁ K)))

/-- Block-embedded odd-parity offspring disturbance $\Theta_1(K)$. -/
def thetaPos {M m' : ℕ} (t t₁ : Fin M → Set Plane)
    (t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane) (K : Fin M) : Fin (M * m') → Set Plane :=
  blockEmbed (paritySign K) K (oddMask (t₁' (t K, t₁ K)))

/-- Core part $\Theta_1^0(K) = (t(K) \setminus t_1(K)) \otimes \Theta_1(K)$ of $\Theta_1(K)$. -/
def thetaPosZero {M m' : ℕ} (t t₁ : Fin M → Set Plane)
    (t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane) (K : Fin M) : Fin (M * m') → Set Plane :=
  seqInter (t K \ t₁ K) (thetaPos t t₁ t₁' K)

/-- Disturbance part $\Theta_1^1(K) = t_1(K) \otimes \Theta_1(K)$ of $\Theta_1(K)$. -/
def thetaPosOne {M m' : ℕ} (t t₁ : Fin M → Set Plane)
    (t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane) (K : Fin M) : Fin (M * m') → Set Plane :=
  seqInter (t₁ K) (thetaPos t t₁ t₁' K)

theorem thetaNeg_def {M m' : ℕ} (t t₁ : Fin M → Set Plane)
    (t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane) (K : Fin M) :
    thetaNeg t t₁ t₁' K = blockEmbed (paritySign K) K (evenMask (t₁' (t K, t₁ K))) := by rfl

theorem thetaPos_def {M m' : ℕ} (t t₁ : Fin M → Set Plane)
    (t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane) (K : Fin M) :
    thetaPos t t₁ t₁' K = blockEmbed (paritySign K) K (oddMask (t₁' (t K, t₁ K))) := by rfl

theorem thetaPosZero_def {M m' : ℕ} (t t₁ : Fin M → Set Plane)
    (t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane) (K : Fin M) :
    thetaPosZero t t₁ t₁' K = seqInter (t K \ t₁ K) (thetaPos t t₁ t₁' K) := by rfl

theorem thetaPosOne_def {M m' : ℕ} (t t₁ : Fin M → Set Plane)
    (t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane) (K : Fin M) :
    thetaPosOne t t₁ t₁' K = seqInter (t₁ K) (thetaPos t t₁ t₁' K) := by rfl

private theorem seqInter_eq_empty_of_right {N : ℕ} (a : Set Plane) {s : Fin N → Set Plane}
    {idx : Fin N} (h : s idx = ∅) : seqInter a s idx = ∅ := by
  rw [seqInter_apply, h, Set.inter_empty]

private theorem seqFullUnion_seqInter_subset {N : ℕ} (a : Set Plane) (s : Fin N → Set Plane) :
    seqFullUnion (seqInter a s) ⊆ a := by
  rintro x hx; obtain ⟨idx, hidx⟩ := mem_seqFullUnion_iff.mp hx
  rw [seqInter_apply] at hidx; exact hidx.1

private theorem theta_block_seqFullUnion_subset {M m' : ℕ}
    {τ τ' : Set (Set Plane × Set Plane)} {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls τ τ' m' t' t₁') {t t₁ : Fin M → Set Plane}
    (hτ : ∀ K : Fin M, (t K, t₁ K) ∈ τ) (K : Fin M) (η : ℤ) :
    seqFullUnion (blockEmbed (paritySign K) K (signedMask η (t₁' (t K, t₁ K)))) ⊆ t K := by
  rcases isOffspringOfSouls_iff.mp hoff with ⟨_, _, _, hpop, _, _, hfill⟩
  intro x hx; obtain ⟨idx, hidx⟩ := mem_seqFullUnion_iff.mp hx
  obtain ⟨k, hidx_eq⟩ :=
    exists_block_idx K (blockEmbed_mem_bounds (Set.nonempty_iff_ne_empty.mp ⟨x, hidx⟩))
  rw [hidx_eq] at hidx
  have hsub_t : ∀ j : Fin m', signedMask η (t₁' (t K, t₁ K)) j ⊆ t K := fun j y hy ↦ by
    have hfillK : t K = seqFullUnion (t' (t K, t₁ K)) :=
      ((isFilling_iff.mp hfill) (t K, t₁ K) (hτ K)).1
    rw [hfillK]
    exact mem_seqFullUnion_iff.mpr
      ⟨j, (hpop (t K, t₁ K) (hτ K)).isSoulSeq.subset j (signedMask_subset η _ j hy)⟩
  rw [blockEmbed_def] at hidx; split_ifs at hidx
  · rw [blockEmbedPos_apply_self] at hidx; exact hsub_t k hidx
  · rw [blockEmbedNeg_apply_self] at hidx; exact hsub_t k.rev hidx
  · exact False.elim hidx

/-- Decomposition $\Theta_1(K) = \Theta_1^0(K) \oplus \Theta_1^1(K)$. -/
theorem thetaPos_eq_seqAdd {τ τ' : Set (Set Plane × Set Plane)} {M m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls τ τ' m' t' t₁') {t t₁ : Fin M → Set Plane}
    (hτ : ∀ K : Fin M, (t K, t₁ K) ∈ τ) (K : Fin M) :
    thetaPos t t₁ t₁' K = seqAdd (thetaPosZero t t₁ t₁' K) (thetaPosOne t t₁ t₁' K) := by
  have hsub : ∀ idx, thetaPos t t₁ t₁' K idx ⊆ t K := fun idx x hx ↦
    theta_block_seqFullUnion_subset hoff hτ K 1
      (by rw [signedMask_one]; exact mem_seqFullUnion_iff.mpr ⟨idx, hx⟩)
  funext idx; ext x
  simp only [seqAdd_apply, thetaPosZero_def, thetaPosOne_def, seqInter_apply, Set.mem_union,
    Set.mem_inter_iff, Set.mem_sdiff]
  refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (·.2) (·.2)⟩
  by_cases h1 : x ∈ t₁ K; · exact Or.inr ⟨h1, hx⟩
  exact Or.inl ⟨⟨hsub idx hx, h1⟩, hx⟩

private theorem seqInter_blockEmbed_oddMask {M m' : ℕ} (a : Set Plane) (ε : ℤ) (K : Fin M)
    (p : Fin m' → Set Plane) :
    seqInter a (blockEmbed ε K (oddMask p)) = blockEmbed ε K (seqInter a (oddMask p)) := by
  rw [← signedMask_one, ← cor3_2_5_C, signedMask_seqInter, signedMask_one]

/-- Support orthogonality $\Theta_1^0(K) \perp \Theta_1^1(K)$ inherited from the dust condition. -/
theorem thetaPosZero_orthogonal_thetaPosOne {τ τ' : Set (Set Plane × Set Plane)} {M m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls τ τ' m' t' t₁') {t t₁ : Fin M → Set Plane}
    (hτ : ∀ K : Fin M, (t K, t₁ K) ∈ τ) (K : Fin M) :
    SeqOrthogonal (thetaPosZero t t₁ t₁' K) (thetaPosOne t t₁ t₁' K) := by
  have hdust := seqOrthogonal_iff.mp
    ((isDust_iff.mp (isOffspringOfSouls_iff.mp hoff).2.2.2.2.1) (t K, t₁ K) (hτ K)).1
  rw [thetaPosZero_def, thetaPosOne_def, thetaPos_def, seqInter_blockEmbed_oddMask,
    seqInter_blockEmbed_oddMask]
  refine seqOrthogonal_iff.mpr fun idx ↦ ?_
  by_cases h_in : K.val * m' ≤ idx.val ∧ idx.val < (K.val + 1) * m'
  · obtain ⟨k, hidx⟩ := exists_block_idx K h_in
    rw [hidx, blockEmbed_def, blockEmbed_def]; split_ifs
    · rw [blockEmbedPos_apply_self, blockEmbedPos_apply_self]; exact (hdust k).symm
    · rw [blockEmbedNeg_apply_self, blockEmbedNeg_apply_self]; exact (hdust k.rev).symm
    · exact Or.inl rfl
  · rw [blockEmbed_def]; split_ifs
    · exact Or.inl (blockEmbedPos_eq_empty_of_not_in_block K _ h_in)
    · exact Or.inl (blockEmbedNeg_eq_empty_of_not_in_block K _ h_in)
    · exact Or.inl rfl

/-- Decomposition of `oddMask t₁^A` into $\bigoplus_{J} (\Theta_1(2J) \oplus \Theta_{-1}(2J+1))$. -/
theorem oddMask_antiOrder_eq_seqBigAdd {d m' : ℕ} (hm' : Even m')
    (t t₁ : Fin (2 * d) → Set Plane) (t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane) :
    oddMask (antiOrder (fun K ↦ t₁' (t K, t₁ K))) =
      seqBigAdd (fun J : Fin d ↦ seqAdd (thetaPos t t₁ t₁' ⟨2 * J.val, by omega⟩)
        (thetaNeg t t₁ t₁' ⟨2 * J.val + 1, by omega⟩)) := by
  rw [← signedMask_one, antiOrder_eq_seqBigAdd_pairs, signedMask_seqBigAdd]; congr 1; funext J
  have h1 := cor3_2_5_D hm' (Or.inl rfl) (Or.inl rfl)
    (⟨2 * J.val, by omega⟩ : Fin (2 * d)) (t₁' (t ⟨2 * J.val, by omega⟩, t₁ ⟨2 * J.val, by omega⟩))
  have h2 := cor3_2_5_D hm' (Or.inr rfl) (Or.inr rfl)
    (⟨2 * J.val + 1, by omega⟩ : Fin (2 * d))
    (t₁' (t ⟨2 * J.val + 1, by omega⟩, t₁ ⟨2 * J.val + 1, by omega⟩))
  simp only [signedMask_one, signedMask_neg_one, mul_one, neg_mul_neg, blockEmbed_one,
    blockEmbed_neg_one] at h1 h2
  rw [signedMask_seqAdd, signedMask_one, signedMask_one, ← h1, ← h2, thetaPos_def, thetaNeg_def,
    paritySign_two_mul, paritySign_two_mul_add_one, blockEmbed_one, blockEmbed_neg_one]

/-- Decomposition of `evenMask t₁^A` into
$\bigoplus_{I} (\Theta_{-1}(2I) \oplus \Theta_1(2I+1))$. -/
theorem evenMask_antiOrder_eq_seqBigAdd {d m' : ℕ} (hm' : Even m')
    (t t₁ : Fin (2 * d) → Set Plane) (t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane) :
    evenMask (antiOrder (fun K ↦ t₁' (t K, t₁ K))) =
      seqBigAdd (fun I : Fin d ↦ seqAdd (thetaNeg t t₁ t₁' ⟨2 * I.val, by omega⟩)
        (thetaPos t t₁ t₁' ⟨2 * I.val + 1, by omega⟩)) := by
  rw [← signedMask_neg_one, antiOrder_eq_seqBigAdd_pairs, signedMask_seqBigAdd]; congr 1; funext I
  have h1 := cor3_2_5_D hm' (Or.inl rfl) (Or.inr rfl)
    (⟨2 * I.val, by omega⟩ : Fin (2 * d)) (t₁' (t ⟨2 * I.val, by omega⟩, t₁ ⟨2 * I.val, by omega⟩))
  have h2 := cor3_2_5_D hm' (Or.inr rfl) (Or.inl rfl)
    (⟨2 * I.val + 1, by omega⟩ : Fin (2 * d))
    (t₁' (t ⟨2 * I.val + 1, by omega⟩, t₁ ⟨2 * I.val + 1, by omega⟩))
  simp only [signedMask_one, signedMask_neg_one, neg_mul, one_mul, blockEmbed_one,
    blockEmbed_neg_one] at h1 h2
  rw [signedMask_seqAdd, signedMask_neg_one, signedMask_neg_one, ← h1, ← h2, thetaNeg_def,
    thetaPos_def, paritySign_two_mul, paritySign_two_mul_add_one, blockEmbed_one,
    blockEmbed_neg_one]

private theorem thetaPair_orth {d m' : ℕ} (hm' : 0 < m') (t t₁ : Fin (2 * d) → Set Plane)
    (t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane) (I : Fin d) :
    SeqOrthogonal (thetaNeg t t₁ t₁' ⟨2 * I.val, by omega⟩)
      (thetaPos t t₁ t₁' ⟨2 * I.val + 1, by omega⟩) ∧
    SeqOrthogonal (thetaPos t t₁ t₁' ⟨2 * I.val, by omega⟩)
      (thetaNeg t t₁ t₁' ⟨2 * I.val + 1, by omega⟩) :=
  ⟨seqOrthogonal_of_disjoint_blocks (K := 2 * I.val) (L := 2 * I.val + 1) (by omega)
      (fun _ ↦ blockEmbed_eq_empty_of_div_ne hm' _ ⟨2 * I.val, by omega⟩ _)
      (fun _ ↦ blockEmbed_eq_empty_of_div_ne hm' _ ⟨2 * I.val + 1, by omega⟩ _),
    seqOrthogonal_of_disjoint_blocks (K := 2 * I.val) (L := 2 * I.val + 1) (by omega)
      (fun _ ↦ blockEmbed_eq_empty_of_div_ne hm' _ ⟨2 * I.val, by omega⟩ _)
      (fun _ ↦ blockEmbed_eq_empty_of_div_ne hm' _ ⟨2 * I.val + 1, by omega⟩ _)⟩

/-- Consistency of the anti-order soul sequence reduces to pairwise $\Theta$-block precedence. -/
theorem isConsistentSoulSeq_antiOrder_iff {d m' : ℕ} (hm'_pos : 0 < m') (hm'_even : Even m')
    {t t₁ : Fin (2 * d) → Set Plane} {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hsoul : IsSoulSeq (antiOrder (fun K ↦ t' (t K, t₁ K)))
      (antiOrder (fun K ↦ t₁' (t K, t₁ K)))) :
    IsConsistentSoulSeq (antiOrder (fun K ↦ t' (t K, t₁ K)))
      (antiOrder (fun K ↦ t₁' (t K, t₁ K))) ↔
    ∀ I J : Fin d, seqPrec (antiOrder (fun K ↦ t' (t K, t₁ K)))
      (seqAdd (thetaNeg t t₁ t₁' ⟨2 * I.val, by omega⟩)
        (thetaPos t t₁ t₁' ⟨2 * I.val + 1, by omega⟩))
      (seqAdd (thetaPos t t₁ t₁' ⟨2 * J.val, by omega⟩)
        (thetaNeg t t₁ t₁' ⟨2 * J.val + 1, by omega⟩)) := by
  rw [isConsistentSoulSeq_iff, and_iff_right hsoul,
    evenMask_antiOrder_eq_seqBigAdd hm'_even, oddMask_antiOrder_eq_seqBigAdd hm'_even]
  refine seqPrec_seqBigAdd_iff (fun I₁ I₂ hne ↦ seqOrthogonal_iff.mpr fun idx ↦ ?_)
    (fun J₁ J₂ hne ↦ seqOrthogonal_iff.mpr fun idx ↦ ?_)
  · have : I₁.val ≠ I₂.val := fun h ↦ hne (Fin.ext h)
    by_cases hdiv : idx.val / m' = 2 * I₁.val ∨ idx.val / m' = 2 * I₁.val + 1
    · right; rw [seqAdd_apply, thetaNeg_def, thetaPos_def, blockEmbed_eq_empty_of_div_ne hm'_pos,
        blockEmbed_eq_empty_of_div_ne hm'_pos, Set.empty_union] <;> dsimp only <;> omega
    · left; rw [seqAdd_apply, thetaNeg_def, thetaPos_def, blockEmbed_eq_empty_of_div_ne hm'_pos,
        blockEmbed_eq_empty_of_div_ne hm'_pos, Set.empty_union] <;> dsimp only <;> omega
  · have : J₁.val ≠ J₂.val := fun h ↦ hne (Fin.ext h)
    by_cases hdiv : idx.val / m' = 2 * J₁.val ∨ idx.val / m' = 2 * J₁.val + 1
    · right; rw [seqAdd_apply, thetaPos_def, thetaNeg_def, blockEmbed_eq_empty_of_div_ne hm'_pos,
        blockEmbed_eq_empty_of_div_ne hm'_pos, Set.empty_union] <;> dsimp only <;> omega
    · left; rw [seqAdd_apply, thetaPos_def, thetaNeg_def, blockEmbed_eq_empty_of_div_ne hm'_pos,
        blockEmbed_eq_empty_of_div_ne hm'_pos, Set.empty_union] <;> dsimp only <;> omega

/-- First group of $\Theta$-precedence relations when `I < J`. -/
theorem lem3_2_8_I {τ τ' : Set (Set Plane × Set Plane)} {d m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls τ τ' m' t' t₁')
    {t t₁ : Fin (2 * d) → Set Plane} (hpop : IsSoulPopulation t t₁)
    (hτ : ∀ K : Fin (2 * d), (t K, t₁ K) ∈ τ) {I J : Fin d} (hIJ : I < J) :
    seqPrec (antiOrder (fun K ↦ t' (t K, t₁ K))) (thetaNeg t t₁ t₁' ⟨2 * I.val, by omega⟩)
      (seqAdd (thetaPos t t₁ t₁' ⟨2 * J.val, by omega⟩)
        (thetaNeg t t₁ t₁' ⟨2 * J.val + 1, by omega⟩)) ∧
    seqPrec (antiOrder (fun K ↦ t' (t K, t₁ K)))
      (seqAdd (thetaNeg t t₁ t₁' ⟨2 * I.val, by omega⟩)
        (thetaPos t t₁ t₁' ⟨2 * I.val + 1, by omega⟩))
      (thetaNeg t t₁ t₁' ⟨2 * J.val + 1, by omega⟩) := by
  rcases isOffspringOfSouls_iff.mp hoff with ⟨hm', _, _, _, _, _, hfill⟩
  have hIJ_val : I.val < J.val := Fin.lt_def.mp hIJ
  have hsub_I : seqFullUnion (thetaNeg t t₁ t₁' ⟨2 * I.val, by omega⟩) ⊆
      seqUnion t ⟨2 * I.val + 1, by omega⟩ ⟨2 * J.val - 1, by omega⟩ := by
    have h0 : seqFullUnion (thetaNeg t t₁ t₁' ⟨2 * I.val, by omega⟩) ⊆
        t ⟨2 * I.val, by omega⟩ := by
      simpa only [thetaNeg_def, signedMask_neg_one] using
        theta_block_seqFullUnion_subset hoff hτ ⟨2 * I.val, by omega⟩ (-1)
    refine h0.trans ?_
    rw [isRegularSoulSeq_pair_eq hpop.isRegularSoulSeq (by omega : 2 * I.val + 1 < 2 * d)]
    exact fun _ hx ↦ mem_seqUnion_iff.mpr
      ⟨⟨2 * I.val + 1, by omega⟩, le_rfl, Fin.le_def.mpr (by dsimp only; omega), hx⟩
  have hsub_J : ∀ (a : Fin (2 * d)), a.val ≤ 2 * J.val →
      seqFullUnion (thetaNeg t t₁ t₁' ⟨2 * J.val + 1, by omega⟩) ⊆
        seqUnion t a ⟨2 * J.val, by omega⟩ := fun a ha ↦ by
    have h0 : seqFullUnion (thetaNeg t t₁ t₁' ⟨2 * J.val + 1, by omega⟩) ⊆
        t ⟨2 * J.val + 1, by omega⟩ := by
      simpa only [thetaNeg_def, signedMask_neg_one] using
        theta_block_seqFullUnion_subset hoff hτ ⟨2 * J.val + 1, by omega⟩ (-1)
    refine h0.trans ?_
    rw [← isRegularSoulSeq_pair_eq hpop.isRegularSoulSeq (by omega : 2 * J.val + 1 < 2 * d)]
    exact fun _ hx ↦ mem_seqUnion_iff.mpr
      ⟨⟨2 * J.val, by omega⟩, Fin.le_def.mpr (by dsimp only; omega), le_rfl, hx⟩
  constructor
  · rw [seqPrec_seqAdd_right_iff (thetaPair_orth hm' t t₁ t₁' J).2]
    exact ⟨seqPrec_rule_I hm' hfill hτ (fun _ ↦ blockEmbed_eq_empty_of_div_ne hm' _ _ _)
        (fun _ ↦ blockEmbed_eq_empty_of_div_ne hm' _ _ _) (by dsimp only; omega) (Or.inl hsub_I),
      seqPrec_rule_I hm' hfill hτ (fun _ ↦ blockEmbed_eq_empty_of_div_ne hm' _ _ _)
        (fun _ ↦ blockEmbed_eq_empty_of_div_ne hm' _ _ _) (by dsimp only; omega)
        (Or.inl (hsub_I.trans (seqUnion_mono t le_rfl (Fin.le_def.mpr (by dsimp only; omega)))))⟩
  · rw [seqPrec_seqAdd_left_iff (thetaPair_orth hm' t t₁ t₁' I).1]
    exact ⟨seqPrec_rule_I hm' hfill hτ (fun _ ↦ blockEmbed_eq_empty_of_div_ne hm' _ _ _)
        (fun _ ↦ blockEmbed_eq_empty_of_div_ne hm' _ _ _) (by dsimp only; omega)
        (Or.inr (hsub_J ⟨2 * I.val + 1, by omega⟩ (by dsimp only; omega))),
      seqPrec_rule_I hm' hfill hτ (fun _ ↦ blockEmbed_eq_empty_of_div_ne hm' _ _ _)
        (fun _ ↦ blockEmbed_eq_empty_of_div_ne hm' _ _ _) (by dsimp only; omega)
        (Or.inr (hsub_J ⟨2 * I.val + 2, by omega⟩ (by dsimp only; omega)))⟩

/-- Second group of $\Theta$-precedence relations when `I + 2 ≤ J`. -/
theorem lem3_2_8_II {τ τ' : Set (Set Plane × Set Plane)} {d m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls τ τ' m' t' t₁')
    {t t₁ : Fin (2 * d) → Set Plane} (hpop : IsSoulPopulation t t₁)
    (hτ : ∀ K : Fin (2 * d), (t K, t₁ K) ∈ τ) {I J : Fin d} (hIJ : I.val + 2 ≤ J.val) :
    seqPrec (antiOrder (fun K ↦ t' (t K, t₁ K))) (thetaPosZero t t₁ t₁' ⟨2 * I.val + 1, by omega⟩)
      (seqAdd (thetaPos t t₁ t₁' ⟨2 * J.val, by omega⟩)
        (thetaNeg t t₁ t₁' ⟨2 * J.val + 1, by omega⟩)) ∧
    seqPrec (antiOrder (fun K ↦ t' (t K, t₁ K)))
      (seqAdd (thetaNeg t t₁ t₁' ⟨2 * I.val, by omega⟩)
        (thetaPos t t₁ t₁' ⟨2 * I.val + 1, by omega⟩))
      (thetaPosZero t t₁ t₁' ⟨2 * J.val, by omega⟩) := by
  rcases isOffspringOfSouls_iff.mp hoff with ⟨hm', _, _, _, _, _, hfill⟩
  have hcore_I : t ⟨2 * I.val + 1, by omega⟩ \ t₁ ⟨2 * I.val + 1, by omega⟩ ⊆
      t ⟨2 * I.val + 2, by omega⟩ :=
    (isRegularSoulSeq_core_odd_eq_inter hpop.isRegularSoulSeq
      (by omega : 2 * I.val + 2 < 2 * d)) ▸ Set.inter_subset_right
  have hcore_J : t ⟨2 * J.val, by omega⟩ \ t₁ ⟨2 * J.val, by omega⟩ ⊆
      t ⟨2 * J.val - 1, by omega⟩ := by
    have h1 : (⟨2 * J.val - 1, by omega⟩ : Fin (2 * d)) = ⟨2 * (J.val - 1) + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have h2 : (⟨2 * J.val, by omega⟩ : Fin (2 * d)) = ⟨2 * (J.val - 1) + 2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [h1, h2, isRegularSoulSeq_core_even_eq_inter hpop.isRegularSoulSeq
      (by omega : 2 * (J.val - 1) + 2 < 2 * d)]
    exact Set.inter_subset_left
  have hsub_I : seqFullUnion (thetaPosZero t t₁ t₁' ⟨2 * I.val + 1, by omega⟩) ⊆
      seqUnion t ⟨2 * I.val + 2, by omega⟩ ⟨2 * J.val - 1, by omega⟩ :=
    (seqFullUnion_seqInter_subset _ _).trans (hcore_I.trans fun _ hx ↦
      mem_seqUnion_iff.mpr ⟨⟨2 * I.val + 2, by omega⟩, le_rfl,
        Fin.le_def.mpr (by dsimp only; omega), hx⟩)
  have hsub_J : ∀ (a : Fin (2 * d)), a.val ≤ 2 * J.val - 1 →
      seqFullUnion (thetaPosZero t t₁ t₁' ⟨2 * J.val, by omega⟩) ⊆
        seqUnion t a ⟨2 * J.val - 1, by omega⟩ := fun a ha ↦
    (seqFullUnion_seqInter_subset _ _).trans (hcore_J.trans fun _ hx ↦
      mem_seqUnion_iff.mpr ⟨⟨2 * J.val - 1, by omega⟩,
        Fin.le_def.mpr (by dsimp only; omega), le_rfl, hx⟩)
  have hz : ∀ (K : Fin (2 * d)) (idx : Fin (2 * d * m')), idx.val / m' ≠ K.val →
      thetaPosZero t t₁ t₁' K idx = ∅ := fun K _ h ↦
    seqInter_eq_empty_of_right _ (blockEmbed_eq_empty_of_div_ne hm' _ K _ h)
  constructor
  · rw [seqPrec_seqAdd_right_iff (thetaPair_orth hm' t t₁ t₁' J).2]
    exact ⟨seqPrec_rule_I hm' hfill hτ (hz _) (fun _ ↦ blockEmbed_eq_empty_of_div_ne hm' _ _ _)
        (by dsimp only; omega) (Or.inl hsub_I),
      seqPrec_rule_I hm' hfill hτ (hz _) (fun _ ↦ blockEmbed_eq_empty_of_div_ne hm' _ _ _)
        (by dsimp only; omega)
        (Or.inl (hsub_I.trans (seqUnion_mono t le_rfl (Fin.le_def.mpr (by dsimp only; omega)))))⟩
  · rw [seqPrec_seqAdd_left_iff (thetaPair_orth hm' t t₁ t₁' I).1]
    exact ⟨seqPrec_rule_I hm' hfill hτ (fun _ ↦ blockEmbed_eq_empty_of_div_ne hm' _ _ _) (hz _)
        (by dsimp only; omega) (Or.inr (hsub_J ⟨2 * I.val + 1, by omega⟩ (by dsimp only; omega))),
      seqPrec_rule_I hm' hfill hτ (fun _ ↦ blockEmbed_eq_empty_of_div_ne hm' _ _ _) (hz _)
        (by dsimp only; omega) (Or.inr (hsub_J ⟨2 * I.val + 2, by omega⟩ (by dsimp only; omega)))⟩

/-- Third group of $\Theta$-precedence relations for distinct disturbances when `I + 2 ≤ J`. -/
theorem lem3_2_8_III {τ τ' : Set (Set Plane × Set Plane)} {d m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls τ τ' m' t' t₁')
    {t t₁ : Fin (2 * d) → Set Plane} (hpop : IsSoulPopulation t t₁)
    (hτ : ∀ K : Fin (2 * d), (t K, t₁ K) ∈ τ) {I J : Fin d} (hIJ : I.val + 2 ≤ J.val)
    (hne : t₁ ⟨2 * I.val + 1, by omega⟩ ≠ t₁ ⟨2 * J.val, by omega⟩) :
    seqPrec (antiOrder (fun K ↦ t' (t K, t₁ K))) (thetaPosOne t t₁ t₁' ⟨2 * I.val + 1, by omega⟩)
      (thetaPosOne t t₁ t₁' ⟨2 * J.val, by omega⟩) := by
  rcases isOffspringOfSouls_iff.mp hoff with ⟨hm', _, _, _, _, _, hfill⟩
  let k : Fin (2 * d) := ⟨2 * I.val + 1, by omega⟩
  let l : Fin (2 * d) := ⟨2 * J.val, by omega⟩
  have hprec := (seqPrec_iff.mp (isConsistentSoulSeq_iff.mp hpop.isConsistentSoulSeq).2) k l
    (Fin.lt_def.mpr (by dsimp only [k, l]; omega))
  rw [evenMask_two_mul_add_one t₁ (by omega), oddMask_two_mul t₁ (by omega),
    iUnion_Ioo_eq_seqUnion t (by dsimp only [k, l]; omega)] at hprec
  have ho : ∀ (K : Fin (2 * d)) (idx : Fin (2 * d * m')), idx.val / m' ≠ K.val →
      thetaPosOne t t₁ t₁' K idx = ∅ := fun K _ h ↦
    seqInter_eq_empty_of_right _ (blockEmbed_eq_empty_of_div_ne hm' _ K _ h)
  rcases hprec with heq | hsep | hsub1 | hsub2
  · exact absurd heq hne
  · exact seqPrec_rule_H _ (hsep.mono (seqFullUnion_seqInter_subset _ _)
      (seqFullUnion_seqInter_subset _ _))
  · exact seqPrec_rule_I hm' hfill hτ (ho k) (ho l) (by dsimp only [k, l]; omega)
      (Or.inl ((seqFullUnion_seqInter_subset _ _).trans hsub1))
  · exact seqPrec_rule_I hm' hfill hτ (ho k) (ho l) (by dsimp only [k, l]; omega)
      (Or.inr ((seqFullUnion_seqInter_subset _ _).trans hsub2))

/-- Fourth group of $\Theta$-precedence relations for adjacent blocks `J = I + 1`. -/
theorem lem3_2_8_IV {τ τ' : Set (Set Plane × Set Plane)} {d m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (_hoff : IsOffspringOfSouls τ τ' m' t' t₁')
    {t t₁ : Fin (2 * d) → Set Plane} (hpop : IsSoulPopulation t t₁)
    {I J : Fin d} (hIJ : J.val = I.val + 1) :
    seqPrec (antiOrder (fun K ↦ t' (t K, t₁ K))) (thetaPosOne t t₁ t₁' ⟨2 * I.val + 1, by omega⟩)
      (thetaPosOne t t₁ t₁' ⟨2 * J.val, by omega⟩) := by
  have hadj := isSoulPopulation_sdiff_adj_separated hpop (by omega : 2 * I.val + 2 < 2 * d)
  have h1_eq : t₁ ⟨2 * I.val + 1, by omega⟩ =
      t ⟨2 * I.val + 1, by omega⟩ \
        (t ⟨2 * I.val + 1, by omega⟩ \ t₁ ⟨2 * I.val + 1, by omega⟩) := by
    have hsub := hpop.isSoulSeq.subset ⟨2 * I.val + 1, by omega⟩
    ext x; have := @hsub x; simp only [Set.mem_sdiff]; tauto
  have h2_eq : t₁ ⟨2 * J.val, by omega⟩ =
      t ⟨2 * I.val + 2, by omega⟩ \
        (t ⟨2 * I.val + 2, by omega⟩ \ t₁ ⟨2 * I.val + 2, by omega⟩) := by
    have hidx : (⟨2 * J.val, by omega⟩ : Fin (2 * d)) = ⟨2 * I.val + 2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hsub := hpop.isSoulSeq.subset ⟨2 * I.val + 2, by omega⟩
    rw [hidx]; ext x; have := @hsub x; simp only [Set.mem_sdiff]; tauto
  have hsep : AreSeparated (t₁ ⟨2 * I.val + 1, by omega⟩) (t₁ ⟨2 * J.val, by omega⟩) := by
    rw [h1_eq, h2_eq]
    have hcore := isRegularSoulSeq_core_eq hpop.isRegularSoulSeq (by omega : 2 * I.val + 2 < 2 * d)
    have heven := isRegularSoulSeq_core_even_eq_inter hpop.isRegularSoulSeq
      (by omega : 2 * I.val + 2 < 2 * d)
    refine hadj.mono (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [hcore, heven] at hx; simp only [Set.mem_sdiff, Set.mem_inter_iff] at hx ⊢; tauto
    · rw [heven] at hx; simp only [Set.mem_sdiff, Set.mem_inter_iff] at hx ⊢; tauto
  exact seqPrec_rule_H _ (hsep.mono (seqFullUnion_seqInter_subset _ _)
    (seqFullUnion_seqInter_subset _ _))

/-- Fifth group of $\Theta$-precedence relations within a single block pair `I = J`. -/
theorem lem3_2_8_V {τ τ' : Set (Set Plane × Set Plane)} {d m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls τ τ' m' t' t₁') {t t₁ : Fin (2 * d) → Set Plane}
    (hτ : ∀ K : Fin (2 * d), (t K, t₁ K) ∈ τ) {I J : Fin d} (hIJ : I = J) :
    seqPrec (antiOrder (fun K ↦ t' (t K, t₁ K)))
      (thetaNeg t t₁ t₁' ⟨2 * I.val, by omega⟩) (thetaPos t t₁ t₁' ⟨2 * J.val, by omega⟩) ∧
    seqPrec (antiOrder (fun K ↦ t' (t K, t₁ K)))
      (thetaPos t t₁ t₁' ⟨2 * I.val + 1, by omega⟩)
      (thetaNeg t t₁ t₁' ⟨2 * J.val + 1, by omega⟩) := by
  subst hIJ; have hpop := (isOffspringOfSouls_iff.mp hoff).2.2.2.1; constructor
  · rw [thetaNeg_def, thetaPos_def, paritySign_two_mul, blockEmbed_one, blockEmbed_one]
    exact seqPrec_rule_J_pos (Nat.mul_mod_right 2 I.val)
      (isConsistentSoulSeq_iff.mp
        (hpop (t ⟨2 * I.val, by omega⟩, t₁ ⟨2 * I.val, by omega⟩) (hτ _)).isConsistentSoulSeq).2
  · rw [thetaPos_def, thetaNeg_def, paritySign_two_mul_add_one, blockEmbed_neg_one,
      blockEmbed_neg_one]
    exact seqPrec_rule_J_neg (by dsimp only; omega)
      (isConsistentSoulSeq_iff.mp
        (hpop (t ⟨2 * I.val + 1, by omega⟩, t₁ ⟨2 * I.val + 1, by omega⟩)
          (hτ _)).isConsistentSoulSeq).2

/-- Sixth group of $\Theta$-precedence relations when `I = J`. -/
theorem lem3_2_8_VI {d m' : ℕ} (t t₁ : Fin (2 * d) → Set Plane)
    (t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane) {I J : Fin d} (hIJ : I = J) :
    seqPrec (antiOrder (fun K ↦ t' (t K, t₁ K)))
      (thetaPos t t₁ t₁' ⟨2 * I.val + 1, by omega⟩) (thetaPos t t₁ t₁' ⟨2 * J.val, by omega⟩) := by
  subst hIJ; exact seqPrec_rule_G _ (cor3_2_5_E_lt (Fin.lt_def.mpr (by dsimp only; omega)) _ _)

/-- Seventh group of $\Theta$-precedence relations when `J < I`. -/
theorem lem3_2_8_VII {d m' : ℕ} (hm' : 0 < m') (t t₁ : Fin (2 * d) → Set Plane)
    (t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane) {I J : Fin d} (hIJ : J < I) :
    seqPrec (antiOrder (fun K ↦ t' (t K, t₁ K)))
      (seqAdd (thetaNeg t t₁ t₁' ⟨2 * I.val, by omega⟩)
        (thetaPos t t₁ t₁' ⟨2 * I.val + 1, by omega⟩))
      (seqAdd (thetaPos t t₁ t₁' ⟨2 * J.val, by omega⟩)
        (thetaNeg t t₁ t₁' ⟨2 * J.val + 1, by omega⟩)) := by
  have hJI : J.val < I.val := Fin.lt_def.mp hIJ
  have horth_J := (thetaPair_orth hm' t t₁ t₁' J).2
  rw [seqPrec_seqAdd_left_iff (thetaPair_orth hm' t t₁ t₁' I).1,
    seqPrec_seqAdd_right_iff horth_J, seqPrec_seqAdd_right_iff horth_J]
  have hg : ∀ {ε η : ℤ} {K L : Fin (2 * d)} (_ : L.val < K.val) (p q : Fin m' → Set Plane),
      seqPrec (antiOrder (fun P ↦ t' (t P, t₁ P))) (blockEmbed ε K p) (blockEmbed η L q) :=
    fun hLK p q ↦ seqPrec_rule_G _ (cor3_2_5_E_lt (Fin.lt_def.mpr hLK) q p)
  exact ⟨⟨hg (by dsimp only; omega) _ _, hg (by dsimp only; omega) _ _⟩,
    ⟨hg (by dsimp only; omega) _ _, hg (by dsimp only; omega) _ _⟩⟩

/-- Reverse-equivalence and strict-separation properties of $\Theta$-sequences. -/
theorem lem3_2_10 {τ τ' : Set (Set Plane × Set Plane)} {d m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls τ τ' m' t' t₁')
    {t t₁ : Fin (2 * d) → Set Plane} (hreg : IsRegularSoulSeq t t₁)
    (hτ : ∀ K : Fin (2 * d), (t K, t₁ K) ∈ τ) :
    (∀ I J : Fin d, t₁ ⟨2 * I.val + 1, by omega⟩ = t₁ ⟨2 * J.val, by omega⟩ →
      SeqRevEquiv (thetaPosOne t t₁ t₁' ⟨2 * I.val + 1, by omega⟩)
        (thetaPosOne t t₁ t₁' ⟨2 * J.val, by omega⟩)) ∧
    (∀ J : Fin d, SeqRevEquiv (thetaNeg t t₁ t₁' ⟨2 * J.val, by omega⟩)
      (thetaNeg t t₁ t₁' ⟨2 * J.val + 1, by omega⟩)) ∧
    (∀ (I : Fin d) (hI : I.val + 1 < d),
      SeqRevEquiv (thetaPosZero t t₁ t₁' ⟨2 * I.val + 1, by omega⟩)
        (thetaPosZero t t₁ t₁' ⟨2 * I.val + 2, by omega⟩)) ∧
    (∀ (I : Fin d) (hI : I.val + 1 < d),
      SeqStrictlySeparated (thetaPosOne t t₁ t₁' ⟨2 * I.val + 2, by omega⟩)
        (thetaPosZero t t₁ t₁' ⟨2 * I.val + 2, by omega⟩)) ∧
    (∀ I : Fin d, SeqStrictlySeparated (thetaPosZero t t₁ t₁' ⟨2 * I.val + 1, by omega⟩)
      (thetaPosOne t t₁ t₁' ⟨2 * I.val + 1, by omega⟩)) := by
  rcases isOffspringOfSouls_iff.mp hoff with ⟨_, _, _, _, hdust_all, hanti_all, _⟩
  refine ⟨fun I J heq ↦ ?_, fun J ↦ ?_, fun I hI ↦ ?_, fun I hI ↦ ?_, fun I ↦ ?_⟩
  · have hd := ((isDust_iff.mp hdust_all)
      (t ⟨2 * I.val + 1, by omega⟩, t₁ ⟨2 * I.val + 1, by omega⟩) (hτ _)).2.2.1
      (t ⟨2 * J.val, by omega⟩, t₁ ⟨2 * J.val, by omega⟩) (hτ _) heq
    rw [thetaPosOne_def, thetaPosOne_def, thetaPos_def, thetaPos_def, paritySign_two_mul_add_one,
      paritySign_two_mul, seqInter_blockEmbed_oddMask, seqInter_blockEmbed_oddMask,
      blockEmbed_neg_one, blockEmbed_one]
    exact (cor3_2_5_A hd.symm ⟨2 * J.val, by omega⟩ ⟨2 * I.val + 1, by omega⟩).symm
  · have ha := (isAntiDust_iff.mp hanti_all)
      (t ⟨2 * J.val, by omega⟩, t₁ ⟨2 * J.val, by omega⟩) (hτ _)
      (t ⟨2 * J.val + 1, by omega⟩, t₁ ⟨2 * J.val + 1, by omega⟩) (hτ _)
      (isRegularSoulSeq_pair_eq hreg (by omega : 2 * J.val + 1 < 2 * d))
    rw [thetaNeg_def, thetaNeg_def, paritySign_two_mul, paritySign_two_mul_add_one,
      blockEmbed_one, blockEmbed_neg_one]
    exact cor3_2_5_A ha ⟨2 * J.val, by omega⟩ ⟨2 * J.val + 1, by omega⟩
  · have hd := ((isDust_iff.mp hdust_all)
      (t ⟨2 * I.val + 1, by omega⟩, t₁ ⟨2 * I.val + 1, by omega⟩) (hτ _)).2.2.2
      (t ⟨2 * I.val + 2, by omega⟩, t₁ ⟨2 * I.val + 2, by omega⟩) (hτ _)
      (isRegularSoulSeq_core_eq hreg (by omega : 2 * I.val + 2 < 2 * d))
    have hp : paritySign (⟨2 * I.val + 2, by omega⟩ : Fin (2 * d)) = 1 := by
      rw [paritySign_def]; simp
    rw [thetaPosZero_def, thetaPosZero_def, thetaPos_def, thetaPos_def, paritySign_two_mul_add_one,
      hp, seqInter_blockEmbed_oddMask, seqInter_blockEmbed_oddMask, blockEmbed_neg_one,
      blockEmbed_one]
    exact (cor3_2_5_A hd.symm ⟨2 * I.val + 2, by omega⟩ ⟨2 * I.val + 1, by omega⟩).symm
  · have hd := ((isDust_iff.mp hdust_all)
      (t ⟨2 * I.val + 2, by omega⟩, t₁ ⟨2 * I.val + 2, by omega⟩) (hτ _)).2.1
    have hp : paritySign (⟨2 * I.val + 2, by omega⟩ : Fin (2 * d)) = 1 := by
      rw [paritySign_def]; simp
    rw [thetaPosOne_def, thetaPosZero_def, thetaPos_def, hp, seqInter_blockEmbed_oddMask,
      seqInter_blockEmbed_oddMask, blockEmbed_one, blockEmbed_one]
    exact cor3_2_5_B_pos hd (⟨2 * I.val + 2, by omega⟩ : Fin (2 * d))
  · have hd := ((isDust_iff.mp hdust_all)
      (t ⟨2 * I.val + 1, by omega⟩, t₁ ⟨2 * I.val + 1, by omega⟩) (hτ _)).2.1
    rw [thetaPosZero_def, thetaPosOne_def, thetaPos_def, paritySign_two_mul_add_one,
      seqInter_blockEmbed_oddMask, seqInter_blockEmbed_oddMask, blockEmbed_neg_one,
      blockEmbed_neg_one]
    exact cor3_2_5_B_neg hd (⟨2 * I.val + 1, by omega⟩ : Fin (2 * d))

/-- Right self-precedence criterion for an orthogonal sum. -/
theorem seqSelfPrec_of_seqAdd_right {N : ℕ} {r s₁ s₂ : Fin N → Set Plane}
    (hs : SeqOrthogonal s₁ s₂) (h1 : seqPrec (seqAdd r (seqAdd s₁ s₂)) r s₁)
    (h2 : seqPrec (seqAdd r (seqAdd s₁ s₂)) r s₂) : SeqSelfPrec r (seqAdd s₁ s₂) :=
  seqSelfPrec_iff.mpr ((seqPrec_seqAdd_right_iff hs).mpr ⟨h1, h2⟩)

/-- Left self-precedence criterion for an orthogonal sum. -/
theorem seqSelfPrec_of_seqAdd_left {N : ℕ} {r₁ r₂ s : Fin N → Set Plane}
    (hr : SeqOrthogonal r₁ r₂) (h1 : seqPrec (seqAdd (seqAdd r₁ r₂) s) r₁ s)
    (h2 : seqPrec (seqAdd (seqAdd r₁ r₂) s) r₂ s) : SeqSelfPrec (seqAdd r₁ r₂) s :=
  seqSelfPrec_iff.mpr ((seqPrec_seqAdd_left_iff hr).mpr ⟨h1, h2⟩)

/-- Reverse-equivalent sequences with `r < s` satisfy `r ≺_⊕ s`. -/
theorem lem3_2_11 {N : ℕ} {r s : Fin N → Set Plane}
    (hbefore : SeqBefore r s) (hrev : SeqRevEquiv r s) : SeqSelfPrec r s := by
  rw [seqSelfPrec_iff, seqPrec_iff_nonempty]; intro k l _ hrk hsl
  obtain ⟨e, hord, heq⟩ := seqRevEquiv_iff.mp hrev
  let a₀ : { i : Fin N // r i ≠ ∅ } := ⟨k, hrk⟩; let b₀ : { j : Fin N // s j ≠ ∅ } := ⟨l, hsl⟩
  rcases lt_trichotomy (e a₀) b₀ with hlt | heq_idx | hgt
  · refine Or.inr (Or.inr (Or.inl ?_))
    have hmem : (e a₀).1 ∈ Finset.Ioo k l := Finset.mem_Ioo.mpr
      ⟨(seqBefore_iff.mp hbefore) k (e a₀).1 hrk (e a₀).2, Subtype.mk_lt_mk.mp hlt⟩
    rw [heq a₀]
    exact fun _ hx ↦ Set.mem_iUnion₂.mpr
      ⟨(e a₀).1, hmem, (seqAdd_apply r s (e a₀).1).symm ▸ Set.mem_union_right _ hx⟩
  · exact Or.inl ((heq a₀).trans (congrArg (fun u : { j : Fin N // s j ≠ ∅ } ↦ s u.1) heq_idx))
  · refine Or.inr (Or.inr (Or.inr ?_))
    let a₁ := e.symm b₀; have ha₁_eq : e a₁ = b₀ := e.apply_symm_apply b₀
    have hmem : a₁.1 ∈ Finset.Ioo k l := Finset.mem_Ioo.mpr
      ⟨Subtype.mk_lt_mk.mp ((hord a₀ a₁).mpr (ha₁_eq ▸ hgt)),
        (seqBefore_iff.mp hbefore) a₁.1 l a₁.2 hsl⟩
    have hsl_eq : s l = r a₁.1 := by have h1 := heq a₁; rw [ha₁_eq] at h1; exact h1.symm
    rw [hsl_eq]
    exact fun _ hx ↦ Set.mem_iUnion₂.mpr
      ⟨a₁.1, hmem, (seqAdd_apply r s a₁.1).symm ▸ Set.mem_union_left _ hx⟩

/-- Self-precedence under right splitting with strict separation. -/
theorem lem3_2_12 {N : ℕ} {r s₁ s₂ : Fin N → Set Plane}
    (hbefore : SeqBefore r (seqAdd s₁ s₂)) (horth : SeqOrthogonal s₁ s₂)
    (hrev : SeqRevEquiv r s₁) (hsep : SeqStrictlySeparated s₂ s₁) :
    SeqSelfPrec r (seqAdd s₁ s₂) := by
  refine seqSelfPrec_of_seqAdd_right horth ?_ ?_
  · refine (seqSelfPrec_iff.mp
      (lem3_2_11 (seqBefore_iff.mpr fun k l hrk hs1 ↦ (seqBefore_iff.mp hbefore) k l hrk ?_)
        hrev)).mono_base fun i x hx ↦ ?_
    · rw [seqAdd_apply, (seqOrthogonal_iff.mp horth l).resolve_left hs1, Set.union_empty]; exact hs1
    · rw [seqAdd_apply] at hx ⊢
      exact hx.elim Or.inl fun h ↦ Or.inr ((seqAdd_apply s₁ s₂ i).symm ▸ Set.mem_union_left _ h)
  · rw [seqPrec_iff_nonempty]; intro k l _ hrk hs2
    obtain ⟨e, _, heq⟩ := seqRevEquiv_iff.mp hrev
    let l₁ : { j : Fin N // s₁ j ≠ ∅ } := e ⟨k, hrk⟩
    have hne_l₁ : l₁.1 ≠ l := fun h ↦ l₁.2 (h ▸ (seqOrthogonal_iff.mp horth l).resolve_right hs2)
    rcases lt_trichotomy l₁.1 l with hlt | heq_l | hgt
    · refine Or.inr (Or.inr (Or.inl ?_))
      have hmem : l₁.1 ∈ Finset.Ioo k l := Finset.mem_Ioo.mpr ⟨(seqBefore_iff.mp hbefore) k l₁.1 hrk
        (by rw [seqAdd_apply, (seqOrthogonal_iff.mp horth l₁.1).resolve_left l₁.2, Set.union_empty]
            exact l₁.2), hlt⟩
      rw [heq ⟨k, hrk⟩]
      exact fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨l₁.1, hmem, (seqAdd_apply r (seqAdd s₁ s₂) l₁.1).symm ▸
        Set.mem_union_right _ ((seqAdd_apply s₁ s₂ l₁.1).symm ▸ Set.mem_union_left _ hx)⟩
    · exact absurd heq_l hne_l₁
    · refine Or.inr (Or.inl ?_)
      rw [heq ⟨k, hrk⟩, areSeparated_comm]; exact (seqStrictlySeparated_iff.mp hsep) l l₁.1 hgt

/-- Self-precedence under left splitting with strict separation. -/
theorem lem3_2_13 {N : ℕ} {r₁ r₂ s : Fin N → Set Plane}
    (horth : SeqOrthogonal r₁ r₂) (hbefore : SeqBefore (seqAdd r₁ r₂) s)
    (hrev : SeqRevEquiv r₁ s) (hsep : SeqStrictlySeparated r₁ r₂) :
    SeqSelfPrec (seqAdd r₁ r₂) s := by
  refine seqSelfPrec_of_seqAdd_left horth ?_ ?_
  · refine (seqSelfPrec_iff.mp
      (lem3_2_11 (seqBefore_iff.mpr fun k l hr1 hsl ↦ (seqBefore_iff.mp hbefore) k l ?_ hsl)
        hrev)).mono_base fun i x hx ↦ ?_
    · rw [seqAdd_apply, (seqOrthogonal_iff.mp horth k).resolve_left hr1, Set.union_empty]; exact hr1
    · rw [seqAdd_apply] at hx ⊢
      exact hx.elim (fun h ↦ Or.inl ((seqAdd_apply r₁ r₂ i).symm ▸ Set.mem_union_left _ h)) Or.inr
  · rw [seqPrec_iff_nonempty]; intro k l _ hr2 hsl
    obtain ⟨e, _, heq⟩ := seqRevEquiv_iff.mp hrev
    let b₀ : { j : Fin N // s j ≠ ∅ } := ⟨l, hsl⟩
    let k₁ : { i : Fin N // r₁ i ≠ ∅ } := e.symm b₀
    have hk₁_eq : e k₁ = b₀ := e.apply_symm_apply b₀
    have hne_k₁ : k₁.1 ≠ k := fun h ↦ k₁.2 (h ▸ (seqOrthogonal_iff.mp horth k).resolve_right hr2)
    have hval : s l = r₁ k₁.1 := by have h1 := heq k₁; rw [hk₁_eq] at h1; exact h1.symm
    rcases lt_trichotomy k₁.1 k with hlt | heq_k | hgt
    · refine Or.inr (Or.inl ?_)
      rw [hval, areSeparated_comm]; exact (seqStrictlySeparated_iff.mp hsep) k₁.1 k hlt
    · exact absurd heq_k hne_k₁
    · refine Or.inr (Or.inr (Or.inr ?_))
      have hmem : k₁.1 ∈ Finset.Ioo k l := Finset.mem_Ioo.mpr ⟨hgt, (seqBefore_iff.mp hbefore) k₁.1
        l (by rw [seqAdd_apply, (seqOrthogonal_iff.mp horth k₁.1).resolve_left k₁.2,
              Set.union_empty]; exact k₁.2) hsl⟩
      rw [hval]
      exact fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨k₁.1, hmem,
        (seqAdd_apply (seqAdd r₁ r₂) s k₁.1).symm ▸
          Set.mem_union_left _ ((seqAdd_apply r₁ r₂ k₁.1).symm ▸ Set.mem_union_left _ hx)⟩

private theorem theta_block_subset_antiOrder {τ τ' : Set (Set Plane × Set Plane)} {M m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls τ τ' m' t' t₁') {t t₁ : Fin M → Set Plane}
    (hτ : ∀ K : Fin M, (t K, t₁ K) ∈ τ) (K : Fin M) (η : ℤ) (idx : Fin (M * m')) :
    blockEmbed (paritySign K) K (signedMask η (t₁' (t K, t₁ K))) idx ⊆
      antiOrder (fun L ↦ t' (t L, t₁ L)) idx := by
  have hpop := (isOffspringOfSouls_iff.mp hoff).2.2.2.1
  by_cases h_in : K.val * m' ≤ idx.val ∧ idx.val < (K.val + 1) * m'
  · obtain ⟨k, hidx⟩ := exists_block_idx K h_in
    rw [hidx, antiOrder_block_apply, paritySign_def]; split_ifs with hK
    · rw [blockEmbed_one, blockEmbedPos_apply_self, seqRevIter_of_even (Nat.even_iff.mpr hK)]
      exact (signedMask_subset η _ k).trans ((hpop (t K, t₁ K) (hτ K)).isSoulSeq.subset k)
    · rw [blockEmbed_neg_one, blockEmbedNeg_apply_self,
        seqRevIter_of_odd (Nat.odd_iff.mpr (by omega)), seqRev_apply]
      exact (signedMask_subset η _ k.rev).trans ((hpop (t K, t₁ K) (hτ K)).isSoulSeq.subset k.rev)
  · have hemp : blockEmbed (paritySign K) K (signedMask η (t₁' (t K, t₁ K))) idx = ∅ := by
      rw [blockEmbed_def]; split_ifs
      · exact blockEmbedPos_eq_empty_of_not_in_block K _ h_in
      · exact blockEmbedNeg_eq_empty_of_not_in_block K _ h_in
      · rfl
    rw [hemp]; exact Set.empty_subset _

private theorem thetaPos_subset_antiOrder {τ τ' : Set (Set Plane × Set Plane)} {M m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls τ τ' m' t' t₁') {t t₁ : Fin M → Set Plane}
    (hτ : ∀ K : Fin M, (t K, t₁ K) ∈ τ) (K : Fin M) (idx : Fin (M * m')) :
    thetaPos t t₁ t₁' K idx ⊆ antiOrder (fun L ↦ t' (t L, t₁ L)) idx := by
  simpa only [thetaPos_def, signedMask_one] using theta_block_subset_antiOrder hoff hτ K 1 idx

private theorem thetaNeg_subset_antiOrder {τ τ' : Set (Set Plane × Set Plane)} {M m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls τ τ' m' t' t₁') {t t₁ : Fin M → Set Plane}
    (hτ : ∀ K : Fin M, (t K, t₁ K) ∈ τ) (K : Fin M) (idx : Fin (M * m')) :
    thetaNeg t t₁ t₁' K idx ⊆ antiOrder (fun L ↦ t' (t L, t₁ L)) idx := by
  simpa only [thetaNeg_def, signedMask_neg_one] using
    theta_block_subset_antiOrder hoff hτ K (-1) idx

private theorem seqBefore_mono {N : ℕ} {r r' s s' : Fin N → Set Plane}
    (h : SeqBefore r s) (hr : ∀ i, r' i ⊆ r i) (hs : ∀ j, s' j ⊆ s j) : SeqBefore r' s' :=
  seqBefore_iff.mpr fun i j hi hj ↦ (seqBefore_iff.mp h) i j
    (fun h0 ↦ hi (Set.eq_empty_of_subset (hr i) h0)) (fun h0 ↦ hj (Set.eq_empty_of_subset (hs j)
      h0))

/-- Conditional $\Theta_1^1$-precedence when $t_1(2I+1) = t_1(2J)$ and $I + 2 \le J$. -/
theorem lem3_2_9_alpha {τ τ' : Set (Set Plane × Set Plane)} {d m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls τ τ' m' t' t₁')
    {t t₁ : Fin (2 * d) → Set Plane} (hreg : IsRegularSoulSeq t t₁)
    (hτ : ∀ K : Fin (2 * d), (t K, t₁ K) ∈ τ) {I J : Fin d} (hIJ : I.val + 2 ≤ J.val)
    (heq : t₁ ⟨2 * I.val + 1, by omega⟩ = t₁ ⟨2 * J.val, by omega⟩) :
    seqPrec (antiOrder (fun K ↦ t' (t K, t₁ K)))
      (thetaPosOne t t₁ t₁' ⟨2 * I.val + 1, by omega⟩)
      (thetaPosOne t t₁ t₁' ⟨2 * J.val, by omega⟩) := by
  have hbefore : SeqBefore (thetaPosOne t t₁ t₁' ⟨2 * I.val + 1, by omega⟩)
      (thetaPosOne t t₁ t₁' ⟨2 * J.val, by omega⟩) :=
    seqBefore_mono (cor3_2_5_E_lt (Fin.lt_def.mpr (by dsimp only; omega)) _ _)
      (seqInter_subset_right _ _) (seqInter_subset_right _ _)
  refine (seqSelfPrec_iff.mp (lem3_2_11 hbefore ((lem3_2_10 hoff hreg hτ).1 I J heq))).mono_base
    fun idx x hx ↦ ?_
  rw [seqAdd_apply] at hx
  exact hx.elim
    (fun h ↦ thetaPos_subset_antiOrder hoff hτ _ idx (seqInter_subset_right _ _ idx h))
    (fun h ↦ thetaPos_subset_antiOrder hoff hτ _ idx (seqInter_subset_right _ _ idx h))

/-- Diagonal $\Theta_{-1}$-precedence when $I = J$. -/
theorem lem3_2_9_beta {τ τ' : Set (Set Plane × Set Plane)} {d m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls τ τ' m' t' t₁')
    {t t₁ : Fin (2 * d) → Set Plane} (hreg : IsRegularSoulSeq t t₁)
    (hτ : ∀ K : Fin (2 * d), (t K, t₁ K) ∈ τ) {I J : Fin d} (hIJ : I = J) :
    seqPrec (antiOrder (fun K ↦ t' (t K, t₁ K)))
      (thetaNeg t t₁ t₁' ⟨2 * I.val, by omega⟩) (thetaNeg t t₁ t₁' ⟨2 * J.val + 1, by omega⟩) := by
  subst hIJ
  refine (seqSelfPrec_iff.mp
    (lem3_2_11 (cor3_2_5_E_lt (Fin.lt_def.mpr (by dsimp only; omega)) _ _)
      ((lem3_2_10 hoff hreg hτ).2.1 I))).mono_base fun idx x hx ↦ ?_
  rw [seqAdd_apply] at hx
  exact hx.elim (fun h ↦ thetaNeg_subset_antiOrder hoff hτ _ idx h)
    (fun h ↦ thetaNeg_subset_antiOrder hoff hτ _ idx h)

/-- Adjacent-block $\Theta_1^0 \prec \Theta_1$ precedence when $J = I + 1$. -/
theorem lem3_2_9_gamma {τ τ' : Set (Set Plane × Set Plane)} {d m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls τ τ' m' t' t₁')
    {t t₁ : Fin (2 * d) → Set Plane} (hreg : IsRegularSoulSeq t t₁)
    (hτ : ∀ K : Fin (2 * d), (t K, t₁ K) ∈ τ) {I J : Fin d} (hIJ : J.val = I.val + 1) :
    seqPrec (antiOrder (fun K ↦ t' (t K, t₁ K)))
      (thetaPosZero t t₁ t₁' ⟨2 * I.val + 1, by omega⟩)
      (thetaPos t t₁ t₁' ⟨2 * J.val, by omega⟩) := by
  have hI : I.val + 1 < d := by omega
  have hJ_idx : (⟨2 * J.val, by omega⟩ : Fin (2 * d)) = ⟨2 * I.val + 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hJ_idx, thetaPos_eq_seqAdd hoff hτ ⟨2 * I.val + 2, by omega⟩]
  have h10 := lem3_2_10 hoff hreg hτ
  have hbefore : SeqBefore (thetaPosZero t t₁ t₁' ⟨2 * I.val + 1, by omega⟩)
      (seqAdd (thetaPosZero t t₁ t₁' ⟨2 * I.val + 2, by omega⟩)
        (thetaPosOne t t₁ t₁' ⟨2 * I.val + 2, by omega⟩)) := by
    rw [← thetaPos_eq_seqAdd hoff hτ ⟨2 * I.val + 2, by omega⟩]
    exact seqBefore_mono (cor3_2_5_E_lt (Fin.lt_def.mpr (by dsimp only; omega)) _ _)
      (seqInter_subset_right _ _) (fun _ ↦ Set.Subset.rfl)
  refine (seqSelfPrec_iff.mp (lem3_2_12 hbefore (thetaPosZero_orthogonal_thetaPosOne hoff hτ _)
    (h10.2.2.1 I hI) (h10.2.2.2.1 I hI))).mono_base fun idx x hx ↦ ?_
  rw [seqAdd_apply, seqAdd_apply] at hx
  rcases hx with h | h | h <;>
    exact thetaPos_subset_antiOrder hoff hτ _ idx (seqInter_subset_right _ _ idx h)

/-- Adjacent-block $\Theta_1 \prec \Theta_1^0$ precedence when $J = I + 1$. -/
theorem lem3_2_9_delta {τ τ' : Set (Set Plane × Set Plane)} {d m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls τ τ' m' t' t₁')
    {t t₁ : Fin (2 * d) → Set Plane} (hreg : IsRegularSoulSeq t t₁)
    (hτ : ∀ K : Fin (2 * d), (t K, t₁ K) ∈ τ) {I J : Fin d} (hIJ : J.val = I.val + 1) :
    seqPrec (antiOrder (fun K ↦ t' (t K, t₁ K)))
      (thetaPos t t₁ t₁' ⟨2 * I.val + 1, by omega⟩)
      (thetaPosZero t t₁ t₁' ⟨2 * J.val, by omega⟩) := by
  have hI : I.val + 1 < d := by omega
  have hJ_idx : (⟨2 * J.val, by omega⟩ : Fin (2 * d)) = ⟨2 * I.val + 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hJ_idx, thetaPos_eq_seqAdd hoff hτ ⟨2 * I.val + 1, by omega⟩]
  have h10 := lem3_2_10 hoff hreg hτ
  have hbefore : SeqBefore
      (seqAdd (thetaPosZero t t₁ t₁' ⟨2 * I.val + 1, by omega⟩)
        (thetaPosOne t t₁ t₁' ⟨2 * I.val + 1, by omega⟩))
      (thetaPosZero t t₁ t₁' ⟨2 * I.val + 2, by omega⟩) := by
    rw [← thetaPos_eq_seqAdd hoff hτ ⟨2 * I.val + 1, by omega⟩]
    exact seqBefore_mono (cor3_2_5_E_lt (Fin.lt_def.mpr (by dsimp only; omega)) _ _)
      (fun _ ↦ Set.Subset.rfl) (seqInter_subset_right _ _)
  refine (seqSelfPrec_iff.mp (lem3_2_13 (thetaPosZero_orthogonal_thetaPosOne hoff hτ _) hbefore
    (h10.2.2.1 I hI) (h10.2.2.2.2 I))).mono_base fun idx x hx ↦ ?_
  rw [seqAdd_apply, seqAdd_apply] at hx
  rcases hx with (h | h) | h <;>
    exact thetaPos_subset_antiOrder hoff hτ _ idx (seqInter_subset_right _ _ idx h)

private theorem isConsistentSoulSeq_antiOrder_even {τ τ' : Set (Set Plane × Set Plane)}
    {d m' : ℕ} {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls τ τ' m' t' t₁')
    {t t₁ : Fin (2 * d) → Set Plane} (hpop : IsSoulPopulation t t₁)
    (hτ : ∀ K : Fin (2 * d), (t K, t₁ K) ∈ τ) :
    IsConsistentSoulSeq (antiOrder (fun K ↦ t' (t K, t₁ K)))
      (antiOrder (fun K ↦ t₁' (t K, t₁ K))) := by
  rcases isOffspringOfSouls_iff.mp hoff with ⟨hm', hm'_even, _⟩
  have hregA := (isRegularSoulSeq_antiOrder hoff hpop.isRegularSoulSeq hτ).1
  rw [isConsistentSoulSeq_antiOrder_iff hm' hm'_even hregA.isSoulSeq]
  intro I J
  have horth_I := (thetaPair_orth hm' t t₁ t₁' I).1
  have horth_J := (thetaPair_orth hm' t t₁ t₁' J).2
  rcases lt_trichotomy I.val J.val with hlt | heq | hgt
  · have hI2 := (lem3_2_8_I hoff hpop hτ (Fin.lt_def.mpr hlt)).2
    rw [seqPrec_seqAdd_left_iff horth_I] at hI2
    rw [seqPrec_seqAdd_left_iff horth_I]
    refine ⟨(lem3_2_8_I hoff hpop hτ (Fin.lt_def.mpr hlt)).1, ?_⟩
    rw [seqPrec_seqAdd_right_iff horth_J]; refine ⟨?_, hI2.2⟩
    rw [thetaPos_eq_seqAdd hoff hτ ⟨2 * I.val + 1, by omega⟩,
      seqPrec_seqAdd_left_iff (thetaPosZero_orthogonal_thetaPosOne hoff hτ _)]
    by_cases hadj : J.val = I.val + 1
    · refine ⟨lem3_2_9_gamma hoff hpop.isRegularSoulSeq hτ hadj, ?_⟩
      rw [thetaPos_eq_seqAdd hoff hτ ⟨2 * J.val, by omega⟩,
        seqPrec_seqAdd_right_iff (thetaPosZero_orthogonal_thetaPosOne hoff hτ _)]
      refine ⟨?_, lem3_2_8_IV hoff hpop hadj⟩
      have hdelta := lem3_2_9_delta hoff hpop.isRegularSoulSeq hτ hadj
      rw [thetaPos_eq_seqAdd hoff hτ ⟨2 * I.val + 1, by omega⟩,
        seqPrec_seqAdd_left_iff (thetaPosZero_orthogonal_thetaPosOne hoff hτ _)] at hdelta
      exact hdelta.2
    · have hgap : I.val + 2 ≤ J.val := by omega
      have hII1 := (lem3_2_8_II hoff hpop hτ hgap).1
      rw [seqPrec_seqAdd_right_iff horth_J] at hII1
      refine ⟨hII1.1, ?_⟩
      rw [thetaPos_eq_seqAdd hoff hτ ⟨2 * J.val, by omega⟩,
        seqPrec_seqAdd_right_iff (thetaPosZero_orthogonal_thetaPosOne hoff hτ _)]
      refine ⟨?_, ?_⟩
      · have hII2 := (lem3_2_8_II hoff hpop hτ hgap).2
        rw [seqPrec_seqAdd_left_iff horth_I,
          thetaPos_eq_seqAdd hoff hτ ⟨2 * I.val + 1, by omega⟩,
          seqPrec_seqAdd_left_iff (thetaPosZero_orthogonal_thetaPosOne hoff hτ _)] at hII2
        exact hII2.2.2
      · by_cases ht1_eq : t₁ ⟨2 * I.val + 1, by omega⟩ = t₁ ⟨2 * J.val, by omega⟩
        · exact lem3_2_9_alpha hoff hpop.isRegularSoulSeq hτ hgap ht1_eq
        · exact lem3_2_8_III hoff hpop hτ hgap ht1_eq
  · have hIJ : I = J := Fin.ext heq
    rw [seqPrec_seqAdd_left_iff horth_I, seqPrec_seqAdd_right_iff horth_J,
      seqPrec_seqAdd_right_iff horth_J]
    exact ⟨⟨(lem3_2_8_V hoff hτ hIJ).1, lem3_2_9_beta hoff hpop.isRegularSoulSeq hτ hIJ⟩,
      ⟨lem3_2_8_VI t t₁ t' t₁' hIJ, (lem3_2_8_V hoff hτ hIJ).2⟩⟩
  · exact lem3_2_8_VII hm' t t₁ t' t₁' (Fin.lt_def.mpr hgt)

private theorem antiOrder_comp_cast {α : Type*} {M₁ M₂ m' : ℕ} (h : M₁ = M₂)
    (a : Fin M₁ → Fin m' → α) (idx : Fin (M₂ * m')) :
    antiOrder (fun K : Fin M₂ ↦ a (Fin.cast h.symm K)) idx =
      antiOrder a (Fin.cast (congrArg (· * m') h.symm) idx) := by subst h; rfl

private theorem isRegularSoulSeq_cast {M₁ M₂ : ℕ} (h : M₁ = M₂) {t t₁ : Fin M₁ → Set Plane}
    (hreg : IsRegularSoulSeq t t₁) :
    IsRegularSoulSeq (fun i : Fin M₂ ↦ t (Fin.cast h.symm i))
      (fun i : Fin M₂ ↦ t₁ (Fin.cast h.symm i)) := by subst h; exact hreg

private theorem isConsistentSoulSeq_cast {M₁ M₂ : ℕ} (h : M₁ = M₂) {t t₁ : Fin M₁ → Set Plane}
    (hcons : IsConsistentSoulSeq t t₁) :
    IsConsistentSoulSeq (fun i : Fin M₂ ↦ t (Fin.cast h.symm i))
      (fun i : Fin M₂ ↦ t₁ (Fin.cast h.symm i)) := by subst h; exact hcons

/-! ### 2. Main theorem: offspring anti-order is a soul population -/

/-- If `⟨t', t₁'⟩` is an offspring of souls of length `m'` on `τ` in `τ'` and
`((t(K), t₁(K)); 0 ≤ K < M)` is a population of souls in `τ`, then the anti-order sequence
`⟨t^A, t₁^A⟩` lies in `τ'`, forms a population of souls, and recovers every parent base `t(K)` as
the union of its `K`-th block. -/
theorem isSoulPopulation_antiOrder {τ τ' : Set (Set Plane × Set Plane)} {M m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls τ τ' m' t' t₁')
    {t t₁ : Fin M → Set Plane} (hpop : IsSoulPopulation t t₁)
    (hτ : ∀ K : Fin M, (t K, t₁ K) ∈ τ) :
    (∀ idx : Fin (M * m'),
      (antiOrder (fun K ↦ t' (t K, t₁ K)) idx, antiOrder (fun K ↦ t₁' (t K, t₁ K)) idx) ∈ τ') ∧
    IsSoulPopulation (antiOrder (fun K ↦ t' (t K, t₁ K)))
      (antiOrder (fun K ↦ t₁' (t K, t₁ K))) ∧
    ∀ K : Fin M, t K = seqUnion (antiOrder (fun L ↦ t' (t L, t₁ L)))
      ⟨K.val * m', block_start_lt (isOffspringOfSouls_iff.mp hoff).1 K⟩
      ⟨(K.val + 1) * m' - 1, block_end_lt (isOffspringOfSouls_iff.mp hoff).1 K⟩ := by
  obtain ⟨hregA, hblock⟩ := isRegularSoulSeq_antiOrder hoff hpop.isRegularSoulSeq hτ
  obtain ⟨d, hd⟩ := hpop.isRegularSoulSeq.even
  have hm_eq : 2 * d = M := by omega
  let t2 : Fin (2 * d) → Set Plane := fun K ↦ t (Fin.cast hm_eq K)
  let t₁2 : Fin (2 * d) → Set Plane := fun K ↦ t₁ (Fin.cast hm_eq K)
  have hpop2 : IsSoulPopulation t2 t₁2 := isSoulPopulation_iff.mpr
    ⟨isRegularSoulSeq_cast hm_eq.symm hpop.isRegularSoulSeq,
      isConsistentSoulSeq_cast hm_eq.symm hpop.isConsistentSoulSeq⟩
  have hcons_cast := isConsistentSoulSeq_cast (congrArg (· * m') hm_eq)
    (isConsistentSoulSeq_antiOrder_even hoff hpop2 (fun K ↦ hτ (Fin.cast hm_eq K)))
  have heq_a : (fun idx : Fin (M * m') ↦
      antiOrder (fun K : Fin (2 * d) ↦ t' (t2 K, t₁2 K))
        (Fin.cast (congrArg (· * m') hm_eq).symm idx)) =
      antiOrder (fun K ↦ t' (t K, t₁ K)) :=
    funext fun idx ↦ (antiOrder_comp_cast hm_eq (fun K : Fin (2 * d) ↦ t' (t2 K, t₁2 K)) idx).symm
  have heq_b : (fun idx : Fin (M * m') ↦
      antiOrder (fun K : Fin (2 * d) ↦ t₁' (t2 K, t₁2 K))
        (Fin.cast (congrArg (· * m') hm_eq).symm idx)) =
      antiOrder (fun K ↦ t₁' (t K, t₁ K)) :=
    funext fun idx ↦ (antiOrder_comp_cast hm_eq (fun K : Fin (2 * d) ↦ t₁' (t2 K, t₁2 K)) idx).symm
  rw [heq_a, heq_b] at hcons_cast
  exact ⟨antiOrder_mem_target hoff hτ, isSoulPopulation_iff.mpr ⟨hregA, hcons_cast⟩,
    fun K ↦ (hblock K).symm⟩

/-! ### 3. Genuine-carrier counterexamples to Section 3.2 notational slips -/

/-- Counterexample on `Plane` showing that replacing support orthogonality
`r(i) = ∅ ∨ s(i) = ∅` by pointwise disjointness `r(i) ∩ s(i) = ∅` falsifies both the
additivity rule (`seqPrec base r (seqAdd s₁ s₂) → seqPrec base r s₁`) and the
self-precedence lemma for split right sequences. -/
theorem errata_pointwiseDisjoint_refutes_additivity_and_lem3_2_12 :
    ∃ (base r r' s₁ s₂ : Fin 3 → Set Plane),
      SeqPointwiseDisjoint s₁ s₂ ∧
      seqPrec base r' (seqAdd s₁ s₂) ∧ ¬ seqPrec base r' s₁ ∧
      SeqBefore r (seqAdd s₁ s₂) ∧ SeqRevEquiv r s₁ ∧ SeqStrictlySeparated s₂ s₁ ∧
      ¬ SeqSelfPrec r (seqAdd s₁ s₂) := by
  let T : Set Plane := Metric.closedBall (pt 0 0) 2
  let A : Set Plane := T ∩ { p : Plane | p 0 ≤ 0 }
  let B : Set Plane := T ∩ { p : Plane | 0 < p 0 }
  let base : Fin 3 → Set Plane := fun _ ↦ ∅
  let r : Fin 3 → Set Plane := fun i ↦ if i.val = 0 then A else ∅
  let r' : Fin 3 → Set Plane := fun i ↦ if i.val = 0 then A ∪ B else ∅
  let s₁ : Fin 3 → Set Plane := fun i ↦ if i.val = 2 then A else ∅
  let s₂ : Fin 3 → Set Plane := fun i ↦ if i.val = 2 then B else ∅
  have hAB_disj : A ∩ B = ∅ := by
    ext p
    simp only [A, B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hp0⟩, ⟨_, hp1⟩⟩; linarith
  have hp0_mem : pt 0 0 ∈ A :=
    ⟨by rw [Metric.mem_closedBall, dist_self]; norm_num, by change pt 0 0 0 ≤ 0; rw [pt_zero]⟩
  have hp1_mem : pt 1 0 ∈ B := by
    refine ⟨?_, by change (0 : ℝ) < pt 1 0 0; rw [pt_zero]; norm_num⟩
    rw [Metric.mem_closedBall, pt_zero_zero, dist_eq_norm, sub_zero]
    have hnorm : ‖pt 1 0‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_pt]; norm_num)
    linarith
  have hnot_eq : A ≠ A ∪ B := fun h ↦ by
    have h1 : pt 1 0 ∈ A := h ▸ Set.mem_union_right A hp1_mem
    have hle : pt 1 0 0 ≤ 0 := h1.2; rw [pt_zero] at hle; linarith
  have hnot_sep_AB : ¬ AreSeparated A (A ∪ B) := fun hsep ↦
    Set.disjoint_left.mp hsep.disjoint hp0_mem (Set.mem_union_left B hp0_mem)
  refine ⟨base, r, r', s₁, s₂, seqPointwiseDisjoint_iff.mpr fun i ↦ ?_,
    seqPrec_iff.mpr fun k l hkl ↦ ?_, ?_, seqBefore_iff.mpr fun i j hi hj ↦ ?_, ?_,
    seqStrictlySeparated_iff.mpr fun k l hkl ↦ ?_, ?_⟩
  · fin_cases i <;> simp [s₁, s₂, hAB_disj]
  · fin_cases k <;> fin_cases l <;>
      first
      | exact absurd hkl (by decide)
      | exact Or.inl (by rw [seqAdd_apply]; rfl)
      | exact Or.inr (Or.inl (by rw [seqAdd_apply]; exact areSeparated_empty_left _))
      | exact Or.inr (Or.inl (by rw [seqAdd_apply]; simp [s₁, s₂]))
  · intro hprec
    have h02 := (seqPrec_iff.mp hprec) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
    have hr'0 : r' ⟨0, by decide⟩ = A ∪ B := rfl
    have hs₁2 : s₁ ⟨2, by decide⟩ = A := rfl
    have hiU : (⋃ i ∈ Finset.Ioo (⟨0, by decide⟩ : Fin 3) ⟨2, by decide⟩, base i) = ∅ := by
      simp [base]
    rw [hr'0, hs₁2, hiU] at h02
    rcases h02 with heq | hsep | hsub1 | hsub2
    · exact hnot_eq heq.symm
    · exact hnot_sep_AB hsep.symm
    · exact False.elim (hsub1 (Set.mem_union_left B hp0_mem))
    · exact False.elim (hsub2 hp0_mem)
  · fin_cases i <;> fin_cases j <;> simp [r, s₁, s₂, seqAdd_apply] at hi hj ⊢
  · let a0 : { i : Fin 3 // r i ≠ ∅ } := ⟨⟨0, by decide⟩, fun h ↦ by
      have : pt 0 0 ∈ (∅ : Set Plane) := h ▸ hp0_mem; exact this⟩
    let b2 : { j : Fin 3 // s₁ j ≠ ∅ } := ⟨⟨2, by decide⟩, fun h ↦ by
      have : pt 0 0 ∈ (∅ : Set Plane) := h ▸ hp0_mem; exact this⟩
    have hl : ∀ u : { i : Fin 3 // r i ≠ ∅ }, a0 = u := fun ⟨i, hi⟩ ↦ by
      fin_cases i; · rfl
      all_goals exact absurd rfl hi
    have hr : ∀ v : { j : Fin 3 // s₁ j ≠ ∅ }, b2 = v := fun ⟨j, hj⟩ ↦ by
      fin_cases j
      · exact absurd rfl hj
      · exact absurd rfl hj
      · rfl
    refine seqRevEquiv_iff.mpr ⟨⟨fun _ ↦ b2, fun _ ↦ a0, hl, hr⟩, ?_, ?_⟩
    · rintro ⟨ix, hix⟩ ⟨iy, hiy⟩; fin_cases ix <;> fin_cases iy <;> simp [r] at hix hiy ⊢
    · rintro ⟨ix, hix⟩; fin_cases ix; · rfl
      all_goals exact absurd rfl hix
  · fin_cases k <;> fin_cases l <;>
      first | exact absurd hkl (by decide) | exact areSeparated_empty_left _
  · intro hself
    have h02 :=
      (seqPrec_iff.mp (seqSelfPrec_iff.mp hself)) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
    have hr0 : r ⟨0, by decide⟩ = A := rfl
    have hs2 : seqAdd s₁ s₂ ⟨2, by decide⟩ = A ∪ B := by rw [seqAdd_apply]; rfl
    have hiU : (⋃ i ∈ Finset.Ioo (⟨0, by decide⟩ : Fin 3) ⟨2, by decide⟩,
        seqAdd r (seqAdd s₁ s₂) i) = ∅ := by
      ext x; simp only [Set.mem_iUnion, Finset.mem_Ioo, Fin.lt_def, seqAdd_apply, Set.mem_union,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, ⟨h1, h2⟩, hx⟩
      have hi_eq : i = ⟨1, by decide⟩ := Fin.ext (by dsimp only; omega)
      subst hi_eq; simp [r, s₁, s₂] at hx
    rw [hr0, hs2, hiU] at h02
    rcases h02 with heq | hsep | hsub1 | hsub2
    · exact hnot_eq heq
    · exact hnot_sep_AB hsep
    · exact False.elim (hsub1 hp0_mem)
    · exact False.elim (hsub2 (Set.mem_union_left B hp0_mem))

/-- Counterexample on `Plane` showing that evaluating a dust family at the diagonal pair
`(t, t)` leaves `allSouls` (`t \ t = ∅ ∉ compactConvexBodies`) and fails the core invariance
condition when `s` is extended by `∅` outside `allSouls`. -/
theorem errata_diagonal_dust_refutes_df3_2_1_item4 :
    ∃ (p : Set Plane × Set Plane) (s : (Set Plane × Set Plane) → Fin 2 → Set Plane),
      p ∈ allSouls ∧ (p.1, p.1) ∉ allSouls ∧ IsDust {p} s ∧
      ¬ SeqEquiv (seqInter (p.1 \ p.2) (s p)) (seqInter (p.1 \ p.2) (s (p.1, p.1))) := by
  classical
  let T : Set Plane := Metric.closedBall (pt 0 0) 1
  have hT : T ∈ compactConvexBodies := closedBall_mem_compactConvexBodies (pt 0 0) zero_lt_one
  let p : Set Plane × Set Plane := (T, ∅)
  let s : (Set Plane × Set Plane) → Fin 2 → Set Plane :=
    fun q ↦ if q = p then (fun _ ↦ T) else (fun _ ↦ ∅)
  have hp_soul : p ∈ allSouls :=
    mem_allSouls_iff.mpr (isSoul_iff.mpr ⟨Set.empty_subset T, hT, by simpa [p] using hT⟩)
  have hdiag_not_soul : (p.1, p.1) ∉ allSouls := by
    rw [mem_allSouls_iff, isSoul_iff, Set.sdiff_self]
    rintro ⟨_, _, hemp⟩; exact (nonempty_of_mem_compactConvexBodies hemp).ne_empty rfl
  have hne_diag : (p.1, p.1) ≠ p := fun h ↦
    (nonempty_of_mem_compactConvexBodies hT).ne_empty (congrArg Prod.snd h)
  refine ⟨p, s, hp_soul, hdiag_not_soul, isDust_iff.mpr fun q hq ↦ ?_, fun heq ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at hq; subst hq
    refine ⟨seqOrthogonal_iff.mpr fun _ ↦ Or.inl (by simp [p, seqInter_apply]),
      seqStrictlySeparated_iff.mpr fun _ _ _ ↦ ?_,
      fun r hr _ ↦ ?_, fun r hr _ ↦ ?_⟩
    · rw [seqInter_apply, show p.2 = ∅ from rfl, Set.empty_inter]; exact areSeparated_empty_left _
    · rw [Set.mem_singleton_iff] at hr; subst hr; exact SeqEquiv.refl _
    · rw [Set.mem_singleton_iff] at hr; subst hr; exact SeqEquiv.refl _
  · obtain ⟨e, _⟩ := seqEquiv_iff_orderIso.mp heq
    have h0_ne : seqInter (p.1 \ p.2) (s p) ⟨0, by decide⟩ ≠ ∅ := by
      rw [seqInter_apply]
      change p.1 \ p.2 ∩ (if p = p then (fun _ : Fin 2 ↦ T) else (fun _ : Fin 2 ↦ ∅))
        ⟨0, by decide⟩ ≠ ∅
      simp only [↓reduceIte, show p.1 \ p.2 = T by simp [p], Set.inter_self]
      exact (nonempty_of_mem_compactConvexBodies hT).ne_empty
    have h_emp : seqInter (p.1 \ p.2) (s (p.1, p.1)) (e ⟨⟨0, by decide⟩, h0_ne⟩).1 = ∅ := by
      rw [seqInter_apply]
      change p.1 \ p.2 ∩ (if (p.1, p.1) = p then (fun _ : Fin 2 ↦ T) else (fun _ : Fin 2 ↦ ∅))
        _ = ∅
      simp only [hne_diag, ↓reduceIte, Set.inter_empty]
    exact (e ⟨⟨0, by decide⟩, h0_ne⟩).2 h_emp

end Papers.arxiv_2407_03016
