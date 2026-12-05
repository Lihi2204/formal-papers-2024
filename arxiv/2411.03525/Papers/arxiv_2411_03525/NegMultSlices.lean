module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gedeana Pantoja da Silva, Alexandre
   Casassola Gonçalves, Ferreira da Silva Rafael, "On the Calculus of the Spectrum of the
   Laplacian for functions in Lens Spaces", arXiv:2411.03525, https://arxiv.org/abs/2411.03525.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03525.CongruenceLattice
public import Mathlib.Data.Fin.VecNotation

/-!
# Negative-Multiple Slices and Disjoint Partition of Norm Slices

This module formalizes the second half of Section 2 (*Preliminaries and Notation*, lines 130–181)
of Gedeana Pantoja da Silva, Alexandre Casassola Gonçalves, and Ferreira da Silva Rafael, *"On the
Calculus of the spectrum of the Laplacian for functions in Lens Spaces"* (`arXiv:2411.03525`,
2025-03-12 revision), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_03525.negMultIndices`, `Papers.arxiv_2411_03525.omegaNegSliceFinset`,
  `Papers.arxiv_2411_03525.fullNegMultIndices`,
  `Papers.arxiv_2411_03525.fullOmegaNegSliceFinset`: the negative-$p$-multiple index support
  $N(x) = \{i \in M : x_i < 0 \text{ and } p \mid x_i\}$ and slices $\Omega_N(M, h)$.
- `Papers.arxiv_2411_03525.disjoint_boundedSliceFinset`,
  `Papers.arxiv_2411_03525.boundedSliceFinset_inter_eq_empty`: disjointness of $C(U, k + t p)$ and
  $C(U, k + t' p)$ for $0 < p$ and $t \neq t'$.
- `Papers.arxiv_2411_03525.disjoint_omegaNegSliceFinset`,
  `Papers.arxiv_2411_03525.omegaNegSliceFinset_inter_eq_empty`: disjointness of $\Omega_N(h)$ and
  $\Omega_{N'}(h)$ for $N \neq N'$.
- `Papers.arxiv_2411_03525.exists_mem_omegaNegSliceFinset`,
  `Papers.arxiv_2411_03525.existsUnique_mem_omegaNegSliceFinset`: unique membership of every
  $x \in \Omega(M, k + n p)$ in $\Omega_N(k + n p)$.
- `Papers.arxiv_2411_03525.pairwiseDisjoint_omegaNegSliceFinset`,
  `Papers.arxiv_2411_03525.omegaFinset_univ_eq_biUnion_omegaNegSliceFinset`,
  `Papers.arxiv_2411_03525.omegaFinset_univ_eq_biUnion_omegaNegSliceFinset_mod_add_div`,
  `Papers.arxiv_2411_03525.totalCongruenceCount_eq_sum_card_omegaNegSliceFinset`: the
  disjoint-union decomposition $\Omega(M, k + n p) = \bigsqcup_{N \subseteq M} \Omega_N(k + n p)$
  and its cardinality identity.
- `Papers.arxiv_2411_03525.gammaCoeff_three_one_one_zero`,
  `Papers.arxiv_2411_03525.gammaCoeff_three_one_one_three`,
  `Papers.arxiv_2411_03525.totalCongruenceCount_three_one_one_three`: concrete benchmark
  evaluations on $L(3; 1, 1)$ separating $\gamma(M, 3) = 4$ from $N_{\mathcal{L}}(3) = 8$.

## Source correspondence

- Source file: `article-Gede-v5_4-3-2025.tex` (Section 2, lines
  130–181).
- Negative-$p$-multiple slices $\Omega_N(k + n p)$ (Eq. (7), lines 130–138): `negMultIndices`,
  `omegaNegSliceFinset`, `fullNegMultIndices`, `fullOmegaNegSliceFinset`.
- Unlabelled Claim 1 (line 141): `disjoint_boundedSliceFinset`,
  `boundedSliceFinset_inter_eq_empty`.
- Claim 2 (`\label{afirm-1}`, line 147): `disjoint_omegaNegSliceFinset`,
  `omegaNegSliceFinset_inter_eq_empty`.
- Claim 3 (`\label{afirm-2}`, line 159): `exists_mem_omegaNegSliceFinset`,
  `existsUnique_mem_omegaNegSliceFinset`.
- Proposition 2.2 (`\label{prop7}`, line 171): `pairwiseDisjoint_omegaNegSliceFinset`,
  `omegaFinset_univ_eq_biUnion_omegaNegSliceFinset_mod_add_div`,
  `omegaFinset_univ_eq_biUnion_omegaNegSliceFinset`,
  `totalCongruenceCount_eq_sum_card_omegaNegSliceFinset`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_03525

/-! ### Negative-$p$-multiple slices $\Omega_N(k + n p)$ -/

section NegMultSlices

/-- The subset of ambient indices $i \in M$ at which $x_i$ is a negative integer multiple of $p$,
defined for `x : ↥(Finset.univ : Finset (Fin m)) → ℤ`. -/
def negMultIndices (p : ℕ) {m : ℕ} (x : ↥(Finset.univ : Finset (Fin m)) → ℤ) :
    Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦
    x ⟨i, Finset.mem_univ i⟩ < 0 ∧ (p : ℤ) ∣ x ⟨i, Finset.mem_univ i⟩

/-- Definitional unfolding of `negMultIndices`. -/
theorem negMultIndices_def (p : ℕ) {m : ℕ} (x : ↥(Finset.univ : Finset (Fin m)) → ℤ) :
    negMultIndices p x =
      Finset.univ.filter fun i : Fin m ↦
        x ⟨i, Finset.mem_univ i⟩ < 0 ∧ (p : ℤ) ∣ x ⟨i, Finset.mem_univ i⟩ := rfl

@[simp, grind =]
theorem mem_negMultIndices_iff {p m : ℕ} {x : ↥(Finset.univ : Finset (Fin m)) → ℤ} {i : Fin m} :
    i ∈ negMultIndices p x ↔
      x ⟨i, Finset.mem_univ i⟩ < 0 ∧ (p : ℤ) ∣ x ⟨i, Finset.mem_univ i⟩ := by
  simp [negMultIndices]

@[simp]
theorem negMultIndices_zero (p : ℕ) {m : ℕ} :
    negMultIndices p (0 : ↥(Finset.univ : Finset (Fin m)) → ℤ) = ∅ := by
  ext i
  simp

/-- The negative-$p$-multiple slice $\Omega_N(M, h) = \{x \in \Omega(M, h) :
\forall i \in M,\; (x_i < 0 \land p \mid x_i) \leftrightarrow i \in N\}$ on
`↥(Finset.univ : Finset (Fin m)) → ℤ`. -/
def omegaNegSliceFinset (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (N : Finset (Fin m)) (h : ℕ) :
    Finset (↥(Finset.univ : Finset (Fin m)) → ℤ) :=
  (omegaFinset p q Finset.univ h).filter fun x ↦
    ∀ i : ↥(Finset.univ : Finset (Fin m)), (x i < 0 ∧ (p : ℤ) ∣ x i) ↔ i.1 ∈ N

/-- Definitional unfolding of `omegaNegSliceFinset`. -/
theorem omegaNegSliceFinset_def (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (N : Finset (Fin m)) (h : ℕ) :
    omegaNegSliceFinset p q N h =
      (omegaFinset p q Finset.univ h).filter fun x ↦
        ∀ i : ↥(Finset.univ : Finset (Fin m)), (x i < 0 ∧ (p : ℤ) ∣ x i) ↔ i.1 ∈ N := rfl

@[simp, grind =]
theorem mem_omegaNegSliceFinset_iff {p m : ℕ} {q : Fin m → ℕ} {N : Finset (Fin m)} {h : ℕ}
    {x : ↥(Finset.univ : Finset (Fin m)) → ℤ} :
    x ∈ omegaNegSliceFinset p q N h ↔
      x ∈ omegaFinset p q Finset.univ h ∧
        ∀ i : ↥(Finset.univ : Finset (Fin m)), (x i < 0 ∧ (p : ℤ) ∣ x i) ↔ i.1 ∈ N :=
  Finset.mem_filter

/-- Modular-congruence reformulation of `omegaNegSliceFinset` matching Eq. (7) verbatim:
$(x_i < 0 \text{ and } x_i \equiv 0 \pmod{p}) \leftrightarrow i \in N$. -/
theorem mem_omegaNegSliceFinset_iff_modEq {p m : ℕ} {q : Fin m → ℕ} {N : Finset (Fin m)} {h : ℕ}
    {x : ↥(Finset.univ : Finset (Fin m)) → ℤ} :
    x ∈ omegaNegSliceFinset p q N h ↔
      x ∈ omegaFinset p q Finset.univ h ∧
        ∀ i : ↥(Finset.univ : Finset (Fin m)),
          (x i < 0 ∧ x i ≡ 0 [ZMOD (p : ℤ)]) ↔ i.1 ∈ N := by
  simp only [Int.modEq_zero_iff_dvd]
  exact mem_omegaNegSliceFinset_iff

/-- Canonical support characterization: `x ∈ omegaNegSliceFinset p q N h` if and only if
`x ∈ omegaFinset p q Finset.univ h` and `negMultIndices p x = N`. -/
theorem mem_omegaNegSliceFinset_iff_negMultIndices_eq {p m : ℕ} {q : Fin m → ℕ}
    {N : Finset (Fin m)} {h : ℕ} {x : ↥(Finset.univ : Finset (Fin m)) → ℤ} :
    x ∈ omegaNegSliceFinset p q N h ↔
      x ∈ omegaFinset p q Finset.univ h ∧ negMultIndices p x = N := by
  rw [mem_omegaNegSliceFinset_iff]
  refine and_congr_right' ⟨fun hN ↦ ?_, fun hN i ↦ ?_⟩
  · ext i
    rw [mem_negMultIndices_iff]
    exact hN ⟨i, Finset.mem_univ i⟩
  · subst hN
    have hi : (⟨i.1, Finset.mem_univ i.1⟩ : ↥(Finset.univ : Finset (Fin m))) = i :=
      Subtype.ext rfl
    rw [mem_negMultIndices_iff, hi]

/-- Inclusion $\Omega_N(M, h) \subseteq \Omega(M, h)$. -/
theorem omegaNegSliceFinset_subset_omegaFinset (p : ℕ) {m : ℕ} (q : Fin m → ℕ)
    (N : Finset (Fin m)) (h : ℕ) :
    omegaNegSliceFinset p q N h ⊆ omegaFinset p q Finset.univ h :=
  Finset.filter_subset _ _

/-- The full-space counterpart of `negMultIndices` on `Fin m → ℤ`. -/
def fullNegMultIndices (p : ℕ) {m : ℕ} (x : Fin m → ℤ) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ x i < 0 ∧ (p : ℤ) ∣ x i

/-- Definitional unfolding of `fullNegMultIndices`. -/
theorem fullNegMultIndices_def (p : ℕ) {m : ℕ} (x : Fin m → ℤ) :
    fullNegMultIndices p x = Finset.univ.filter fun i : Fin m ↦ x i < 0 ∧ (p : ℤ) ∣ x i := rfl

@[simp, grind =]
theorem mem_fullNegMultIndices_iff {p m : ℕ} {x : Fin m → ℤ} {i : Fin m} :
    i ∈ fullNegMultIndices p x ↔ x i < 0 ∧ (p : ℤ) ∣ x i := by
  simp [fullNegMultIndices]

@[simp, grind =]
theorem fullNegMultIndices_univPiEquiv (p : ℕ) {m : ℕ}
    (x : ↥(Finset.univ : Finset (Fin m)) → ℤ) :
    fullNegMultIndices p (univPiEquiv x) = negMultIndices p x := rfl

@[simp, grind =]
theorem negMultIndices_univPiEquiv_symm (p : ℕ) {m : ℕ} (y : Fin m → ℤ) :
    negMultIndices p (univPiEquiv.symm y) = fullNegMultIndices p y := rfl

/-- The negative-$p$-multiple slice $\Omega_N(M, h)$ directly on `Fin m → ℤ`. -/
def fullOmegaNegSliceFinset (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (N : Finset (Fin m)) (h : ℕ) :
    Finset (Fin m → ℤ) :=
  (fullOmegaFinset p q h).filter fun x ↦ ∀ i : Fin m, (x i < 0 ∧ (p : ℤ) ∣ x i) ↔ i ∈ N

/-- Definitional unfolding of `fullOmegaNegSliceFinset`. -/
theorem fullOmegaNegSliceFinset_def (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (N : Finset (Fin m))
    (h : ℕ) :
    fullOmegaNegSliceFinset p q N h =
      (fullOmegaFinset p q h).filter fun x ↦ ∀ i : Fin m, (x i < 0 ∧ (p : ℤ) ∣ x i) ↔ i ∈ N := rfl

@[simp, grind =]
theorem mem_fullOmegaNegSliceFinset_iff {p m : ℕ} {q : Fin m → ℕ} {N : Finset (Fin m)} {h : ℕ}
    {x : Fin m → ℤ} :
    x ∈ fullOmegaNegSliceFinset p q N h ↔
      x ∈ fullOmegaFinset p q h ∧ ∀ i : Fin m, (x i < 0 ∧ (p : ℤ) ∣ x i) ↔ i ∈ N :=
  Finset.mem_filter

theorem mem_fullOmegaNegSliceFinset_iff_fullNegMultIndices_eq {p m : ℕ} {q : Fin m → ℕ}
    {N : Finset (Fin m)} {h : ℕ} {x : Fin m → ℤ} :
    x ∈ fullOmegaNegSliceFinset p q N h ↔
      x ∈ fullOmegaFinset p q h ∧ fullNegMultIndices p x = N := by
  rw [mem_fullOmegaNegSliceFinset_iff]
  refine and_congr_right' ⟨fun hN ↦ ?_, fun hN i ↦ ?_⟩
  · ext i
    rw [mem_fullNegMultIndices_iff]
    exact hN i
  · subst hN
    exact mem_fullNegMultIndices_iff.symm

@[grind =]
theorem univPiEquiv_mem_fullOmegaNegSliceFinset_iff {p m : ℕ} {q : Fin m → ℕ}
    {N : Finset (Fin m)} {h : ℕ} {x : ↥(Finset.univ : Finset (Fin m)) → ℤ} :
    univPiEquiv x ∈ fullOmegaNegSliceFinset p q N h ↔ x ∈ omegaNegSliceFinset p q N h := by
  rw [mem_fullOmegaNegSliceFinset_iff_fullNegMultIndices_eq,
    mem_omegaNegSliceFinset_iff_negMultIndices_eq, univPiEquiv_mem_fullOmegaFinset_iff,
    fullNegMultIndices_univPiEquiv]

/-- `omegaNegSliceFinset p q N h` maps bijectively onto `fullOmegaNegSliceFinset p q N h` under
`univPiEquiv`. -/
theorem map_univPiEquiv_omegaNegSliceFinset (p : ℕ) {m : ℕ} (q : Fin m → ℕ)
    (N : Finset (Fin m)) (h : ℕ) :
    (omegaNegSliceFinset p q N h).map univPiEquiv.toEmbedding =
      fullOmegaNegSliceFinset p q N h := by
  ext y
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact univPiEquiv_mem_fullOmegaNegSliceFinset_iff.mpr hx
  · intro hy
    refine ⟨univPiEquiv.symm y, ?_, univPiEquiv.apply_symm_apply y⟩
    rw [← univPiEquiv_mem_fullOmegaNegSliceFinset_iff, Equiv.apply_symm_apply]
    exact hy

@[simp]
theorem card_fullOmegaNegSliceFinset (p : ℕ) {m : ℕ} (q : Fin m → ℕ)
    (N : Finset (Fin m)) (h : ℕ) :
    (fullOmegaNegSliceFinset p q N h).card = (omegaNegSliceFinset p q N h).card := by
  rw [← map_univPiEquiv_omegaNegSliceFinset, Finset.card_map]

end NegMultSlices

/-! ### Claims 1–3 and Proposition 2.2: disjointness and slice decomposition -/

section PartitionResults

/-- General norm-disjointness of $\Omega(U, h)$ and $\Omega(U, h')$ for $h \neq h'$. -/
theorem disjoint_omegaFinset_of_ne {p m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m))
    {h h' : ℕ} (hh : h ≠ h') :
    Disjoint (omegaFinset p q U h) (omegaFinset p q U h') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact hh ((mem_omegaFinset_iff.mp hx).2.symm.trans (mem_omegaFinset_iff.mp hx').2)

/-- General norm-disjointness of $C(U, h)$ and $C(U, h')$ for $h \neq h'$. -/
theorem disjoint_boundedSliceFinset_of_ne {p m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m))
    {h h' : ℕ} (hh : h ≠ h') :
    Disjoint (boundedSliceFinset p q U h) (boundedSliceFinset p q U h') :=
  (disjoint_omegaFinset_of_ne q U hh).mono
    (boundedSliceFinset_subset_omegaFinset p q U h)
    (boundedSliceFinset_subset_omegaFinset p q U h')

/-- For `0 < p` and `t ≠ t'`, the coordinate-bounded slices $C(U, k + t p)$ and
$C(U, k + t' p)$ are disjoint. -/
theorem disjoint_boundedSliceFinset {p m : ℕ} (hp : 0 < p) (q : Fin m → ℕ)
    (U : Finset (Fin m)) (k : ℕ) {t t' : ℕ} (htt' : t ≠ t') :
    Disjoint (boundedSliceFinset p q U (k + t * p)) (boundedSliceFinset p q U (k + t' * p)) := by
  refine disjoint_boundedSliceFinset_of_ne q U fun heq ↦ htt' ?_
  exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel heq)

/-- Intersection-empty form of $C(U, k + t p) \cap C(U, k + t' p) = \emptyset$ for $0 < p$ and
$t \neq t'$. -/
theorem boundedSliceFinset_inter_eq_empty {p m : ℕ} (hp : 0 < p) (q : Fin m → ℕ)
    (U : Finset (Fin m)) (k : ℕ) {t t' : ℕ} (htt' : t ≠ t') :
    boundedSliceFinset p q U (k + t * p) ∩ boundedSliceFinset p q U (k + t' * p) = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp (disjoint_boundedSliceFinset hp q U k htt')

/-- Pairwise disjointness of the family `t ↦ boundedSliceFinset p q U (k + t * p)` for `0 < p`. -/
theorem pairwiseDisjoint_boundedSliceFinset {p m : ℕ} (hp : 0 < p) (q : Fin m → ℕ)
    (U : Finset (Fin m)) (k : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint fun t ↦ boundedSliceFinset p q U (k + t * p) :=
  fun _ _ _ _ htt' ↦ disjoint_boundedSliceFinset hp q U k htt'

/-- If $N \neq N'$, then $\Omega_N(M, h)$ and $\Omega_{N'}(M, h)$ are disjoint. -/
theorem disjoint_omegaNegSliceFinset (p : ℕ) {m : ℕ} (q : Fin m → ℕ)
    {N N' : Finset (Fin m)} (hNN' : N ≠ N') (h : ℕ) :
    Disjoint (omegaNegSliceFinset p q N h) (omegaNegSliceFinset p q N' h) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  have h1 := (mem_omegaNegSliceFinset_iff_negMultIndices_eq.mp hx).2
  have h2 := (mem_omegaNegSliceFinset_iff_negMultIndices_eq.mp hx').2
  exact hNN' (h1.symm.trans h2)

/-- Intersection-empty form $\Omega_N(k + n p) \cap \Omega_{N'}(k + n p) = \emptyset$ for
$N \neq N'$. -/
theorem omegaNegSliceFinset_inter_eq_empty (p : ℕ) {m : ℕ} (q : Fin m → ℕ)
    {N N' : Finset (Fin m)} (hNN' : N ≠ N') (k n : ℕ) :
    omegaNegSliceFinset p q N (k + n * p) ∩ omegaNegSliceFinset p q N' (k + n * p) =
      (∅ : Finset (↥(Finset.univ : Finset (Fin m)) → ℤ)) :=
  Finset.disjoint_iff_inter_eq_empty.mp (disjoint_omegaNegSliceFinset p q hNN' (k + n * p))

/-- Canonical membership of `x ∈ omegaFinset p q Finset.univ h` in
`omegaNegSliceFinset p q (negMultIndices p x) h`. -/
theorem mem_omegaNegSliceFinset_negMultIndices {p m : ℕ} {q : Fin m → ℕ} {h : ℕ}
    {x : ↥(Finset.univ : Finset (Fin m)) → ℤ} (hx : x ∈ omegaFinset p q Finset.univ h) :
    x ∈ omegaNegSliceFinset p q (negMultIndices p x) h :=
  mem_omegaNegSliceFinset_iff_negMultIndices_eq.mpr ⟨hx, rfl⟩

/-- Every element of $\Omega(M, k + n p)$ belongs to $\Omega_N(k + n p)$ for some $N \subseteq
M$. -/
theorem exists_mem_omegaNegSliceFinset {p m : ℕ} {q : Fin m → ℕ} {k n : ℕ}
    {x : ↥(Finset.univ : Finset (Fin m)) → ℤ}
    (hx : x ∈ omegaFinset p q Finset.univ (k + n * p)) :
    ∃ N : Finset (Fin m), x ∈ omegaNegSliceFinset p q N (k + n * p) :=
  ⟨negMultIndices p x, mem_omegaNegSliceFinset_negMultIndices hx⟩

/-- Strengthened unique-slice form of `\label{afirm-2}`: every element of $\Omega(M, k + n p)$
belongs to $\Omega_N(k + n p)$ for a unique $N \subseteq M$. -/
theorem existsUnique_mem_omegaNegSliceFinset {p m : ℕ} {q : Fin m → ℕ} {k n : ℕ}
    {x : ↥(Finset.univ : Finset (Fin m)) → ℤ}
    (hx : x ∈ omegaFinset p q Finset.univ (k + n * p)) :
    ∃! N : Finset (Fin m), x ∈ omegaNegSliceFinset p q N (k + n * p) := by
  refine ⟨negMultIndices p x, mem_omegaNegSliceFinset_negMultIndices hx, fun N hN ↦ ?_⟩
  exact (mem_omegaNegSliceFinset_iff_negMultIndices_eq.mp hN).2.symm

/-- Pairwise disjointness of the slices `N ↦ omegaNegSliceFinset p q N h` over all subsets
`N : Finset (Fin m)`. -/
theorem pairwiseDisjoint_omegaNegSliceFinset (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (h : ℕ) :
    (Set.univ : Set (Finset (Fin m))).PairwiseDisjoint fun N ↦ omegaNegSliceFinset p q N h :=
  fun _ _ _ _ hNN' ↦ disjoint_omegaNegSliceFinset p q hNN' h

/-- General disjoint-union decomposition $\Omega(M, h) = \bigsqcup_{N \subseteq M} \Omega_N(M, h)$
for arbitrary norm `h : ℕ`. -/
theorem omegaFinset_univ_eq_biUnion_omegaNegSliceFinset_general (p : ℕ) {m : ℕ}
    (q : Fin m → ℕ) (h : ℕ) :
    omegaFinset p q Finset.univ h =
      Finset.univ.biUnion fun N : Finset (Fin m) ↦ omegaNegSliceFinset p q N h := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · intro hx
    exact ⟨negMultIndices p x, Finset.mem_univ _, mem_omegaNegSliceFinset_negMultIndices hx⟩
  · rintro ⟨N, _, hxN⟩
    exact omegaNegSliceFinset_subset_omegaFinset p q N h hxN

/-- Disjoint-union decomposition $\Omega(M, k + n p) = \bigsqcup_{N \subseteq M}
\Omega_N(k + n p)$. -/
theorem omegaFinset_univ_eq_biUnion_omegaNegSliceFinset (p : ℕ) {m : ℕ}
    (q : Fin m → ℕ) (k n : ℕ) :
    omegaFinset p q Finset.univ (k + n * p) =
      Finset.univ.biUnion fun N : Finset (Fin m) ↦ omegaNegSliceFinset p q N (k + n * p) :=
  omegaFinset_univ_eq_biUnion_omegaNegSliceFinset_general p q (k + n * p)

/-- Euclidean-division specialization of `\label{prop7}`: for `0 < p` and any `h : ℕ`, writing
`k = h % p < p` and `n = h / p`, $\Omega(M, h)$ decomposes as the pairwise-disjoint union
$\bigsqcup_{N \subseteq M} \Omega_N((h \bmod p) + (h / p) p)$. -/
theorem omegaFinset_univ_eq_biUnion_omegaNegSliceFinset_mod_add_div {p m : ℕ} (hp : 0 < p)
    (q : Fin m → ℕ) (h : ℕ) :
    h % p < p ∧
      (Set.univ : Set (Finset (Fin m))).PairwiseDisjoint
        (fun N ↦ omegaNegSliceFinset p q N (h % p + (h / p) * p)) ∧
      omegaFinset p q Finset.univ h =
        Finset.univ.biUnion fun N : Finset (Fin m) ↦
          omegaNegSliceFinset p q N (h % p + (h / p) * p) := by
  have hh : h % p + (h / p) * p = h := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  refine ⟨Nat.mod_lt h hp, pairwiseDisjoint_omegaNegSliceFinset p q _, ?_⟩
  rw [hh]
  exact omegaFinset_univ_eq_biUnion_omegaNegSliceFinset_general p q h

/-- Full-space disjoint-union decomposition $\Omega(M, k + n p) = \bigsqcup_{N \subseteq M}
\Omega_N(k + n p)$ on `Fin m → ℤ`. -/
theorem fullOmegaFinset_eq_biUnion_fullOmegaNegSliceFinset (p : ℕ) {m : ℕ}
    (q : Fin m → ℕ) (k n : ℕ) :
    fullOmegaFinset p q (k + n * p) =
      Finset.univ.biUnion fun N : Finset (Fin m) ↦ fullOmegaNegSliceFinset p q N (k + n * p) := by
  ext y
  rw [Finset.mem_biUnion]
  constructor
  · intro hy
    exact ⟨fullNegMultIndices p y, Finset.mem_univ _,
      mem_fullOmegaNegSliceFinset_iff_fullNegMultIndices_eq.mpr ⟨hy, rfl⟩⟩
  · rintro ⟨N, _, hyN⟩
    exact (mem_fullOmegaNegSliceFinset_iff.mp hyN).1

/-- Cardinality decomposition $N_{\mathcal{L}}(h) = \sum_{N \subseteq M} |\Omega_N(M, h)|$ for
general norm `h : ℕ`. -/
theorem totalCongruenceCount_eq_sum_card_omegaNegSliceFinset_general (p : ℕ) {m : ℕ}
    (q : Fin m → ℕ) (h : ℕ) :
    totalCongruenceCount p q h =
      ∑ N : Finset (Fin m), (omegaNegSliceFinset p q N h).card := by
  rw [totalCongruenceCount_eq_card_omegaFinset_univ,
    omegaFinset_univ_eq_biUnion_omegaNegSliceFinset_general, Finset.card_biUnion]
  exact fun N _ N' _ hNN' ↦ disjoint_omegaNegSliceFinset p q hNN' h

/-- Cardinality corollary of `\label{prop7}`:
$N_{\mathcal{L}}(k + n p) = \sum_{N \subseteq M} |\Omega_N(k + n p)|$. -/
theorem totalCongruenceCount_eq_sum_card_omegaNegSliceFinset (p : ℕ) {m : ℕ}
    (q : Fin m → ℕ) (k n : ℕ) :
    totalCongruenceCount p q (k + n * p) =
      ∑ N : Finset (Fin m), (omegaNegSliceFinset p q N (k + n * p)).card :=
  totalCongruenceCount_eq_sum_card_omegaNegSliceFinset_general p q (k + n * p)

end PartitionResults

/-! ### Concrete benchmark evaluations on the lens space $L(3; 1, 1)$ -/

section Benchmarks

/-- On $L(3; 1, 1)$, the weights $q = (1, 1)$ are coprime to $p = 3$, and for `U = Finset.univ`
any `x ∈ boundedSliceFinset 3 ![1, 1] Finset.univ 3` has second residue class uniquely
determined by the first coordinate via `zmod_coord_eq_of_mem_congruenceLattice`. -/
theorem coprime_and_zmod_coord_three_one_one :
    (∀ i : Fin 2, Nat.Coprime (![1, 1] i) 3) ∧
      ∀ x ∈ boundedSliceFinset 3 ![1, 1] Finset.univ 3,
        (x ⟨1, Finset.mem_univ 1⟩ : ZMod 3) = -(x ⟨0, Finset.mem_univ 0⟩ : ZMod 3) := by
  decide

/-- On $L(3; 1, 1)$, $\gamma(M, 0) = 1$ (only the zero vector $(0, 0)$). -/
theorem gammaCoeff_three_one_one_zero :
    gammaCoeff 3 ![1, 1] Finset.univ 0 = 1 := by
  decide

/-- On $L(3; 1, 1)$, $\gamma(M, 1) = 0$ since $|x_1| + |x_2| = 1$ cannot satisfy
$x_1 + x_2 \equiv 0 \pmod{3}$. -/
theorem gammaCoeff_three_one_one_one :
    gammaCoeff 3 ![1, 1] Finset.univ 1 = 0 := by
  decide

/-- On $L(3; 1, 1)$, $\gamma(M, 2) = 2$, corresponding to $(1, -1)$ and $(-1, 1)$. -/
theorem gammaCoeff_three_one_one_two :
    gammaCoeff 3 ![1, 1] Finset.univ 2 = 2 := by
  decide

/-- On $L(3; 1, 1)$, $\gamma(M, 3) = 4$, corresponding to $(1, 2), (2, 1), (-1, -2), (-2, -1)$
in $(-3, 3)^2$. -/
theorem gammaCoeff_three_one_one_three :
    gammaCoeff 3 ![1, 1] Finset.univ 3 = 4 := by
  decide

/-- On $L(3; 1, 1)$, $N_{\mathcal{L}}(3) = 8$, comprising the $4$ elements of $C(M, 3)$ together
with $(3, 0), (-3, 0), (0, 3), (0, -3)$ — separating `gammaCoeff` from `totalCongruenceCount`. -/
theorem totalCongruenceCount_three_one_one_three :
    totalCongruenceCount 3 ![1, 1] 3 = 8 := by
  decide

/-- On $L(3; 1, 1)$ at $h = 3$, the four negative-$3$-multiple slices $\Omega_N(3)$ have
cardinalities $|\Omega_\emptyset(3)| = 6$, $|\Omega_{\{0\}}(3)| = 1$, $|\Omega_{\{1\}}(3)| = 1$,
and $|\Omega_{\{0, 1\}}(3)| = 0$, summing to $N_{\mathcal{L}}(3) = 8$. -/
theorem card_omegaNegSliceFinset_three_one_one :
    (omegaNegSliceFinset 3 ![1, 1] ∅ 3).card = 6 ∧
      (omegaNegSliceFinset 3 ![1, 1] {0} 3).card = 1 ∧
      (omegaNegSliceFinset 3 ![1, 1] {1} 3).card = 1 ∧
      (omegaNegSliceFinset 3 ![1, 1] Finset.univ 3).card = 0 := by
  decide

end Benchmarks

end Papers.arxiv_2411_03525

end
