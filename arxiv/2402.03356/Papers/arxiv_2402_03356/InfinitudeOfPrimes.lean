module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhixon Macías, "Another Topological Proof
   of the Infinitude of Prime Numbers", arXiv:2402.03356, https://arxiv.org/abs/2402.03356, DOI:
   https://doi.org/10.5281/zenodo.11221653. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.GDelta.Basic
public import Papers.arxiv_2402_03356.SingletonClosure

/-!
# Topological Proof of the Infinitude of Prime Numbers (`arxiv-2402.03356`)

Formalizes the main topological proof of the infinitude of prime numbers and the density
characterization of infinite subsets of primes in the coprime topology $\tau$ on $\mathbb{N}_+$
from Jhixon Macías, *Another Topological Proof of the Infinitude of Prime Numbers*
(`arXiv:2402.03356`, `main.tex`).

## Main declarations

- `Papers.arxiv_2402_03356.primesSet`: the set
  $\mathbf{P} = \{p \in \mathbb{N}_+ : p \text{ prime}\}$.
- `Papers.arxiv_2402_03356.primesSet_infinite_iff_dense`,
  `Papers.arxiv_2402_03356.cardinal_primesSet_eq_aleph0_iff_dense`: Theorem `\label{th1}`,
  showing $\#\mathbf{P} = \aleph_0 \iff \mathbf{P}$ is dense in $\mathbf{X}$.
- `Papers.arxiv_2402_03356.N1`, `Papers.arxiv_2402_03356.subspaceBasis`,
  `Papers.arxiv_2402_03356.isTopologicalBasis_subspaceBasis`,
  `Papers.arxiv_2402_03356.primesSubSet`: the subspace
  $\mathbf{N}_1 = \mathbb{N}_+ \setminus \{1\}$, its induced basis $\beta_1$, and
  $\mathbf{P} \subseteq \mathbf{N}_1$.
- `Papers.arxiv_2402_03356.dense_primesSubSet_iff_dense_primesSet`: Lemma `\label{lm2}`,
  equivalence of density of $\mathbf{P}$ in $\mathbf{X}_1$ and in $\mathbf{X}$.
- `Papers.arxiv_2402_03356.dense_primesSubSet`: Theorem `\label{th2}`, density of $\mathbf{P}$
  in $\mathbf{X}_1$ deduced from Equations `(2)`–`(4)`.
- `Papers.arxiv_2402_03356.primesSet_infinite`,
  `Papers.arxiv_2402_03356.cardinal_primesSet_eq_aleph0`,
  `Papers.arxiv_2402_03356.nat_primes_infinite`: Theorem `\label{th3}`, infinitude of prime
  numbers deduced from `\label{th1}`, and `\label{th2}`.
- `Papers.arxiv_2402_03356.subset_primesSet_dense_iff_infinite`,
  `Papers.arxiv_2402_03356.subset_primesSet_dense_iff_cardinal_eq_aleph0`: Theorem `\label{thf}`,
  characterizing infinite subsets $A \subseteq \mathbf{P}$ via density in $\mathbf{X}$.
- `Papers.arxiv_2402_03356.dense_or_isNowhereDense`: every subset of $\mathbf{X}$ is either
  dense or nowhere dense.

## Source correspondence

- `main.tex:150-160` (definition of $\mathbf{P}$ and Theorem
  `\label{th1}`).
- `main.tex:164-180` (subspace
  $\mathbf{X}_1 = (\mathbf{N}_1, \tau_1)$, basis $\beta_1$, and Lemma `\label{lm2}`).
- `main.tex:187-207` (Theorem `\label{th2}` and Equations
  `(2)`–`(4)`).
- `main.tex:211-213` (Theorem `\label{th3}`).
- `main.tex:222-228` (Theorem `\label{thf}` and hyperconnected
  dense/nowhere-dense dichotomy).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_03356

open Set Topology TopologicalSpace

/-- The set of prime numbers in `ℕ+`, denoted $\mathbf{P}$ in the paper. -/
def primesSet : Set ℕ+ :=
  {p : ℕ+ | p.Prime}

theorem primesSet_def : primesSet = {p : ℕ+ | p.Prime} :=
  rfl

@[simp]
theorem mem_primesSet_iff {p : ℕ+} : p ∈ primesSet ↔ p.Prime :=
  Iff.rfl

private theorem subset_infinite_iff_cardinal_eq_aleph0 (S : Set ℕ+) :
    S.Infinite ↔ Cardinal.mk S = Cardinal.aleph0 := by
  constructor
  · intro hinf
    have : Infinite S := hinf.to_subtype
    exact le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk S)
  · intro hcard
    rw [← Set.infinite_coe_iff, ← Cardinal.aleph0_le_mk_iff]
    exact ge_of_eq hcard

/-- Core equivalence from the proof of Theorems `\label{th1}` and `\label{thf}`: any subset
$A \subseteq \mathbf{P}$ is dense in $\mathbf{X}$ if and only if $A$ is infinite. -/
theorem subset_primesSet_dense_iff_infinite {A : Set ℕ+} (hA : A ⊆ primesSet) :
    Dense A ↔ A.Infinite := by
  constructor
  · intro hdense hnotinf
    let S : Finset ℕ+ := hnotinf.toFinset
    let x : ℕ+ := ∏ p ∈ S, p
    have hne : (sigma x ∩ A).Nonempty :=
      hdense.inter_open_nonempty (sigma x) (isOpen_sigma x) ⟨1, one_mem_sigma x⟩
    obtain ⟨q, hqx, hqA⟩ := hne
    have hq_prime : q.Prime := hA hqA
    have hqS : q ∈ S := hnotinf.mem_toFinset.mpr hqA
    have hq_dvd_x : q ∣ x := Finset.dvd_prod_of_mem _ hqS
    rw [mem_sigma_iff, ← PNat.coprime_coe] at hqx
    rw [PNat.dvd_iff] at hq_dvd_x
    exact hq_prime.coprime_iff_not_dvd.mp hqx.symm hq_dvd_x
  · intro hinf
    rw [isTopologicalBasis_coprimeBasis.dense_iff]
    rintro _ ⟨n, rfl⟩ _
    obtain ⟨_, ⟨(p : ℕ+), hpA, rfl⟩, hnp⟩ :=
      (hinf.image Subtype.val_injective.injOn).exists_gt (n : ℕ)
    refine ⟨p, ?_, hpA⟩
    rw [mem_sigma_iff, ← PNat.coprime_coe]
    have hp_prime : Nat.Prime (p : ℕ) := hA hpA
    refine (hp_prime.coprime_iff_not_dvd.mpr ?_).symm
    intro hpdvd
    exact not_lt_of_ge (Nat.le_of_dvd n.pos hpdvd) hnp

/-- Theorem: $\mathbf{P}$ is infinite if and only if $\mathbf{P}$ is dense in
$\mathbf{X}$. -/
theorem primesSet_infinite_iff_dense : primesSet.Infinite ↔ Dense primesSet :=
  (subset_primesSet_dense_iff_infinite Subset.rfl).symm

/-- Theorem: $\#\mathbf{P} = \aleph_0$ if and only if $\mathbf{P}$ is dense in
$\mathbf{X}$. -/
theorem cardinal_primesSet_eq_aleph0_iff_dense :
    Cardinal.mk primesSet = Cardinal.aleph0 ↔ Dense primesSet :=
  (subset_infinite_iff_cardinal_eq_aleph0 primesSet).symm.trans primesSet_infinite_iff_dense

/-- The subset $\mathbf{N}_1 := \mathbb{N}_+ \setminus \{1\}$ carrying the subspace topology
$\tau_1$. -/
def N1 : Set ℕ+ :=
  {n : ℕ+ | n ≠ 1}

theorem N1_def : N1 = {n : ℕ+ | n ≠ 1} :=
  rfl

@[simp]
theorem mem_N1_iff {n : ℕ+} : n ∈ N1 ↔ n ≠ 1 :=
  Iff.rfl

theorem primesSet_subset_N1 : primesSet ⊆ N1 :=
  fun _ hp ↦ hp.ne_one

/-- The basis $\beta_1 := \{\mathbf{N}_1 \cap \sigma_n : \sigma_n \in \beta\}$ for the subspace
topology $\tau_1$ on $\mathbf{N}_1$. -/
def subspaceBasis : Set (Set ↥N1) :=
  (fun s : Set ℕ+ ↦ Subtype.val ⁻¹' s) '' coprimeBasis

/-- $\beta_1$ is a topological basis for the subspace $\mathbf{X}_1 = (\mathbf{N}_1, \tau_1)$. -/
theorem isTopologicalBasis_subspaceBasis : IsTopologicalBasis subspaceBasis :=
  isTopologicalBasis_coprimeBasis.induced Subtype.val

/-- The set of primes viewed as a subset of $\mathbf{N}_1$. -/
def primesSubSet : Set ↥N1 :=
  Subtype.val ⁻¹' primesSet

theorem image_val_primesSubSet : Subtype.val '' primesSubSet = primesSet := by
  ext p
  simp only [primesSubSet, mem_image, mem_preimage, Subtype.exists, mem_N1_iff, exists_and_right,
    exists_eq_right]
  exact ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨hp.ne_one, hp⟩⟩

/-- $\mathbf{N}_1$ is dense in $\mathbf{X}$. -/
theorem dense_N1 : Dense N1 := by
  rw [isTopologicalBasis_coprimeBasis.dense_iff]
  rintro _ ⟨n, rfl⟩ _
  refine ⟨n + 1, ?_, ?_⟩
  · rw [mem_sigma_iff, ← PNat.coprime_coe]
    change Nat.gcd (n : ℕ) ((n : ℕ) + 1) = 1
    rw [Nat.gcd_self_add_right, Nat.gcd_one_right]
  · rw [mem_N1_iff]
    intro h1
    exact absurd (Nat.succ.inj (congrArg PNat.val h1)) n.pos.ne'

/-- Lemma: $\mathbf{P}$ is dense in $\mathbf{X}_1$ if and only if $\mathbf{P}$ is
dense in $\mathbf{X}$. -/
theorem dense_primesSubSet_iff_dense_primesSet : Dense primesSubSet ↔ Dense primesSet := by
  constructor
  · intro hdense
    have hsub : N1 ⊆ closure primesSet := by
      intro x hx
      have hx' : (⟨x, hx⟩ : ↥N1) ∈ closure primesSubSet := hdense ⟨x, hx⟩
      rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
        image_val_primesSubSet] at hx'
      exact hx'
    rw [dense_iff_closure_eq]
    have hcl : closure N1 ⊆ closure primesSet := by
      simpa only [closure_closure] using closure_mono hsub
    exact univ_subset_iff.mp (dense_N1.closure_eq ▸ hcl)
  · intro hdense
    rw [isTopologicalBasis_subspaceBasis.dense_iff]
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩ ⟨x, hx⟩
    obtain ⟨p, hpn, hpP⟩ := hdense.inter_open_nonempty (sigma n) (isOpen_sigma n) ⟨x, hx⟩
    have hp : p.Prime := hpP
    exact ⟨⟨p, hp.ne_one⟩, hpn, hp⟩

/-- Equation `(2)`: $\bigcup_{p \in \mathbf{P}} \mathbf{cl}_{\mathbf{X}_1}(\{p\})
\subseteq \mathbf{cl}_{\mathbf{X}_1}(\mathbf{P})$. -/
theorem iUnion_closure_singleton_primesSubSet_subset :
    (⋃ p ∈ primesSubSet, closure ({p} : Set ↥N1)) ⊆ closure primesSubSet :=
  iUnion₂_subset fun _ hp ↦ closure_mono (singleton_subset_iff.mpr hp)

/-- Equation `(3)`: $\bigcup_{p \in \mathbf{P}} \mathbf{cl}_{\mathbf{X}_1}(\{p\})
= \bigcup_{p \in \mathbf{P}} (\mathbf{N}_1 \cap \mathbf{M}_p)$. -/
theorem iUnion_closure_singleton_primesSubSet_eq :
    (⋃ p ∈ primesSubSet, closure ({p} : Set ↥N1)) =
      ⋃ (p : ℕ+) (_ : p.Prime), (Subtype.val ⁻¹' multiplesOf p : Set ↥N1) := by
  ext ⟨x, hx⟩
  simp only [mem_iUnion, primesSubSet, mem_preimage, mem_primesSet_iff, Subtype.exists, mem_N1_iff]
  constructor
  · rintro ⟨p, hpN1, hp, hcl⟩
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, image_singleton,
      closure_singleton_prime hp] at hcl
    exact ⟨p, hp, hcl⟩
  · rintro ⟨p, hp, hmult⟩
    refine ⟨p, hp.ne_one, hp, ?_⟩
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, image_singleton,
      closure_singleton_prime hp]
    exact hmult

/-- Equation `(4)`: by the fundamental theorem of arithmetic,
$\bigcup_{p \in \mathbf{P}} \mathbf{M}_p = \mathbf{N}_1$. -/
theorem iUnion_multiples_primes_eq_N1 :
    (⋃ (p : ℕ+) (_ : p.Prime), multiplesOf p) = N1 := by
  ext n
  simp only [mem_iUnion, mem_multiplesOf_iff, mem_N1_iff]
  constructor
  · rintro ⟨p, hp, hpn⟩ rfl
    exact hp.not_dvd_one hpn
  · intro hn
    obtain ⟨p, hp, hpn⟩ := PNat.exists_prime_and_dvd hn
    exact ⟨p, hp, hpn⟩

/-- Theorem: $\mathbf{P}$ is dense in $\mathbf{X}_1$. -/
theorem dense_primesSubSet : Dense primesSubSet := by
  rw [dense_iff_closure_eq, eq_univ_iff_forall]
  rintro ⟨x, hx⟩
  have hx_iUnion : x ∈ ⋃ (p : ℕ+) (_ : p.Prime), multiplesOf p := by
    rw [iUnion_multiples_primes_eq_N1]
    exact hx
  have hx_sub : (⟨x, hx⟩ : ↥N1) ∈
      ⋃ (p : ℕ+) (_ : p.Prime), (Subtype.val ⁻¹' multiplesOf p : Set ↥N1) := by
    simpa only [mem_iUnion, mem_preimage] using hx_iUnion
  rw [← iUnion_closure_singleton_primesSubSet_eq] at hx_sub
  exact iUnion_closure_singleton_primesSubSet_subset hx_sub

/-- Theorem: There are infinitely many prime numbers in $\mathbb{N}_+$. -/
theorem primesSet_infinite : primesSet.Infinite :=
  primesSet_infinite_iff_dense.mpr (dense_primesSubSet_iff_dense_primesSet.mp dense_primesSubSet)

/-- Theorem (`\label{th3}`, cardinal form): $\#\mathbf{P} = \aleph_0$. -/
theorem cardinal_primesSet_eq_aleph0 : Cardinal.mk primesSet = Cardinal.aleph0 :=
  cardinal_primesSet_eq_aleph0_iff_dense.mpr
    (dense_primesSubSet_iff_dense_primesSet.mp dense_primesSubSet)

/-- Corollary (`\label{th3}` on `ℕ`): There are infinitely many prime natural numbers. -/
theorem nat_primes_infinite : {p : ℕ | p.Prime}.Infinite := by
  have himg : (PNat.val '' primesSet).Infinite :=
    primesSet_infinite.image Subtype.val_injective.injOn
  refine himg.mono ?_
  rintro _ ⟨p, hp, rfl⟩
  exact hp

/-- Theorem: Let $A \subseteq \mathbf{P}$ be non-empty. Then $A$ is dense in
$\mathbf{X}$ if and only if $\#A = \aleph_0$. -/
theorem subset_primesSet_dense_iff_cardinal_eq_aleph0 {A : Set ℕ+} (hA : A ⊆ primesSet)
    (_hne : A.Nonempty) : Dense A ↔ Cardinal.mk A = Cardinal.aleph0 :=
  (subset_primesSet_dense_iff_infinite hA).trans (subset_infinite_iff_cardinal_eq_aleph0 A)

/-- Hyperconnectedness dichotomy: in $\mathbf{X} = (\mathbb{N}_+, \tau)$, every subset $S$ is
either dense or nowhere dense. -/
theorem dense_or_isNowhereDense (S : Set ℕ+) : Dense S ∨ IsNowhereDense S := by
  have : IrreducibleSpace ℕ+ := irreducibleSpace_coprimeTopology
  by_cases h : Dense S
  · exact Or.inl h
  · refine Or.inr ?_
    rw [IsNowhereDense, interior_eq_empty_iff_dense_compl]
    have hopen : IsOpen (closure S)ᶜ := isClosed_closure.isOpen_compl
    have hne : (closure S)ᶜ.Nonempty := by
      rw [nonempty_compl]
      intro huniv
      exact h (dense_iff_closure_eq.mpr huniv)
    exact hopen.dense hne

end Papers.arxiv_2402_03356
