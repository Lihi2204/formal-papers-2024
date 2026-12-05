module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjing Shan, Junling Zhou, "On cover-free
   families of finite vector spaces", arXiv:2407.20614, https://arxiv.org/abs/2407.20614, DOI:
   https://doi.org/10.1016/j.jcta.2025.106131. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20614.UpperBound

/-!
# Extremal Subspace Families $\Omega$ and $\Gamma$, Intersection Bounds, and Degree Rigidity

This module formalizes Subsection 3.2 (`lines 805–1029`) of *On cover-free families of finite
vector spaces* (`arXiv:2407.20614`) up to the replication upper bound on $\Delta(\Omega)$:

- **Global extremal families $\Omega$ and $\Gamma$**: `omegaSubspaces` and
  `gammaSubspaces`, real-division equivalence, and $q^t - 1 \mid q^{n-t} - 1$.
- **Partition and cardinalities**: private/non-private counts $|M_t(F_0)|, |N_t(F_0)|$, partition
  $\Omega \uplus \Gamma = \left[V \atop t\right]$, decompositions over $F_0 \in \mathcal{F}$, and
  global counts $|\Omega| = q^t \binom{n - 1}{t}_q$, $|\Gamma| = \binom{n - 1}{t - 1}_q$.
- **Pairwise intersections and $t = 1$ equality**: $\dim_F(F_1 \sqcap F_2) \le t$ for $F_1 \ne F_2$,
  yielding the $S_q(1, 1, n - 1)$ direct-sum lift characterization of extremal $2$-uniform families.
- **Complement-relative and canonical upward degrees**: `omegaLines`,
  `gammaLines`, `omegaAbove`, `gammaAbove`, three-value rigidity
  $|\Gamma(B)| \in \{0, 1, \binom{n - t + 1}{1}_q\}$ ($t \ge 2$), and the bound
  $|\mathcal{F}_B| \le (q^{n - t} - 1) / (q^t - 1)$ on $\Delta(\Omega)$ with equality iff
  $|\Gamma(B)| = 1$.

## Main declarations

- `omegaSubspaces`, `gammaSubspaces`,
  `mem_gammaSubspaces_iff_card_cast_real`,
  `dvd_pow_sub_one_of_nonempty_gammaSubspaces`,
  `IsQSteinerSystemOn.dvd_pow_sub_one`.
- `card_privateSubspaces_eq_of_even_extremal`,
  `card_nonPrivateSubspaces_eq_of_even_extremal`,
  `card_containingSubfamily_eq_one_or_mul_eq_of_even_extremal`,
  `mem_omegaSubspaces_or_mem_gammaSubspaces`,
  `disjoint_omegaSubspaces_gammaSubspaces`,
  `omegaSubspaces_union_gammaSubspaces`,
  `pairwiseDisjoint_privateSubspaces`,
  `omegaSubspaces_eq_biUnion_privateSubspaces`,
  `gammaSubspaces_eq_biUnion_nonPrivateSubspaces`,
  `card_omegaSubspaces_eq`, `card_gammaSubspaces_eq`.
- `finrank_inf_le_of_even_extremal`,
  `exists_common_line_of_even_extremal_two`,
  `exists_isQSteinerSystemOn_of_even_extremal_two`,
  `even_extremal_two_iff_exists_isQSteinerSystemOn_image`,
  `even_extremal_two_iff_exists_isQSteinerSystemOn`.
- `omegaLines`, `gammaLines`, `omegaAbove`, `gammaAbove`,
  `bijOn_sup_omegaLines_omegaAbove`, `bijOn_sup_gammaLines_gammaAbove`,
  `card_omegaLines_eq_card_omegaAbove`, `card_gammaLines_eq_card_gammaAbove`,
  `card_omegaAbove_add_card_gammaAbove`, `card_omegaLines_add_card_gammaLines`,
  `mem_subspaceLowerShadow_omegaSubspaces_iff`, `sum_card_gammaAbove_eq`.
- `existsUnique_mem_containingSubfamily_of_mem_gammaLines`,
  `card_containingSubfamily_sup_sup_eq_one_of_mem_gammaLines`,
  `card_gammaLines_eq_zero_or_one_or_qBinom`,
  `card_gammaAbove_eq_zero_or_one_or_qBinom`,
  `mem_subspaceLowerShadow_omegaSubspaces_iff_gammaAbove_le_one`.
- `card_containingSubfamily_mul_le_of_mem_subspaceLowerShadow`,
  `card_containingSubfamily_cast_real_le_of_mem_subspaceLowerShadow`,
  `card_containingSubfamily_mul_eq_iff_card_gammaLines_eq_one`,
  `card_containingSubfamily_mul_eq_iff_card_gammaAbove_eq_one`,
  `card_containingSubfamily_cast_real_eq_iff_card_gammaLines_eq_one`,
  `card_containingSubfamily_cast_real_eq_iff_card_gammaAbove_eq_one`,
  `exists_omegaSubspaces_and_gammaSubspaces_fin_three_zmod_two`.

## Source correspondence

- `main.tex`: Subsection 3.2 (`lines 806–812`, `\eqref{45}`,
  `\eqref{e45}`), Lemma 3.7 (`\label{l1}`, `lines 814–847`), Corollary 3.8 (`\label{c1}`,
  `lines 853–860`), Proposition 3.9 (`\label{p1}`, `lines 864–882`), `\eqref{eeq}`
  (`lines 887–902`), Lemma 3.10 (`\label{l2}`, `lines 906–984`, `\eqref{m}`), and Lemma 3.11
  (`\label{ff}`, `lines 991–1029`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_20614
open Submodule

private lemma two_le_card_ring (F : Type*) [DivisionRing F] [Finite F] : 2 ≤ Nat.card F := by
  have : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card

private lemma qBinom_succ_one_sub_one_mul_sub_one (q m : ℕ) :
    (qBinom q (m + 1) 1 - 1) * (q - 1) = q * (q ^ m - 1) := by
  have hrec := qBinom_succ_succ q m 0
  rw [pow_one, qBinom_zero_right] at hrec
  rw [hrec, Nat.add_sub_cancel, mul_assoc, qBinom_one_right_mul_sub_one]

private lemma sup_inf_compl_left_inv {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {B M E : Submodule R V} (hBM : IsCompl B M) (hEM : E ≤ M) : (E ⊔ B) ⊓ M = E := by
  rw [inf_comm, sup_comm, inf_sup_of_disjoint_of_le hBM.disjoint le_rfl hEM, inf_eq_right.mpr hEM]

private lemma card_eq_of_bijOn_sup {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    {s t₀ : Finset (Submodule R V)} {B : Submodule R V}
    (h : Set.BijOn (fun E ↦ E ⊔ B) (s : Set (Submodule R V)) (t₀ : Set (Submodule R V))) :
    s.card = t₀.card :=
  Finset.card_bij (fun E _ ↦ E ⊔ B) (fun _ hE ↦ h.mapsTo hE) (fun _ h₁ _ h₂ ↦ h.injOn h₁ h₂)
    fun T hT ↦ by
      rcases (by simpa only [Set.mem_image, Finset.mem_coe] using h.surjOn hT :
          ∃ E ∈ s, E ⊔ B = T) with ⟨E, hEs, hEq⟩
      exact ⟨E, hEs, hEq⟩

section VectorSpace

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-! ### 1. Global Extremal Subspace Families $\Omega$ and $\Gamma$ -/

/-- The family $\Omega = \{A \in \mathrm{grassmannian}\ F\ V\ t : |\mathcal{F}_A| = 1\}$ of
$t$-subspaces of $V$ contained in a unique member of $\mathcal{F}$. -/
noncomputable def omegaSubspaces (ℱ : Finset (Submodule F V)) (t : ℕ) : Finset (Submodule F V) :=
  ((grassmannian F V t).finite_toSet.sep (fun A ↦ (containingSubfamily ℱ A).card = 1)).toFinset

/-- Definitional unfolding of `omegaSubspaces`. -/
theorem omegaSubspaces_def (ℱ : Finset (Submodule F V)) (t : ℕ) :
    omegaSubspaces ℱ t = ((grassmannian F V t).finite_toSet.sep
      (fun A ↦ (containingSubfamily ℱ A).card = 1)).toFinset := rfl

/-- Membership characterization of `omegaSubspaces ℱ t`. -/
@[simp, grind =] theorem mem_omegaSubspaces_iff {ℱ : Finset (Submodule F V)} {t : ℕ}
    {A : Submodule F V} :
    A ∈ omegaSubspaces ℱ t ↔ A ∈ grassmannian F V t ∧ (containingSubfamily ℱ A).card = 1 := by
  simp [omegaSubspaces_def]

/-- Every member of `omegaSubspaces ℱ t` belongs to `grassmannian F V t`. -/
theorem omegaSubspaces_subset_grassmannian (ℱ : Finset (Submodule F V)) (t : ℕ) :
    omegaSubspaces ℱ t ⊆ grassmannian F V t := fun _ hA ↦ (mem_omegaSubspaces_iff.mp hA).1

/-- The family $\Gamma = \{A \in \mathrm{grassmannian}\ F\ V\ t :
|\mathcal{F}_A| \cdot (|F|^t - 1) = |F|^{\dim_F V - t} - 1\}$ of $t$-subspaces attaining the upper
replication multiplicity. -/
noncomputable def gammaSubspaces (ℱ : Finset (Submodule F V)) (t : ℕ) : Finset (Submodule F V) :=
  ((grassmannian F V t).finite_toSet.sep (fun A ↦
    (containingSubfamily ℱ A).card * ((Nat.card F) ^ t - 1) =
      (Nat.card F) ^ (Module.finrank F V - t) - 1)).toFinset

/-- Definitional unfolding of `gammaSubspaces`. -/
theorem gammaSubspaces_def (ℱ : Finset (Submodule F V)) (t : ℕ) :
    gammaSubspaces ℱ t = ((grassmannian F V t).finite_toSet.sep (fun A ↦
      (containingSubfamily ℱ A).card * ((Nat.card F) ^ t - 1) =
        (Nat.card F) ^ (Module.finrank F V - t) - 1)).toFinset := rfl

/-- Membership characterization of `gammaSubspaces ℱ t`. -/
@[simp, grind =] theorem mem_gammaSubspaces_iff {ℱ : Finset (Submodule F V)} {t : ℕ}
    {A : Submodule F V} :
    A ∈ gammaSubspaces ℱ t ↔ A ∈ grassmannian F V t ∧
      (containingSubfamily ℱ A).card * ((Nat.card F) ^ t - 1) =
        (Nat.card F) ^ (Module.finrank F V - t) - 1 := by simp [gammaSubspaces_def]

/-- Every member of `gammaSubspaces ℱ t` belongs to `grassmannian F V t`. -/
theorem gammaSubspaces_subset_grassmannian (ℱ : Finset (Submodule F V)) (t : ℕ) :
    gammaSubspaces ℱ t ⊆ grassmannian F V t := fun _ hA ↦ (mem_gammaSubspaces_iff.mp hA).1

private lemma card_mul_pow_sub_one_eq_iff_cast_real (d t m : ℕ) (ht : 1 ≤ t) :
    d * ((Nat.card F) ^ t - 1) = (Nat.card F) ^ m - 1 ↔
      (d : ℝ) = ((Nat.card F : ℝ) ^ m - 1) / ((Nat.card F : ℝ) ^ t - 1) := by
  let q := Nat.card F
  have hq2 : 2 ≤ q := two_le_card_ring F
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
  have hden : (0 : ℝ) < (q : ℝ) ^ t - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
  have hqt1 : 1 ≤ q ^ t := Nat.one_le_pow t q (by omega)
  have hqm1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  rw [eq_div_iff hden.ne']
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Nat.cast_mul, Nat.cast_sub hqt1, Nat.cast_sub hqm1, Nat.cast_pow] using
      congrArg (Nat.cast (R := ℝ)) h
  · have hc : ((d * (q ^ t - 1) : ℕ) : ℝ) = ((q ^ m - 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_mul, Nat.cast_sub hqt1, Nat.cast_sub hqm1, Nat.cast_pow] using h
    exact Nat.cast_inj.mp hc

private lemma card_mul_pow_sub_one_le_iff_cast_real (d t m : ℕ) (ht : 1 ≤ t) :
    d * ((Nat.card F) ^ t - 1) ≤ (Nat.card F) ^ m - 1 ↔
      (d : ℝ) ≤ ((Nat.card F : ℝ) ^ m - 1) / ((Nat.card F : ℝ) ^ t - 1) := by
  let q := Nat.card F
  have hq2 : 2 ≤ q := two_le_card_ring F
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
  have hden : (0 : ℝ) < (q : ℝ) ^ t - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
  have hqt1 : 1 ≤ q ^ t := Nat.one_le_pow t q (by omega)
  have hqm1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  rw [le_div_iff₀ hden]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Nat.cast_mul, Nat.cast_sub hqt1, Nat.cast_sub hqm1, Nat.cast_pow] using
      (Nat.cast_le (α := ℝ)).mpr h
  · have hc : ((d * (q ^ t - 1) : ℕ) : ℝ) ≤ ((q ^ m - 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_mul, Nat.cast_sub hqt1, Nat.cast_sub hqm1, Nat.cast_pow] using h
    exact Nat.cast_le.mp hc

/-- Real-division characterization of `gammaSubspaces` for $t \ge 1$. -/
theorem mem_gammaSubspaces_iff_card_cast_real {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t)
    {A : Submodule F V} : A ∈ gammaSubspaces ℱ t ↔ A ∈ grassmannian F V t ∧
      ((containingSubfamily ℱ A).card : ℝ) =
        ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) / ((Nat.card F : ℝ) ^ t - 1) := by
  rw [mem_gammaSubspaces_iff]
  exact and_congr_right fun _ ↦ card_mul_pow_sub_one_eq_iff_cast_real _ t _ ht

/-- If `gammaSubspaces ℱ t` is nonempty, then $|F|^t - 1$ divides $|F|^{\dim_F V - t} - 1$. -/
theorem dvd_pow_sub_one_of_nonempty_gammaSubspaces {ℱ : Finset (Submodule F V)} {t : ℕ}
    (h : (gammaSubspaces ℱ t).Nonempty) :
    ((Nat.card F) ^ t - 1) ∣ ((Nat.card F) ^ (Module.finrank F V - t) - 1) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨(containingSubfamily ℱ A).card, by rw [mul_comm, (mem_gammaSubspaces_iff.mp hA).2]⟩

/-- Necessary divisibility condition for a relative $q$-Steiner system $S_q(t, 2t - 1, \dim_F W)$:
$|F|^t - 1$ divides $|F|^{\dim_F W + 1 - t} - 1$. -/
theorem IsQSteinerSystemOn.dvd_pow_sub_one {t : ℕ} {W : Submodule F V}
    {𝒮 : Finset (Submodule F V)} (h𝒮 : IsQSteinerSystemOn t (2 * t - 1) W 𝒮) :
    ((Nat.card F) ^ t - 1) ∣ ((Nat.card F) ^ (Module.finrank F W + 1 - t) - 1) := by
  have ht : 1 ≤ t := h𝒮.1
  have hkW : 2 * t - 1 ≤ Module.finrank F W := h𝒮.2.2.1
  obtain ⟨I, hI⟩ := grassmannianLe_nonempty (W := W) (k := t - 1) (by omega)
  rcases mem_grassmannianLe_iff.mp hI with ⟨hIW, hIdim⟩
  have hrep := h𝒮.card_containingSubfamily_mul_qBinom_eq hIW (by omega : Module.finrank F I ≤ t)
  rw [hIdim, show 2 * t - 1 - (t - 1) = t by omega, show t - (t - 1) = 1 by omega,
    show Module.finrank F W - (t - 1) = Module.finrank F W + 1 - t by omega] at hrep
  have hmul := congrArg (· * (Nat.card F - 1)) hrep
  rw [mul_assoc, qBinom_one_right_mul_sub_one, qBinom_one_right_mul_sub_one] at hmul
  exact ⟨(containingSubfamily 𝒮 I).card, by rw [mul_comm, hmul]⟩

/-! ### 2. Partition and Cardinality Properties of $\Omega$ and $\Gamma$ -/

/-- In an extremal $(2t)$-uniform cover-free family, every $F_0 \in \mathcal{F}$ has exactly
$|F|^t \binom{2t - 1}{t}_{|F|}$ private $t$-subspaces. -/
theorem card_privateSubspaces_eq_of_even_extremal {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) {F₀ : Submodule F V} (hF₀ : F₀ ∈ ℱ) :
    (privateSubspaces ℱ t F₀).card = (Nat.card F) ^ t * qBinom (Nat.card F) (2 * t - 1) t :=
  ((extremal_private_and_containingSubfamily_of_card_mul_eq ht hn hℱ_unif hℱ hEq).1 F₀ hF₀).1

/-- In an extremal $(2t)$-uniform cover-free family, every $F_0 \in \mathcal{F}$ has exactly
$\binom{2t - 1}{t - 1}_{|F|}$ non-private $t$-subspaces. -/
theorem card_nonPrivateSubspaces_eq_of_even_extremal {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) {F₀ : Submodule F V} (hF₀ : F₀ ∈ ℱ) :
    (nonPrivateSubspaces ℱ t F₀).card = qBinom (Nat.card F) (2 * t - 1) (t - 1) :=
  ((extremal_private_and_containingSubfamily_of_card_mul_eq ht hn hℱ_unif hℱ hEq).1 F₀ hF₀).2

/-- Two-valued replication multiplicity for $t$-subspaces in an extremal $(2t)$-uniform cover-free
family. -/
theorem card_containingSubfamily_eq_one_or_mul_eq_of_even_extremal
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {A : Submodule F V} (hA : A ∈ grassmannian F V t) :
    (containingSubfamily ℱ A).card = 1 ∨
      (containingSubfamily ℱ A).card * ((Nat.card F) ^ t - 1) =
        (Nat.card F) ^ (Module.finrank F V - t) - 1 := by
  rcases (extremal_private_and_containingSubfamily_of_card_mul_eq ht hn hℱ_unif hℱ hEq).2 A hA with
    h1 | hreal
  · exact Or.inl h1
  · exact Or.inr ((card_mul_pow_sub_one_eq_iff_cast_real _ t _ ht).mpr hreal)

/-- Every $t$-subspace of $V$ belongs to `omegaSubspaces ℱ t` or `gammaSubspaces ℱ t` when
$\mathcal{F}$ is extremal $(2t)$-uniform cover-free. -/
theorem mem_omegaSubspaces_or_mem_gammaSubspaces {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {A : Submodule F V} (hA : A ∈ grassmannian F V t) :
    A ∈ omegaSubspaces ℱ t ∨ A ∈ gammaSubspaces ℱ t :=
  (card_containingSubfamily_eq_one_or_mul_eq_of_even_extremal ht hn hℱ_unif hℱ hEq hA).imp
    (fun h1 ↦ mem_omegaSubspaces_iff.mpr ⟨hA, h1⟩) (fun hm ↦ mem_gammaSubspaces_iff.mpr ⟨hA, hm⟩)

/-- Whenever $2t + 1 \le \dim_F V$, `omegaSubspaces ℱ t` and `gammaSubspaces ℱ t` are disjoint. -/
theorem disjoint_omegaSubspaces_gammaSubspaces (ℱ : Finset (Submodule F V)) {t : ℕ}
    (hn : 2 * t + 1 ≤ Module.finrank F V) : Disjoint (omegaSubspaces ℱ t) (gammaSubspaces ℱ t) := by
  rw [Finset.disjoint_left]; intro A hω hγ
  have hmul := (mem_gammaSubspaces_iff.mp hγ).2
  rw [(mem_omegaSubspaces_iff.mp hω).2, one_mul] at hmul
  have hq2 : 2 ≤ Nat.card F := two_le_card_ring F
  have hlt : (Nat.card F) ^ t < (Nat.card F) ^ (Module.finrank F V - t) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hge1 : 1 ≤ (Nat.card F) ^ t := Nat.one_le_pow t _ (by omega)
  omega

/-- For an extremal $(2t)$-uniform cover-free family, `omegaSubspaces ℱ t` and
`gammaSubspaces ℱ t` partition `grassmannian F V t`. -/
theorem omegaSubspaces_union_gammaSubspaces [DecidableEq (Submodule F V)]
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) :
    omegaSubspaces ℱ t ∪ gammaSubspaces ℱ t = grassmannian F V t :=
  Finset.Subset.antisymm
    (Finset.union_subset (omegaSubspaces_subset_grassmannian ℱ t)
      (gammaSubspaces_subset_grassmannian ℱ t))
    fun _ hA ↦ Finset.mem_union.mpr
      (mem_omegaSubspaces_or_mem_gammaSubspaces ht hn hℱ_unif hℱ hEq hA)

/-- For any family $\mathcal{F}$ and $t \in \mathbb{N}$, `privateSubspaces ℱ t F₀` are pairwise
disjoint over $F_0 \in \mathcal{F}$. -/
theorem pairwiseDisjoint_privateSubspaces (ℱ : Finset (Submodule F V)) (t : ℕ) :
    (ℱ : Set (Submodule F V)).PairwiseDisjoint (privateSubspaces ℱ t) := by
  intro F₁ _ F₂ h₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro T hT₁ hT₂
  exact hne ((mem_privateSubspaces_iff.mp hT₁).2.2.2 h₂
    (mem_grassmannianLe_iff.mp (mem_privateSubspaces_iff.mp hT₂).1).1).symm

/-- $A \in \Omega$ iff $A$ is a private $t$-subspace of some $F_0 \in \mathcal{F}$. -/
theorem mem_omegaSubspaces_iff_exists_privateSubspaces {ℱ : Finset (Submodule F V)} {t : ℕ}
    {A : Submodule F V} :
    A ∈ omegaSubspaces ℱ t ↔ ∃ F₀ ∈ ℱ, A ∈ privateSubspaces ℱ t F₀ := by
  rw [mem_omegaSubspaces_iff]
  refine ⟨fun ⟨hAg, hcard1⟩ ↦ ?_, ?_⟩
  · obtain ⟨F₀, hsing⟩ := Finset.card_eq_one.mp hcard1
    rcases mem_containingSubfamily_iff.mp (hsing ▸ Finset.mem_singleton_self F₀) with ⟨hF₀ℱ, hAF₀⟩
    exact ⟨F₀, hF₀ℱ, mem_privateSubspaces_iff.mpr
      ⟨mem_grassmannianLe_iff.mpr ⟨hAF₀, mem_grassmannian_iff.mp hAg⟩,
        isPrivateSubspace_iff_containingSubfamily_eq_singleton.mpr hsing⟩⟩
  · rintro ⟨_, _, hApriv⟩
    rcases mem_privateSubspaces_iff.mp hApriv with ⟨hAg, hpriv⟩
    exact ⟨mem_grassmannian_iff.mpr (mem_grassmannianLe_iff.mp hAg).2, by
      rw [isPrivateSubspace_iff_containingSubfamily_eq_singleton.mp hpriv, Finset.card_singleton]⟩

/-- `omegaSubspaces ℱ t` equals the disjoint biUnion of `privateSubspaces ℱ t F₀` over
$F_0 \in \mathcal{F}$. -/
theorem omegaSubspaces_eq_biUnion_privateSubspaces [DecidableEq (Submodule F V)]
    (ℱ : Finset (Submodule F V)) (t : ℕ) :
    omegaSubspaces ℱ t = ℱ.biUnion (privateSubspaces ℱ t) := by
  ext A; rw [mem_omegaSubspaces_iff_exists_privateSubspaces, Finset.mem_biUnion]

/-- In an extremal $(2t)$-uniform cover-free family, $A \in \Gamma$ iff $A$ is a non-private
$t$-subspace of some $F_0 \in \mathcal{F}$. -/
theorem mem_gammaSubspaces_iff_exists_nonPrivateSubspaces {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) {A : Submodule F V} :
    A ∈ gammaSubspaces ℱ t ↔ ∃ F₀ ∈ ℱ, A ∈ nonPrivateSubspaces ℱ t F₀ := by
  refine ⟨fun hA ↦ ?_, ?_⟩
  · rcases mem_gammaSubspaces_iff.mp hA with ⟨hAg, hmul⟩
    have hq2 : 2 ≤ Nat.card F := two_le_card_ring F
    have hqt_lt : (Nat.card F) ^ t < (Nat.card F) ^ (Module.finrank F V - t) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    have hqt_ge1 : 1 ≤ (Nat.card F) ^ t := Nat.one_le_pow t _ (by omega)
    have hd_gt1 : 1 < (containingSubfamily ℱ A).card := by
      by_contra! hd_le1
      rcases (by omega : (containingSubfamily ℱ A).card = 0 ∨
          (containingSubfamily ℱ A).card = 1) with h0 | h1
      · rw [h0, zero_mul] at hmul; omega
      · rw [h1, one_mul] at hmul; omega
    obtain ⟨F₀, hF₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < (containingSubfamily ℱ A).card)
    rcases mem_containingSubfamily_iff.mp hF₀_mem with ⟨hF₀ℱ, hAF₀⟩
    refine ⟨F₀, hF₀ℱ, mem_nonPrivateSubspaces_iff.mpr
      ⟨mem_grassmannianLe_iff.mpr ⟨hAF₀, mem_grassmannian_iff.mp hAg⟩, fun hpriv ↦ ?_⟩⟩
    rw [isPrivateSubspace_iff_containingSubfamily_eq_singleton.mp hpriv,
      Finset.card_singleton] at hd_gt1; omega
  · rintro ⟨F₀, hF₀ℱ, hAnon⟩
    rcases mem_nonPrivateSubspaces_iff.mp hAnon with ⟨hAg, hnotpriv⟩
    rcases mem_grassmannianLe_iff.mp hAg with ⟨hAF₀, hAdim⟩
    rcases mem_omegaSubspaces_or_mem_gammaSubspaces ht hn hℱ_unif hℱ hEq
        (mem_grassmannian_iff.mpr hAdim) with hω | hγ
    · exact False.elim (hnotpriv (isPrivateSubspace_iff_containingSubfamily_eq_singleton.mpr
        ((card_containingSubfamily_eq_one_iff_eq_singleton hF₀ℱ hAF₀).mp
          (mem_omegaSubspaces_iff.mp hω).2)))
    · exact hγ

/-- In an extremal $(2t)$-uniform cover-free family, `gammaSubspaces ℱ t` equals the biUnion of
`nonPrivateSubspaces ℱ t F₀` over $F_0 \in \mathcal{F}$. -/
theorem gammaSubspaces_eq_biUnion_nonPrivateSubspaces [DecidableEq (Submodule F V)]
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) :
    gammaSubspaces ℱ t = ℱ.biUnion (nonPrivateSubspaces ℱ t) := by
  ext A; rw [mem_gammaSubspaces_iff_exists_nonPrivateSubspaces ht hn hℱ_unif hℱ hEq,
    Finset.mem_biUnion]

/-- Exact cardinality $|\Omega| = |F|^t \binom{\dim_F V - 1}{t}_{|F|}$ for an extremal
$(2t)$-uniform cover-free family. -/
theorem card_omegaSubspaces_eq {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) :
    (omegaSubspaces ℱ t).card =
      (Nat.card F) ^ t * qBinom (Nat.card F) (Module.finrank F V - 1) t := by
  classical
  rw [omegaSubspaces_eq_biUnion_privateSubspaces,
    Finset.card_biUnion (pairwiseDisjoint_privateSubspaces ℱ t),
    Finset.sum_congr rfl (fun _ hF₀ ↦
      card_privateSubspaces_eq_of_even_extremal ht hn hℱ_unif hℱ hEq hF₀),
    Finset.sum_const, smul_eq_mul, ← mul_assoc, mul_comm ℱ.card, mul_assoc, hEq]

/-- Exact cardinality $|\Gamma| = \binom{\dim_F V - 1}{t - 1}_{|F|}$ for an extremal $(2t)$-uniform
cover-free family. -/
theorem card_gammaSubspaces_eq {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) :
    (gammaSubspaces ℱ t).card = qBinom (Nat.card F) (Module.finrank F V - 1) (t - 1) := by
  classical
  have hpart : (omegaSubspaces ℱ t).card + (gammaSubspaces ℱ t).card =
      qBinom (Nat.card F) (Module.finrank F V) t := by
    rw [← Finset.card_union_of_disjoint (disjoint_omegaSubspaces_gammaSubspaces ℱ hn),
      omegaSubspaces_union_gammaSubspaces ht hn hℱ_unif hℱ hEq, card_grassmannian]
  have hrec := qBinom_succ_succ (Nat.card F) (Module.finrank F V - 1) (t - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Module.finrank F V), Nat.sub_add_cancel ht] at hrec
  rw [card_omegaSubspaces_eq ht hn hℱ_unif hℱ hEq, hrec] at hpart; omega

/-! ### 3. Pairwise Intersection Dimension Bound -/

/-- Distinct members $F_1 \ne F_2$ of an extremal $(2t)$-uniform cover-free family satisfy
$\dim_F(F_1 \sqcap F_2) \le t$. -/
theorem finrank_inf_le_of_even_extremal {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {F₁ F₂ : Submodule F V} (h₁ : F₁ ∈ ℱ) (h₂ : F₂ ∈ ℱ) (hne : F₁ ≠ F₂) :
    Module.finrank F ↥(F₁ ⊓ F₂) ≤ t := by
  by_contra! hgt
  have hF₁g : F₁ ∈ grassmannian F V (2 * t) := hℱ_unif h₁
  have hF₁dim : Module.finrank F F₁ = 2 * t := mem_grassmannian_iff.mp hF₁g
  obtain ⟨ψ₁, hbij₁, hcompl₁⟩ := exists_bijective_isCompl_grassmannianLe (W := F₁)
    (k := Module.finrank F ↥(F₁ ⊓ F₂)) (finrank_mono inf_le_left)
  have hinf_mem : F₁ ⊓ F₂ ∈ grassmannianLe F₁ (Module.finrank F ↥(F₁ ⊓ F₂)) :=
    mem_grassmannianLe_iff.mpr ⟨inf_le_left, rfl⟩
  let A := ψ₁ (F₁ ⊓ F₂)
  rcases mem_grassmannianLe_iff.mp (hbij₁.mapsTo hinf_mem) with ⟨hAF₁, hAdim⟩
  have hAdim_le : Module.finrank F A ≤ t - 1 := by
    change Module.finrank F (ψ₁ (F₁ ⊓ F₂)) ≤ t - 1; rw [hAdim, hF₁dim]; omega
  have hprivA : IsPrivateSubspace ℱ F₁ A := by
    rcases isPrivateSubspace_or_of_sup_eq hℱ_unif hℱ h₁ (hcompl₁ _ hinf_mem).2 with hInf | hA
    · exact False.elim (hne (hInf.2.2 h₂ inf_le_right).symm)
    · exact hA
  obtain ⟨ψV, hbijV, hcomplV⟩ :=
    exists_bijective_isCompl_grassmannian (F := F) (V := V) (k := 2 * t) (by omega)
  let C := ψV F₁
  have hF₁C : IsCompl F₁ C := hcomplV F₁ hF₁g
  have hCdim : Module.finrank F C = Module.finrank F V - 2 * t :=
    mem_grassmannian_iff.mp (hbijV.mapsTo hF₁g)
  obtain ⟨L, hLC⟩ := grassmannianLe_nonempty (W := C) (k := 1) (by omega)
  rcases mem_grassmannianLe_iff.mp hLC with ⟨hL_le_C, hLdim⟩
  have hAL_disj : Disjoint A L := (hF₁C.disjoint.mono_left hAF₁).mono_right hL_le_C
  have hAL_dim : Module.finrank F ↥(A ⊔ L) ≤ t := by
    have hm := finrank_sup_add_finrank_inf_eq A L
    rw [hAL_disj.eq_bot, finrank_bot, add_zero, hLdim] at hm; omega
  have hcont_pos : 0 < (containingSubspaces (A ⊔ L) t).card := by
    rw [card_containingSubspaces hAL_dim]; exact Nat.qBinom_pos _ (by omega)
  obtain ⟨B, hBmem⟩ := Finset.card_pos.mp hcont_pos
  rcases mem_containingSubspaces_iff.mp hBmem with ⟨hALB, hBdim⟩
  have hnot_BF₁ : ¬ B ≤ F₁ := fun hBF₁ ↦ by
    have hLbot : L ≤ ⊥ :=
      (le_inf ((le_sup_right.trans hALB).trans hBF₁) hL_le_C).trans hF₁C.inf_eq_bot.le
    rw [eq_bot_iff.mpr hLbot, finrank_bot] at hLdim; omega
  have hB_nonemp : (containingSubfamily ℱ B).Nonempty := by
    rcases mem_omegaSubspaces_or_mem_gammaSubspaces ht hn hℱ_unif hℱ hEq
        (mem_grassmannian_iff.mpr hBdim) with hω | hγ
    · exact Finset.card_pos.mp (by rw [(mem_omegaSubspaces_iff.mp hω).2]; decide)
    · refine Finset.card_pos.mp ?_
      have hmul := (mem_gammaSubspaces_iff.mp hγ).2
      have hq2 : 2 ≤ Nat.card F := two_le_card_ring F
      have h2le : 2 ≤ (Nat.card F) ^ (Module.finrank F V - t) :=
        (by simpa using hq2 : 2 ≤ (Nat.card F) ^ 1).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
      by_contra! h0; rw [Nat.le_zero.mp h0, zero_mul] at hmul; omega
  obtain ⟨F', hF'mem⟩ := hB_nonemp
  rcases mem_containingSubfamily_iff.mp hF'mem with ⟨hF'ℱ, hBF'⟩
  obtain rfl : F' = F₁ := hprivA.2.2 hF'ℱ ((le_sup_left.trans hALB).trans hBF')
  exact hnot_BF₁ hBF'

/-! ### 4. Rank-$2$ Equality Characterization ($t = 1$) -/

/-- When $\dim_F V \ge 3$ and $\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ 2$ is cover-free
of cardinality $\binom{\dim_F V - 1}{1}_{|F|}$, there exists a common line
$E \in \mathrm{grassmannian}\ F\ V\ 1$ with $\mathcal{F} = \mathrm{containingSubspaces}\ E\ 2$. -/
theorem exists_common_line_of_even_extremal_two {ℱ : Finset (Submodule F V)}
    (hn : 3 ≤ Module.finrank F V) (hℱ_unif : ℱ ⊆ grassmannian F V 2) (hℱ : IsSubspaceCoverFree ℱ)
    (hcard : ℱ.card = qBinom (Nat.card F) (Module.finrank F V - 1) 1) :
    ∃ E ∈ grassmannian F V 1, (∀ F₀ ∈ ℱ, E ≤ F₀) ∧ ℱ = containingSubspaces E 2 := by
  have hEq : ℱ.card * qBinom (Nat.card F) (2 * 1 - 1) 1 =
      qBinom (Nat.card F) (Module.finrank F V - 1) 1 := by
    rw [show 2 * 1 - 1 = 1 by rfl, qBinom_self, mul_one, hcard]
  have hγ_card := card_gammaSubspaces_eq (t := 1) le_rfl (by omega)
    (by simpa using hℱ_unif) hℱ hEq
  rw [Nat.sub_self, qBinom_zero_right] at hγ_card
  obtain ⟨E, hEγ⟩ := Finset.card_pos.mp (by omega : 0 < (gammaSubspaces ℱ 1).card)
  rcases mem_gammaSubspaces_iff.mp hEγ with ⟨hEg, hEmul⟩
  have hEdim : Module.finrank F E = 1 := mem_grassmannian_iff.mp hEg
  rw [pow_one] at hEmul
  have hqb := qBinom_one_right_mul_sub_one (Nat.card F) (Module.finrank F V - 1)
  have hqm1_pos : 0 < Nat.card F - 1 := by have := two_le_card_ring F; omega
  have hFE_card : (containingSubfamily ℱ E).card = ℱ.card := by
    rw [hcard]; exact Nat.mul_right_cancel hqm1_pos (hEmul.trans hqb.symm)
  have hFE_eq : containingSubfamily ℱ E = ℱ :=
    Finset.eq_of_subset_of_card_le (containingSubfamily_subset ℱ E) hFE_card.ge
  have hall : ∀ F₀ ∈ ℱ, E ≤ F₀ := fun F₀ hF₀ ↦
    (mem_containingSubfamily_iff.mp (hFE_eq.symm ▸ hF₀)).2
  have hsub : ℱ ⊆ containingSubspaces E 2 := fun F₀ hF₀ ↦
    mem_containingSubspaces_iff.mpr ⟨hall F₀ hF₀, mem_grassmannian_iff.mp (hℱ_unif hF₀)⟩
  have hcs_card : (containingSubspaces E 2).card = ℱ.card := by
    rw [card_containingSubspaces (by omega), hEdim, show 2 - 1 = 1 by rfl, hcard]
  exact ⟨E, hEg, hall, Finset.eq_of_subset_of_card_le hsub hcs_card.le⟩

private lemma containingSubspaces_two_eq_image_sup [DecidableEq (Submodule F V)]
    {E W : Submodule F V} (hEdim : Module.finrank F E = 1) (hEW : IsCompl E W) :
    containingSubspaces E 2 = (grassmannianLe W 1).image (fun S ↦ E ⊔ S) := by
  ext F₀; simp only [mem_containingSubspaces_iff, Finset.mem_image, mem_grassmannianLe_iff]
  refine ⟨fun ⟨hEF₀, hF₀dim⟩ ↦ ?_, ?_⟩
  · have hsup : E ⊔ (W ⊓ F₀) = F₀ := by
      have h := inf_sup_of_le (S := W) hEF₀; rw [hEW.sup_eq_top, inf_top_eq] at h; exact h.symm
    have hdisj : Disjoint E (W ⊓ F₀) := hEW.disjoint.mono_right inf_le_left
    have hm := finrank_sup_add_finrank_inf_eq E (W ⊓ F₀)
    rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, hEdim, hF₀dim] at hm
    exact ⟨W ⊓ F₀, ⟨inf_le_left, by omega⟩, hsup⟩
  · rintro ⟨S, ⟨hSW, hSdim⟩, rfl⟩
    have hdisj : Disjoint E S := hEW.disjoint.mono_right hSW
    have hm := finrank_sup_add_finrank_inf_eq E S
    rw [hdisj.eq_bot, finrank_bot, add_zero, hEdim, hSdim] at hm; exact ⟨le_sup_left, hm⟩

/-- Forward structural characterization at $t = 1$: an extremal $2$-uniform cover-free family
($\dim_F V \ge 3$) is the direct-sum lift $\{E \sqcup S : S \in \mathcal{S}\}$ of an
$S_q(1, 1, \dim_F V - 1)$ on any complement $W$ of its common line $E$. -/
theorem exists_isQSteinerSystemOn_of_even_extremal_two [DecidableEq (Submodule F V)]
    {ℱ : Finset (Submodule F V)} (hn : 3 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V 2) (hℱ : IsSubspaceCoverFree ℱ)
    (hcard : ℱ.card = qBinom (Nat.card F) (Module.finrank F V - 1) 1) :
    ∃ E ∈ grassmannian F V 1, (∀ F₀ ∈ ℱ, E ≤ F₀) ∧
      (∀ W, IsCompl E W → IsQSteinerSystemOn 1 1 W (grassmannianLe W 1) ∧
        ℱ = (grassmannianLe W 1).image (fun S ↦ E ⊔ S)) ∧
      ∃ W ∈ grassmannian F V (Module.finrank F V - 1), ∃ 𝒮 : Finset (Submodule F V),
        IsCompl E W ∧ IsQSteinerSystemOn 1 1 W 𝒮 ∧ ℱ = 𝒮.image (fun S ↦ E ⊔ S) := by
  obtain ⟨E, hEg, hall, hℱ_eq⟩ := exists_common_line_of_even_extremal_two hn hℱ_unif hℱ hcard
  have hEdim : Module.finrank F E = 1 := mem_grassmannian_iff.mp hEg
  have hforW : ∀ W, IsCompl E W → IsQSteinerSystemOn 1 1 W (grassmannianLe W 1) ∧
      ℱ = (grassmannianLe W 1).image (fun S ↦ E ⊔ S) := fun W hEW ↦ by
    have hm := finrank_sup_add_finrank_inf_eq E W
    rw [hEW.sup_eq_top, hEW.inf_eq_bot, finrank_top F V, finrank_bot, add_zero, hEdim] at hm
    exact ⟨isQSteinerSystemOn_grassmannianLe_self le_rfl (by omega),
      hℱ_eq.trans (containingSubspaces_two_eq_image_sup hEdim hEW)⟩
  obtain ⟨ψ, hbij, hcompl⟩ :=
    exists_bijective_isCompl_grassmannian (F := F) (V := V) (k := 1) (by omega)
  obtain ⟨h𝒮, himg⟩ := hforW (ψ E) (hcompl E hEg)
  exact ⟨E, hEg, hall, hforW, ψ E, hbij.mapsTo hEg, grassmannianLe (ψ E) 1,
    hcompl E hEg, h𝒮, himg⟩

/-- Necessary and sufficient `Finset.image` characterization of extremal $2$-uniform cover-free
families when $\dim_F V \ge 3$. -/
theorem even_extremal_two_iff_exists_isQSteinerSystemOn_image [DecidableEq (Submodule F V)]
    {ℱ : Finset (Submodule F V)} (hn : 3 ≤ Module.finrank F V) :
    (ℱ ⊆ grassmannian F V 2 ∧ IsSubspaceCoverFree ℱ ∧
        ℱ.card = qBinom (Nat.card F) (Module.finrank F V - 1) 1) ↔
      ∃ E ∈ grassmannian F V 1, ∃ W ∈ grassmannian F V (Module.finrank F V - 1),
        ∃ 𝒮 : Finset (Submodule F V),
          IsCompl E W ∧ IsQSteinerSystemOn 1 1 W 𝒮 ∧ ℱ = 𝒮.image (fun S ↦ E ⊔ S) := by
  refine ⟨fun ⟨hℱ_unif, hℱ, hcard⟩ ↦ ?_, ?_⟩
  · obtain ⟨E, hEg, -, -, W, hWg, 𝒮, hEW, h𝒮, hEq⟩ :=
      exists_isQSteinerSystemOn_of_even_extremal_two hn hℱ_unif hℱ hcard
    exact ⟨E, hEg, W, hWg, 𝒮, hEW, h𝒮, hEq⟩
  · rintro ⟨E, hEg, W, hWg, 𝒮, hEW, h𝒮, rfl⟩
    have h𝒮' : IsQSteinerSystemOn 1 (2 * 1 - 1) W 𝒮 := h𝒮
    obtain ⟨hunif, hcf, hcard⟩ :=
      h𝒮'.isSubspaceCoverFree_image_sup hEW.disjoint (mem_grassmannian_iff.mp hEg)
    rw [mem_grassmannian_iff.mp hWg, show 2 * 1 - 1 = 1 by rfl, qBinom_self, Nat.div_one] at hcard
    exact ⟨hunif, hcf, hcard⟩

/-- `DecidableEq`-free necessary and sufficient characterization of extremal $2$-uniform cover-free
families when $\dim_F V \ge 3$. -/
theorem even_extremal_two_iff_exists_isQSteinerSystemOn
    {ℱ : Finset (Submodule F V)} (hn : 3 ≤ Module.finrank F V) :
    (ℱ ⊆ grassmannian F V 2 ∧ IsSubspaceCoverFree ℱ ∧
        ℱ.card = qBinom (Nat.card F) (Module.finrank F V - 1) 1) ↔
      ∃ E ∈ grassmannian F V 1, ∃ W ∈ grassmannian F V (Module.finrank F V - 1),
        ∃ 𝒮 : Finset (Submodule F V), IsCompl E W ∧ IsQSteinerSystemOn 1 1 W 𝒮 ∧
          ∀ F₀, F₀ ∈ ℱ ↔ ∃ S ∈ 𝒮, E ⊔ S = F₀ := by
  classical
  rw [even_extremal_two_iff_exists_isQSteinerSystemOn_image hn]
  refine exists_congr fun E ↦ and_congr_right fun _ ↦ exists_congr fun W ↦
    and_congr_right fun _ ↦ exists_congr fun 𝒮 ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [Finset.ext_iff]; simp only [Finset.mem_image]

/-! ### 5. Complement-Relative Line Degrees $\Omega(B), \Gamma(B)$ and Canonical Upward Degrees -/

/-- Complement-relative $\Omega$-degree line family
$\Omega(B) = \{E \in \mathrm{grassmannianLe}\ M\ 1 : E \sqcup B \in \Omega\}$. -/
noncomputable def omegaLines (ℱ : Finset (Submodule F V)) (t : ℕ)
    (B M : Submodule F V) : Finset (Submodule F V) :=
  ((grassmannianLe M 1).finite_toSet.sep (fun E ↦ E ⊔ B ∈ omegaSubspaces ℱ t)).toFinset

/-- Definitional unfolding of `omegaLines`. -/
theorem omegaLines_def (ℱ : Finset (Submodule F V)) (t : ℕ) (B M : Submodule F V) :
    omegaLines ℱ t B M =
      ((grassmannianLe M 1).finite_toSet.sep (fun E ↦ E ⊔ B ∈ omegaSubspaces ℱ t)).toFinset := rfl

/-- Membership characterization of `omegaLines ℱ t B M`. -/
@[simp, grind =] theorem mem_omegaLines_iff {ℱ : Finset (Submodule F V)} {t : ℕ}
    {B M E : Submodule F V} :
    E ∈ omegaLines ℱ t B M ↔ E ∈ grassmannianLe M 1 ∧ E ⊔ B ∈ omegaSubspaces ℱ t := by
  simp [omegaLines_def]

/-- Every member of `omegaLines ℱ t B M` belongs to `grassmannianLe M 1`. -/
theorem omegaLines_subset_grassmannianLe (ℱ : Finset (Submodule F V)) (t : ℕ)
    (B M : Submodule F V) : omegaLines ℱ t B M ⊆ grassmannianLe M 1 :=
  fun _ hE ↦ (mem_omegaLines_iff.mp hE).1

/-- Complement-relative $\Gamma$-degree line family
$\Gamma(B) = \{E \in \mathrm{grassmannianLe}\ M\ 1 : E \sqcup B \in \Gamma\}$. -/
noncomputable def gammaLines (ℱ : Finset (Submodule F V)) (t : ℕ)
    (B M : Submodule F V) : Finset (Submodule F V) :=
  ((grassmannianLe M 1).finite_toSet.sep (fun E ↦ E ⊔ B ∈ gammaSubspaces ℱ t)).toFinset

/-- Definitional unfolding of `gammaLines`. -/
theorem gammaLines_def (ℱ : Finset (Submodule F V)) (t : ℕ) (B M : Submodule F V) :
    gammaLines ℱ t B M =
      ((grassmannianLe M 1).finite_toSet.sep (fun E ↦ E ⊔ B ∈ gammaSubspaces ℱ t)).toFinset := rfl

/-- Membership characterization of `gammaLines ℱ t B M`. -/
@[simp, grind =] theorem mem_gammaLines_iff {ℱ : Finset (Submodule F V)} {t : ℕ}
    {B M E : Submodule F V} :
    E ∈ gammaLines ℱ t B M ↔ E ∈ grassmannianLe M 1 ∧ E ⊔ B ∈ gammaSubspaces ℱ t := by
  simp [gammaLines_def]

/-- Every member of `gammaLines ℱ t B M` belongs to `grassmannianLe M 1`. -/
theorem gammaLines_subset_grassmannianLe (ℱ : Finset (Submodule F V)) (t : ℕ)
    (B M : Submodule F V) : gammaLines ℱ t B M ⊆ grassmannianLe M 1 :=
  fun _ hE ↦ (mem_gammaLines_iff.mp hE).1

/-- Complement-free upward $\Omega$-cover family $\{T \in \Omega : B \le T\}$ of $B$. -/
noncomputable def omegaAbove (ℱ : Finset (Submodule F V)) (t : ℕ)
    (B : Submodule F V) : Finset (Submodule F V) :=
  ((omegaSubspaces ℱ t).finite_toSet.sep (fun T ↦ B ≤ T)).toFinset

/-- Definitional unfolding of `omegaAbove`. -/
theorem omegaAbove_def (ℱ : Finset (Submodule F V)) (t : ℕ) (B : Submodule F V) :
    omegaAbove ℱ t B = ((omegaSubspaces ℱ t).finite_toSet.sep (fun T ↦ B ≤ T)).toFinset := rfl

/-- Membership characterization of `omegaAbove ℱ t B`. -/
@[simp, grind =] theorem mem_omegaAbove_iff {ℱ : Finset (Submodule F V)} {t : ℕ}
    {B T : Submodule F V} :
    T ∈ omegaAbove ℱ t B ↔ T ∈ omegaSubspaces ℱ t ∧ B ≤ T := by simp [omegaAbove_def]

/-- Every member of `omegaAbove ℱ t B` belongs to `omegaSubspaces ℱ t`. -/
theorem omegaAbove_subset_omegaSubspaces (ℱ : Finset (Submodule F V)) (t : ℕ)
    (B : Submodule F V) : omegaAbove ℱ t B ⊆ omegaSubspaces ℱ t :=
  fun _ hT ↦ (mem_omegaAbove_iff.mp hT).1

/-- Complement-free upward $\Gamma$-cover family $\{T \in \Gamma : B \le T\}$ of $B$. -/
noncomputable def gammaAbove (ℱ : Finset (Submodule F V)) (t : ℕ)
    (B : Submodule F V) : Finset (Submodule F V) :=
  ((gammaSubspaces ℱ t).finite_toSet.sep (fun T ↦ B ≤ T)).toFinset

/-- Definitional unfolding of `gammaAbove`. -/
theorem gammaAbove_def (ℱ : Finset (Submodule F V)) (t : ℕ) (B : Submodule F V) :
    gammaAbove ℱ t B = ((gammaSubspaces ℱ t).finite_toSet.sep (fun T ↦ B ≤ T)).toFinset := rfl

/-- Membership characterization of `gammaAbove ℱ t B`. -/
@[simp, grind =] theorem mem_gammaAbove_iff {ℱ : Finset (Submodule F V)} {t : ℕ}
    {B T : Submodule F V} :
    T ∈ gammaAbove ℱ t B ↔ T ∈ gammaSubspaces ℱ t ∧ B ≤ T := by simp [gammaAbove_def]

/-- Every member of `gammaAbove ℱ t B` belongs to `gammaSubspaces ℱ t`. -/
theorem gammaAbove_subset_gammaSubspaces (ℱ : Finset (Submodule F V)) (t : ℕ)
    (B : Submodule F V) : gammaAbove ℱ t B ⊆ gammaSubspaces ℱ t :=
  fun _ hT ↦ (mem_gammaAbove_iff.mp hT).1

private lemma bijOn_sup_sep_grassmannianLe {ℋ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t)
    (hℋ : ℋ ⊆ grassmannian F V t) {B M : Submodule F V}
    (hB : B ∈ grassmannian F V (t - 1)) (hBM : IsCompl B M) :
    Set.BijOn (fun E ↦ E ⊔ B)
      (((grassmannianLe M 1).finite_toSet.sep (fun E ↦ E ⊔ B ∈ ℋ)).toFinset)
      ((ℋ.finite_toSet.sep (fun T ↦ B ≤ T)).toFinset) := by
  refine ⟨fun E hE ↦ ?_, fun E₁ h₁ E₂ h₂ hEq ↦ ?_, fun T hT ↦ ?_⟩
  · simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hE ⊢
    exact ⟨hE.2, le_sup_right⟩
  · simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h₁ h₂
    dsimp only at hEq
    rw [← sup_inf_compl_left_inv hBM (mem_grassmannianLe_iff.mp h₁.1).1, hEq,
      sup_inf_compl_left_inv hBM (mem_grassmannianLe_iff.mp h₂.1).1]
  · simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hT
    rcases hT with ⟨hTℋ, hBT⟩
    have hsup : (T ⊓ M) ⊔ B = T := by
      have h := inf_sup_of_le (S := M) hBT
      rw [hBM.sup_eq_top, inf_top_eq, inf_comm M T, sup_comm] at h; exact h.symm
    have hdisj : Disjoint (T ⊓ M) B := hBM.symm.disjoint.mono_left inf_le_right
    have hm := finrank_sup_add_finrank_inf_eq (T ⊓ M) B
    rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, mem_grassmannian_iff.mp hB,
      mem_grassmannian_iff.mp (hℋ hTℋ)] at hm
    refine ⟨T ⊓ M, ?_, hsup⟩
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨mem_grassmannianLe_iff.mpr ⟨inf_le_right, by omega⟩, hsup.symm ▸ hTℋ⟩
/-- Modular bijection $E \mapsto E \sqcup B$ from `omegaLines ℱ t B M` onto `omegaAbove ℱ t B` when
$1 \le t$, $B \in \mathrm{grassmannian}\ F\ V\ (t - 1)$, and `IsCompl B M`. -/
theorem bijOn_sup_omegaLines_omegaAbove (ℱ : Finset (Submodule F V)) {t : ℕ} (ht : 1 ≤ t)
    {B M : Submodule F V} (hB : B ∈ grassmannian F V (t - 1)) (hBM : IsCompl B M) :
    Set.BijOn (fun E ↦ E ⊔ B) (omegaLines ℱ t B M) (omegaAbove ℱ t B) :=
  bijOn_sup_sep_grassmannianLe ht (omegaSubspaces_subset_grassmannian ℱ t) hB hBM

/-- Modular bijection $E \mapsto E \sqcup B$ from `gammaLines ℱ t B M` onto `gammaAbove ℱ t B` when
$1 \le t$, $B \in \mathrm{grassmannian}\ F\ V\ (t - 1)$, and `IsCompl B M`. -/
theorem bijOn_sup_gammaLines_gammaAbove (ℱ : Finset (Submodule F V)) {t : ℕ} (ht : 1 ≤ t)
    {B M : Submodule F V} (hB : B ∈ grassmannian F V (t - 1)) (hBM : IsCompl B M) :
    Set.BijOn (fun E ↦ E ⊔ B) (gammaLines ℱ t B M) (gammaAbove ℱ t B) :=
  bijOn_sup_sep_grassmannianLe ht (gammaSubspaces_subset_grassmannian ℱ t) hB hBM

/-- Complement invariance `#(omegaLines ℱ t B M) = #(omegaAbove ℱ t B)` when $1 \le t$,
$B \in \mathrm{grassmannian}\ F\ V\ (t - 1)$, and `IsCompl B M`. -/
theorem card_omegaLines_eq_card_omegaAbove (ℱ : Finset (Submodule F V)) {t : ℕ} (ht : 1 ≤ t)
    {B M : Submodule F V} (hB : B ∈ grassmannian F V (t - 1)) (hBM : IsCompl B M) :
    (omegaLines ℱ t B M).card = (omegaAbove ℱ t B).card :=
  card_eq_of_bijOn_sup (bijOn_sup_omegaLines_omegaAbove ℱ ht hB hBM)

/-- Complement invariance `#(gammaLines ℱ t B M) = #(gammaAbove ℱ t B)` when $1 \le t$,
$B \in \mathrm{grassmannian}\ F\ V\ (t - 1)$, and `IsCompl B M`. -/
theorem card_gammaLines_eq_card_gammaAbove (ℱ : Finset (Submodule F V)) {t : ℕ} (ht : 1 ≤ t)
    {B M : Submodule F V} (hB : B ∈ grassmannian F V (t - 1)) (hBM : IsCompl B M) :
    (gammaLines ℱ t B M).card = (gammaAbove ℱ t B).card :=
  card_eq_of_bijOn_sup (bijOn_sup_gammaLines_gammaAbove ℱ ht hB hBM)

/-- Whenever $2t + 1 \le \dim_F V$, `omegaAbove ℱ t B` and `gammaAbove ℱ t B` are disjoint. -/
theorem disjoint_omegaAbove_gammaAbove (ℱ : Finset (Submodule F V)) {t : ℕ}
    (hn : 2 * t + 1 ≤ Module.finrank F V) (B : Submodule F V) :
    Disjoint (omegaAbove ℱ t B) (gammaAbove ℱ t B) :=
  (disjoint_omegaSubspaces_gammaSubspaces ℱ hn).mono
    (omegaAbove_subset_omegaSubspaces ℱ t B) (gammaAbove_subset_gammaSubspaces ℱ t B)

/-- Whenever $2t + 1 \le \dim_F V$, `omegaLines ℱ t B M` and `gammaLines ℱ t B M` are disjoint. -/
theorem disjoint_omegaLines_gammaLines (ℱ : Finset (Submodule F V)) {t : ℕ}
    (hn : 2 * t + 1 ≤ Module.finrank F V) (B M : Submodule F V) :
    Disjoint (omegaLines ℱ t B M) (gammaLines ℱ t B M) := by
  rw [Finset.disjoint_left]; intro E hω hγ
  exact Finset.disjoint_left.mp (disjoint_omegaSubspaces_gammaSubspaces ℱ hn)
    (mem_omegaLines_iff.mp hω).2 (mem_gammaLines_iff.mp hγ).2

/-- For an extremal $(2t)$-uniform cover-free family, `omegaAbove ℱ t B` and `gammaAbove ℱ t B`
partition `containingSubspaces B t`. -/
theorem omegaAbove_union_gammaAbove [DecidableEq (Submodule F V)]
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) (B : Submodule F V) :
    omegaAbove ℱ t B ∪ gammaAbove ℱ t B = containingSubspaces B t := by
  ext T
  simp only [Finset.mem_union, mem_omegaAbove_iff, mem_gammaAbove_iff, mem_containingSubspaces_iff]
  refine ⟨?_, fun ⟨hBT, hTdim⟩ ↦ ?_⟩
  · rintro (⟨hTω, hBT⟩ | ⟨hTγ, hBT⟩)
    · exact ⟨hBT, mem_grassmannian_iff.mp (mem_omegaSubspaces_iff.mp hTω).1⟩
    · exact ⟨hBT, mem_grassmannian_iff.mp (mem_gammaSubspaces_iff.mp hTγ).1⟩
  · rcases mem_omegaSubspaces_or_mem_gammaSubspaces ht hn hℱ_unif hℱ hEq
        (mem_grassmannian_iff.mpr hTdim) with hω | hγ
    · exact Or.inl ⟨hω, hBT⟩
    · exact Or.inr ⟨hγ, hBT⟩

/-- For an extremal $(2t)$-uniform cover-free family, $B \in \mathrm{grassmannian}\ F\ V\ (t - 1)$,
and `IsCompl B M`, `omegaLines ℱ t B M` and `gammaLines ℱ t B M` partition `grassmannianLe M 1`. -/
theorem omegaLines_union_gammaLines [DecidableEq (Submodule F V)]
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {B M : Submodule F V} (hB : B ∈ grassmannian F V (t - 1)) (hBM : IsCompl B M) :
    omegaLines ℱ t B M ∪ gammaLines ℱ t B M = grassmannianLe M 1 := by
  refine Finset.Subset.antisymm
    (Finset.union_subset (omegaLines_subset_grassmannianLe ℱ t B M)
      (gammaLines_subset_grassmannianLe ℱ t B M)) fun E hE ↦ ?_
  rcases mem_grassmannianLe_iff.mp hE with ⟨hEM, hEdim⟩
  have hdisj : Disjoint E B := hBM.symm.disjoint.mono_left hEM
  have hm := finrank_sup_add_finrank_inf_eq E B
  rw [hdisj.eq_bot, finrank_bot, add_zero, hEdim, mem_grassmannian_iff.mp hB] at hm
  rcases mem_omegaSubspaces_or_mem_gammaSubspaces ht hn hℱ_unif hℱ hEq
      (mem_grassmannian_iff.mpr (by omega) : E ⊔ B ∈ grassmannian F V t) with hω | hγ
  · exact Finset.mem_union.mpr (Or.inl (mem_omegaLines_iff.mpr ⟨hE, hω⟩))
  · exact Finset.mem_union.mpr (Or.inr (mem_gammaLines_iff.mpr ⟨hE, hγ⟩))

/-- Upward degree sum identity $|\Omega_{\ge B}| + |\Gamma_{\ge B}| =
\binom{\dim_F V - t + 1}{1}_{|F|}$ for an extremal $(2t)$-uniform cover-free family and
$B \in \mathrm{grassmannian}\ F\ V\ (t - 1)$. -/
theorem card_omegaAbove_add_card_gammaAbove {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {B : Submodule F V} (hB : B ∈ grassmannian F V (t - 1)) :
    (omegaAbove ℱ t B).card + (gammaAbove ℱ t B).card =
      qBinom (Nat.card F) (Module.finrank F V - t + 1) 1 := by
  classical
  have hBdim : Module.finrank F B = t - 1 := mem_grassmannian_iff.mp hB
  rw [← Finset.card_union_of_disjoint (disjoint_omegaAbove_gammaAbove ℱ hn B),
    omegaAbove_union_gammaAbove ht hn hℱ_unif hℱ hEq B, card_containingSubspaces (by omega),
    hBdim, show Module.finrank F V - (t - 1) = Module.finrank F V - t + 1 by omega,
    show t - (t - 1) = 1 by omega]

/-- Complement-relative degree sum identity $|\Omega(B)| + |\Gamma(B)| =
\binom{\dim_F V - t + 1}{1}_{|F|}$ for an extremal $(2t)$-uniform cover-free family when
$B \in \mathrm{grassmannian}\ F\ V\ (t - 1)$ and `IsCompl B M`. -/
theorem card_omegaLines_add_card_gammaLines {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {B M : Submodule F V} (hB : B ∈ grassmannian F V (t - 1)) (hBM : IsCompl B M) :
    (omegaLines ℱ t B M).card + (gammaLines ℱ t B M).card =
      qBinom (Nat.card F) (Module.finrank F V - t + 1) 1 := by
  rw [card_omegaLines_eq_card_omegaAbove ℱ ht hB hBM,
    card_gammaLines_eq_card_gammaAbove ℱ ht hB hBM]
  exact card_omegaAbove_add_card_gammaAbove ht hn hℱ_unif hℱ hEq hB

/-- For $t \ge 1$, $B \in \Delta(\Omega)$ iff $B \in \mathrm{grassmannian}\ F\ V\ (t - 1)$ and
$1 \le |\Omega_{\ge B}|$. -/
theorem mem_subspaceLowerShadow_omegaSubspaces_iff {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) {B : Submodule F V} :
    B ∈ subspaceLowerShadow t (omegaSubspaces ℱ t) ↔
      B ∈ grassmannian F V (t - 1) ∧ 1 ≤ (omegaAbove ℱ t B).card := by
  rw [mem_subspaceLowerShadow_iff, mem_grassmannian_iff]
  refine ⟨fun ⟨_, hdim, T, hTω, hBT⟩ ↦
    ⟨hdim, Finset.card_pos.mpr ⟨T, mem_omegaAbove_iff.mpr ⟨hTω, hBT⟩⟩⟩, fun ⟨hdim, hpos⟩ ↦ ?_⟩
  obtain ⟨T, hT⟩ := Finset.card_pos.mp hpos
  exact ⟨ht, hdim, T, (mem_omegaAbove_iff.mp hT).1, (mem_omegaAbove_iff.mp hT).2⟩

/-- Double counting of upward $\Gamma$-degrees over `grassmannian F V (t - 1)`. -/
theorem sum_card_gammaAbove_eq (ℱ : Finset (Submodule F V)) (t : ℕ) :
    ∑ B ∈ grassmannian F V (t - 1), (gammaAbove ℱ t B).card =
      qBinom (Nat.card F) t (t - 1) * (gammaSubspaces ℱ t).card := by
  classical
  have hL : ∀ B ∈ grassmannian F V (t - 1),
      (gammaAbove ℱ t B).card = ∑ T ∈ gammaSubspaces ℱ t, if B ≤ T then 1 else 0 := fun B _ ↦ by
    rw [← Finset.card_filter]; exact congrArg Finset.card (by ext T; simp)
  have hR : ∀ T ∈ gammaSubspaces ℱ t,
      (∑ B ∈ grassmannian F V (t - 1), if B ≤ T then 1 else 0) =
        qBinom (Nat.card F) t (t - 1) := fun T hT ↦ by
    have hfilt : (grassmannian F V (t - 1)).filter (fun B ↦ B ≤ T) =
        grassmannianLe T (t - 1) := by ext B; simp [and_comm]
    rw [← Finset.card_filter, hfilt, card_grassmannianLe,
      mem_grassmannian_iff.mp (mem_gammaSubspaces_iff.mp hT).1]
  rw [Finset.sum_congr rfl hL, Finset.sum_comm, Finset.sum_congr rfl hR,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### 6. Three-Value Rigidity of $|\Gamma(B)|$ -/

private lemma finrank_compl_of_mem_grassmannian_pred {t : ℕ} (ht : 1 ≤ t)
    (hn : t ≤ Module.finrank F V) {B M : Submodule F V}
    (hB : B ∈ grassmannian F V (t - 1)) (hBM : IsCompl B M) :
    Module.finrank F M = Module.finrank F V - t + 1 := by
  have hm := finrank_sup_add_finrank_inf_eq B M
  rw [hBM.sup_eq_top, hBM.inf_eq_bot, finrank_top F V, finrank_bot, add_zero,
    mem_grassmannian_iff.mp hB] at hm; omega

private lemma finrank_inf_compl_eq_of_mem_containingSubfamily {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) {B M F₀ : Submodule F V}
    (hB : B ∈ grassmannian F V (t - 1)) (hBM : IsCompl B M)
    (hF₀ : F₀ ∈ containingSubfamily ℱ B) :
    B ⊔ (F₀ ⊓ M) = F₀ ∧ Disjoint B (F₀ ⊓ M) ∧ Module.finrank F ↥(F₀ ⊓ M) = t + 1 := by
  rcases mem_containingSubfamily_iff.mp hF₀ with ⟨hF₀ℱ, hBF₀⟩
  have hsup : B ⊔ (F₀ ⊓ M) = F₀ := by
    have h := inf_sup_of_le (S := M) hBF₀
    rw [hBM.sup_eq_top, inf_top_eq, inf_comm M F₀] at h; exact h.symm
  have hdisj : Disjoint B (F₀ ⊓ M) := hBM.disjoint.mono_right inf_le_right
  have hm := finrank_sup_add_finrank_inf_eq B (F₀ ⊓ M)
  rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, mem_grassmannian_iff.mp hB,
    mem_grassmannian_iff.mp (hℱ_unif hF₀ℱ)] at hm
  exact ⟨hsup, hdisj, by omega⟩

private lemma finrank_sup_sup_eq_succ_of_ne {t : ℕ} (ht : 1 ≤ t) {B M E E' : Submodule F V}
    (hB : B ∈ grassmannian F V (t - 1)) (hBM : IsCompl B M)
    (hE : E ∈ grassmannianLe M 1) (hE' : E' ∈ grassmannianLe M 1) (hne : E' ≠ E) :
    Module.finrank F ↥((E ⊔ E') ⊔ B) = t + 1 := by
  rcases mem_grassmannianLe_iff.mp hE with ⟨hEM, hEdim⟩
  rcases mem_grassmannianLe_iff.mp hE' with ⟨hE'M, hE'dim⟩
  have hEE'_bot : E ⊓ E' = ⊥ := by
    by_contra hnot; rw [← finrank_eq_zero] at hnot
    have hle1 : Module.finrank F ↥(E ⊓ E') ≤ 1 := hEdim ▸ finrank_mono inf_le_left
    exact hne ((eq_of_le_of_finrank_eq inf_le_right (by omega)).symm.trans
      (eq_of_le_of_finrank_eq inf_le_left (by omega)))
  have hEE'_dim : Module.finrank F ↥(E ⊔ E') = 2 := by
    have hm := finrank_sup_add_finrank_inf_eq E E'
    rw [hEE'_bot, finrank_bot, add_zero, hEdim, hE'dim] at hm; exact hm
  have hdisj : Disjoint (E ⊔ E') B := hBM.symm.disjoint.mono_left (sup_le hEM hE'M)
  have hm := finrank_sup_add_finrank_inf_eq (E ⊔ E') B
  rw [hdisj.eq_bot, finrank_bot, add_zero, hEE'_dim, mem_grassmannian_iff.mp hB] at hm; omega

/-- Partition property around any $E \in \Gamma(B)$ in an extremal $(2t)$-uniform cover-free family
($B \in \mathrm{grassmannian}\ F\ V\ (t - 1)$, `IsCompl B M`): for any
$E' \in \mathrm{grassmannianLe}\ M\ 1$ with $E' \ne E$, there exists a unique
$F_0 \in \mathcal{F}_{E \sqcup B}$ containing $E'$. -/
theorem existsUnique_mem_containingSubfamily_of_mem_gammaLines
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {B M E E' : Submodule F V} (hB : B ∈ grassmannian F V (t - 1)) (hBM : IsCompl B M)
    (hE : E ∈ gammaLines ℱ t B M) (hE' : E' ∈ grassmannianLe M 1) (hne : E' ≠ E) :
    ∃! F₀, F₀ ∈ containingSubfamily ℱ (E ⊔ B) ∧ E' ≤ F₀ := by
  classical
  let q := Nat.card F
  let n := Module.finrank F V
  rcases mem_gammaLines_iff.mp hE with ⟨hEg, hEBγ⟩
  rcases mem_grassmannianLe_iff.mp hEg with ⟨hEM, hEdim⟩
  let S := containingSubfamily ℱ (E ⊔ B)
  let fib : Submodule F V → Finset (Submodule F V) :=
    fun F₀ ↦ (grassmannianLe (F₀ ⊓ M) 1).erase E
  have hfib_disj : (S : Set (Submodule F V)).PairwiseDisjoint fib := by
    intro F₁ h₁ F₂ h₂ hFne; rw [Function.onFun, Finset.disjoint_left]; intro L hL₁ hL₂
    rcases Finset.mem_erase.mp hL₁ with ⟨hLne, hLg₁⟩
    have hLg₂ := (Finset.mem_erase.mp hL₂).2
    have hLM : L ∈ grassmannianLe M 1 := grassmannianLe_mono inf_le_right 1 hLg₁
    have hLF₁ : L ≤ F₁ := (mem_grassmannianLe_iff.mp hLg₁).1.trans inf_le_left
    have hLF₂ : L ≤ F₂ := (mem_grassmannianLe_iff.mp hLg₂).1.trans inf_le_left
    rcases mem_containingSubfamily_iff.mp h₁ with ⟨hF₁ℱ, hEBF₁⟩
    rcases mem_containingSubfamily_iff.mp h₂ with ⟨hF₂ℱ, hEBF₂⟩
    have hsub : (E ⊔ L) ⊔ B ≤ F₁ ⊓ F₂ := le_inf
      (sup_le (sup_le (le_sup_left.trans hEBF₁) hLF₁) (le_sup_right.trans hEBF₁))
      (sup_le (sup_le (le_sup_left.trans hEBF₂) hLF₂) (le_sup_right.trans hEBF₂))
    have hdim_le := (finrank_mono hsub).trans
      (finrank_inf_le_of_even_extremal ht hn hℱ_unif hℱ hEq hF₁ℱ hF₂ℱ hFne)
    rw [finrank_sup_sup_eq_succ_of_ne ht hB hBM hEg hLM hLne] at hdim_le; omega
  have hfib_sub : S.biUnion fib ⊆ (grassmannianLe M 1).erase E := by
    intro L hL; rcases Finset.mem_biUnion.mp hL with ⟨_, -, hLF₀⟩
    rcases Finset.mem_erase.mp hLF₀ with ⟨hLne, hLg⟩
    exact Finset.mem_erase.mpr ⟨hLne, grassmannianLe_mono inf_le_right 1 hLg⟩
  have hfib_card : ∀ F₀ ∈ S, (fib F₀).card = qBinom q (t + 1) 1 - 1 := fun F₀ hF₀ ↦ by
    rcases mem_containingSubfamily_iff.mp hF₀ with ⟨hF₀ℱ, hEBF₀⟩
    have hF₀B := mem_containingSubfamily_iff.mpr ⟨hF₀ℱ, le_sup_right.trans hEBF₀⟩
    rw [Finset.card_erase_of_mem (mem_grassmannianLe_iff.mpr
        ⟨le_inf (le_sup_left.trans hEBF₀) hEM, hEdim⟩),
      card_grassmannianLe,
      (finrank_inf_compl_eq_of_mem_containingSubfamily ht hℱ_unif hB hBM hF₀B).2.2]
  have hd_mul : S.card * (qBinom q (t + 1) 1 - 1) = qBinom q (n - t + 1) 1 - 1 := by
    have hq2 : 2 ≤ q := two_le_card_ring F
    apply Nat.mul_right_cancel (by omega : 0 < q - 1)
    calc S.card * (qBinom q (t + 1) 1 - 1) * (q - 1)
        = S.card * ((qBinom q (t + 1) 1 - 1) * (q - 1)) := by ring
      _ = q * (S.card * (q ^ t - 1)) := by rw [qBinom_succ_one_sub_one_mul_sub_one]; ring
      _ = q * (q ^ (n - t) - 1) := by rw [(mem_gammaSubspaces_iff.mp hEBγ).2]
      _ = (qBinom q (n - t + 1) 1 - 1) * (q - 1) :=
          (qBinom_succ_one_sub_one_mul_sub_one q (n - t)).symm
  have hbiUnion_card : (S.biUnion fib).card = ((grassmannianLe M 1).erase E).card := by
    rw [Finset.card_biUnion hfib_disj, Finset.sum_congr rfl hfib_card, Finset.sum_const,
      smul_eq_mul, hd_mul, Finset.card_erase_of_mem hEg, card_grassmannianLe,
      finrank_compl_of_mem_grassmannian_pred ht (by omega) hB hBM]
  have hbiUnion_eq : S.biUnion fib = (grassmannianLe M 1).erase E :=
    Finset.eq_of_subset_of_card_le hfib_sub hbiUnion_card.ge
  rcases Finset.mem_biUnion.mp (hbiUnion_eq.symm ▸ Finset.mem_erase.mpr ⟨hne, hE'⟩) with
    ⟨F₀, hF₀S, hE'fib⟩
  refine ⟨F₀, ⟨hF₀S, (mem_grassmannianLe_iff.mp (Finset.mem_erase.mp hE'fib).2).1.trans
    inf_le_left⟩, fun F₁ ⟨hF₁S, hE'F₁⟩ ↦ ?_⟩
  by_contra hFne
  have hE'fib₁ : E' ∈ fib F₁ := Finset.mem_erase.mpr ⟨hne, mem_grassmannianLe_iff.mpr
    ⟨le_inf hE'F₁ (mem_grassmannianLe_iff.mp hE').1, (mem_grassmannianLe_iff.mp hE').2⟩⟩
  exact Finset.disjoint_left.mp (hfib_disj hF₁S hF₀S hFne) hE'fib₁ hE'fib

/-- Distinct-line pair uniqueness in an extremal $(2t)$-uniform cover-free family
($B \in \mathrm{grassmannian}\ F\ V\ (t - 1)$, `IsCompl B M`): for $E \in \Gamma(B)$ and
$E' \in \mathrm{grassmannianLe}\ M\ 1$ with $E' \ne E$,
$|\mathcal{F}_{(E \sqcup E') \sqcup B}| = 1$. -/
theorem card_containingSubfamily_sup_sup_eq_one_of_mem_gammaLines
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {B M E E' : Submodule F V} (hB : B ∈ grassmannian F V (t - 1)) (hBM : IsCompl B M)
    (hE : E ∈ gammaLines ℱ t B M) (hE' : E' ∈ grassmannianLe M 1) (hne : E' ≠ E) :
    (containingSubfamily ℱ ((E ⊔ E') ⊔ B)).card = 1 := by
  obtain ⟨F₀, ⟨hF₀S, hE'F₀⟩, huniq⟩ :=
    existsUnique_mem_containingSubfamily_of_mem_gammaLines ht hn hℱ_unif hℱ hEq hB hBM hE hE' hne
  have heq_sing : containingSubfamily ℱ ((E ⊔ E') ⊔ B) = {F₀} := by
    ext F₁; simp only [mem_containingSubfamily_iff, Finset.mem_singleton]
    rcases mem_containingSubfamily_iff.mp hF₀S with ⟨hF₀ℱ, hEBF₀⟩
    refine ⟨fun ⟨hF₁ℱ, hle⟩ ↦ huniq F₁ ⟨mem_containingSubfamily_iff.mpr
      ⟨hF₁ℱ, sup_le ((le_sup_left.trans le_sup_left).trans hle) (le_sup_right.trans hle)⟩,
      (le_sup_right.trans le_sup_left).trans hle⟩, fun hEq₁ ↦ ?_⟩
    subst hEq₁
    exact ⟨hF₀ℱ, sup_le (sup_le (le_sup_left.trans hEBF₀) hE'F₀) (le_sup_right.trans hEBF₀)⟩
  rw [heq_sing, Finset.card_singleton]

private noncomputable def gammaIncidenceCount (ℱ : Finset (Submodule F V)) (t : ℕ)
    (B M F₀ : Submodule F V) : ℕ :=
  ((gammaLines ℱ t B M).finite_toSet.sep (fun E ↦ E ≤ F₀)).toFinset.card

private lemma sum_omega_degree_deficit_eq {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {B M : Submodule F V} (hB : B ∈ grassmannian F V (t - 1)) (hBM : IsCompl B M) :
    (∀ F₀ ∈ containingSubfamily ℱ B,
        gammaIncidenceCount ℱ t B M F₀ ≤ qBinom (Nat.card F) (t + 1) 1) ∧
      ∑ F₀ ∈ containingSubfamily ℱ B,
        (qBinom (Nat.card F) (t + 1) 1 - gammaIncidenceCount ℱ t B M F₀) =
        qBinom (Nat.card F) (Module.finrank F V - t + 1) 1 - (gammaLines ℱ t B M).card := by
  classical
  have hg_eq : ∀ F₀, gammaIncidenceCount ℱ t B M F₀ =
      ((gammaLines ℱ t B M).filter (fun E ↦ E ≤ F₀)).card :=
    fun F₀ ↦ by rw [gammaIncidenceCount]; exact congrArg Finset.card (by ext E; simp)
  let w : Submodule F V → ℕ := fun F₀ ↦ ((omegaLines ℱ t B M).filter (fun E ↦ E ≤ F₀)).card
  have hpart : ∀ F₀ ∈ containingSubfamily ℱ B,
      gammaIncidenceCount ℱ t B M F₀ + w F₀ = qBinom (Nat.card F) (t + 1) 1 := fun F₀ hF₀ ↦ by
    have hunion : (gammaLines ℱ t B M).filter (fun E ↦ E ≤ F₀) ∪
        (omegaLines ℱ t B M).filter (fun E ↦ E ≤ F₀) = grassmannianLe (F₀ ⊓ M) 1 := by
      rw [Finset.union_comm, ← Finset.filter_union,
        omegaLines_union_gammaLines ht hn hℱ_unif hℱ hEq hB hBM]
      ext E; simp only [Finset.mem_filter, mem_grassmannianLe_iff, le_inf_iff]; tauto
    have hdisj := (disjoint_omegaLines_gammaLines ℱ hn B M).symm.mono
      (Finset.filter_subset (fun E ↦ E ≤ F₀) _) (Finset.filter_subset (fun E ↦ E ≤ F₀) _)
    rw [hg_eq F₀, ← Finset.card_union_of_disjoint hdisj, hunion, card_grassmannianLe,
      (finrank_inf_compl_eq_of_mem_containingSubfamily ht hℱ_unif hB hBM hF₀).2.2]
  have hgle : ∀ F₀ ∈ containingSubfamily ℱ B,
      gammaIncidenceCount ℱ t B M F₀ ≤ qBinom (Nat.card F) (t + 1) 1 :=
    fun F₀ hF₀ ↦ (Nat.le_add_right _ _).trans (hpart F₀ hF₀).le
  have hsub : ∀ F₀ ∈ containingSubfamily ℱ B,
      qBinom (Nat.card F) (t + 1) 1 - gammaIncidenceCount ℱ t B M F₀ = w F₀ :=
    fun F₀ hF₀ ↦ by have hp := hpart F₀ hF₀; omega
  have hw_sum : ∑ F₀ ∈ containingSubfamily ℱ B, w F₀ = (omegaLines ℱ t B M).card := by
    have hL : ∀ F₀ ∈ containingSubfamily ℱ B,
        w F₀ = ∑ E ∈ omegaLines ℱ t B M, if E ≤ F₀ then 1 else 0 :=
      fun _ _ ↦ by rw [← Finset.card_filter]
    have hR : ∀ E ∈ omegaLines ℱ t B M,
        (∑ F₀ ∈ containingSubfamily ℱ B, if E ≤ F₀ then 1 else 0) = 1 := fun E hE ↦ by
      have hfilt : (containingSubfamily ℱ B).filter (fun F₀ ↦ E ≤ F₀) =
          containingSubfamily ℱ (E ⊔ B) := by
        ext F₀; simp only [Finset.mem_filter, mem_containingSubfamily_iff, sup_le_iff]; tauto
      rw [← Finset.card_filter, hfilt, (mem_omegaSubspaces_iff.mp (mem_omegaLines_iff.mp hE).2).2]
    rw [Finset.sum_congr rfl hL, Finset.sum_comm, Finset.sum_congr rfl hR,
      Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_deg := card_omegaLines_add_card_gammaLines ht hn hℱ_unif hℱ hEq hB hBM
  refine ⟨hgle, ?_⟩; rw [Finset.sum_congr rfl hsub, hw_sum]; omega

private lemma sum_gamma_incidences_and_pairs_eq {ℱ : Finset (Submodule F V)} {t d₀ : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {B M : Submodule F V} (hB : B ∈ grassmannian F V (t - 1)) (hBM : IsCompl B M)
    (hd_all : ∀ E ∈ gammaLines ℱ t B M, (containingSubfamily ℱ (E ⊔ B)).card = d₀) :
    (∑ F₀ ∈ containingSubfamily ℱ B, gammaIncidenceCount ℱ t B M F₀ =
        (gammaLines ℱ t B M).card * d₀) ∧
      (∑ F₀ ∈ containingSubfamily ℱ B,
        gammaIncidenceCount ℱ t B M F₀ * (gammaIncidenceCount ℱ t B M F₀ - 1) =
          (gammaLines ℱ t B M).card * ((gammaLines ℱ t B M).card - 1)) := by
  classical
  let S := containingSubfamily ℱ B
  have hg_eq : ∀ F₀, gammaIncidenceCount ℱ t B M F₀ =
      ((gammaLines ℱ t B M).filter (fun E ↦ E ≤ F₀)).card :=
    fun F₀ ↦ by rw [gammaIncidenceCount]; exact congrArg Finset.card (by ext E; simp)
  have hsum1 : ∑ F₀ ∈ S, gammaIncidenceCount ℱ t B M F₀ = (gammaLines ℱ t B M).card * d₀ := by
    have hL : ∀ F₀ ∈ S, gammaIncidenceCount ℱ t B M F₀ =
        ∑ E ∈ gammaLines ℱ t B M, if E ≤ F₀ then 1 else 0 :=
      fun F₀ _ ↦ by rw [hg_eq F₀, ← Finset.card_filter]
    have hR : ∀ E ∈ gammaLines ℱ t B M, (∑ F₀ ∈ S, if E ≤ F₀ then 1 else 0) = d₀ := fun E hE ↦ by
      have hfilt : S.filter (fun F₀ ↦ E ≤ F₀) = containingSubfamily ℱ (E ⊔ B) := by
        ext F₀; simp only [S, Finset.mem_filter, mem_containingSubfamily_iff, sup_le_iff]; tauto
      rw [← Finset.card_filter, hfilt, hd_all E hE]
    rw [Finset.sum_congr rfl hL, Finset.sum_comm, Finset.sum_congr rfl hR,
      Finset.sum_const, smul_eq_mul]
  have hoff_card : ∀ A : Finset (Submodule F V), A.offDiag.card = A.card * (A.card - 1) := by
    intro A; rw [Finset.offDiag_card]
    rcases A.card with _ | c
    · simp
    · rw [Nat.add_sub_cancel, mul_add, mul_one, Nat.add_sub_cancel]
  have hsum3 : ∑ F₀ ∈ S, gammaIncidenceCount ℱ t B M F₀ * (gammaIncidenceCount ℱ t B M F₀ - 1) =
      (gammaLines ℱ t B M).card * ((gammaLines ℱ t B M).card - 1) := by
    have hL : ∀ F₀ ∈ S, gammaIncidenceCount ℱ t B M F₀ * (gammaIncidenceCount ℱ t B M F₀ - 1) =
        ∑ p ∈ (gammaLines ℱ t B M).offDiag, if p.1 ≤ F₀ ∧ p.2 ≤ F₀ then 1 else 0 := fun F₀ _ ↦ by
      rw [hg_eq F₀, ← Finset.card_filter,
        ← hoff_card ((gammaLines ℱ t B M).filter (fun E ↦ E ≤ F₀))]
      refine congrArg Finset.card ?_
      ext ⟨E₁, E₂⟩; simp only [Finset.mem_offDiag, Finset.mem_filter]; tauto
    have hR : ∀ p ∈ (gammaLines ℱ t B M).offDiag,
        (∑ F₀ ∈ S, if p.1 ≤ F₀ ∧ p.2 ≤ F₀ then 1 else 0) = 1 := by
      rintro ⟨E, E'⟩ hp; rcases Finset.mem_offDiag.mp hp with ⟨hE, hE', hne⟩
      have hfilt : S.filter (fun F₀ ↦ E ≤ F₀ ∧ E' ≤ F₀) =
          containingSubfamily ℱ ((E ⊔ E') ⊔ B) := by
        ext F₀; simp only [S, Finset.mem_filter, mem_containingSubfamily_iff, sup_le_iff]; tauto
      rw [← Finset.card_filter, hfilt]
      exact card_containingSubfamily_sup_sup_eq_one_of_mem_gammaLines ht hn hℱ_unif hℱ hEq
        hB hBM hE (gammaLines_subset_grassmannianLe ℱ t B M hE') hne.symm
    rw [Finset.sum_congr rfl hL, Finset.sum_comm, Finset.sum_congr rfl hR,
      Finset.sum_const, smul_eq_mul, mul_one, hoff_card]
  exact ⟨hsum1, hsum3⟩

/-- Complement-relative three-value rigidity of $|\Gamma(B)|$: for $t \ge 2$,
$2t + 1 \le \dim_F V$, an extremal $(2t)$-uniform cover-free family $\mathcal{F}$,
$B \in \mathrm{grassmannian}\ F\ V\ (t - 1)$, and `IsCompl B M`,
$|\Gamma(B)| \in \{0, 1, \binom{\dim_F V - t + 1}{1}_{|F|}\}$. -/
theorem card_gammaLines_eq_zero_or_one_or_qBinom {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 2 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {B M : Submodule F V} (hB : B ∈ grassmannian F V (t - 1)) (hBM : IsCompl B M) :
    (gammaLines ℱ t B M).card = 0 ∨ (gammaLines ℱ t B M).card = 1 ∨
      (gammaLines ℱ t B M).card = qBinom (Nat.card F) (Module.finrank F V - t + 1) 1 := by
  let q := Nat.card F
  let n := Module.finrank F V
  set γ := (gammaLines ℱ t B M).card
  let K := qBinom q (t + 1) 1
  let N := qBinom q (n - t + 1) 1
  rcases (by omega : γ = 0 ∨ γ = 1 ∨ 2 ≤ γ) with h0 | h1 | hγ2
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · right; right
    have ht1 : 1 ≤ t := by omega
    have hq2 : 2 ≤ q := two_le_card_ring F
    obtain ⟨E₀, hE₀⟩ := Finset.card_pos.mp (by omega : 0 < γ)
    set d₀ := (containingSubfamily ℱ (E₀ ⊔ B)).card
    have hd₀_pow : d₀ * (q ^ t - 1) = q ^ (n - t) - 1 :=
      (mem_gammaSubspaces_iff.mp (mem_gammaLines_iff.mp hE₀).2).2
    have hqt_pos : 0 < q ^ t - 1 := by
      have : 2 ≤ q ^ t := (by simpa using hq2 : 2 ≤ q ^ 1).trans
        (Nat.pow_le_pow_right (by omega) ht1)
      omega
    have hd_all : ∀ E ∈ gammaLines ℱ t B M, (containingSubfamily ℱ (E ⊔ B)).card = d₀ :=
      fun E hE ↦ Nat.mul_right_cancel hqt_pos
        ((mem_gammaSubspaces_iff.mp (mem_gammaLines_iff.mp hE).2).2.trans hd₀_pow.symm)
    have hd₀_K : d₀ * (K - 1) = N - 1 := by
      apply Nat.mul_right_cancel (by omega : 0 < q - 1)
      calc d₀ * (K - 1) * (q - 1) = d₀ * ((qBinom q (t + 1) 1 - 1) * (q - 1)) := by ring
        _ = q * (d₀ * (q ^ t - 1)) := by rw [qBinom_succ_one_sub_one_mul_sub_one]; ring
        _ = q * (q ^ (n - t) - 1) := by rw [hd₀_pow]
        _ = (N - 1) * (q - 1) := (qBinom_succ_one_sub_one_mul_sub_one q (n - t)).symm
    set S := containingSubfamily ℱ B
    have hg_le_γ : ∀ F₀, gammaIncidenceCount ℱ t B M F₀ ≤ γ := fun F₀ ↦ Finset.card_le_card
      fun E hE ↦ by
        simp only [Set.Finite.mem_toFinset, Finset.mem_coe, Set.mem_ofPred_eq] at hE; exact hE.1
    obtain ⟨hg_le_K, hsum2⟩ := sum_omega_degree_deficit_eq ht1 hn hℱ_unif hℱ hEq hB hBM
    obtain ⟨hsum1, hsum3⟩ := sum_gamma_incidences_and_pairs_eq ht1 hn hℱ_unif hℱ hEq hB hBM hd_all
    have hγ_le_N : γ ≤ N := by
      have h := card_omegaLines_add_card_gammaLines ht1 hn hℱ_unif hℱ hEq hB hBM
      dsimp only [N, q, n]; omega
    have hpair_cast : ∀ c : ℕ, ((c * (c - 1) : ℕ) : ℤ) = (c : ℤ) * ((c : ℤ) - 1) := by
      rintro (_ | c); · simp
      · push_cast; ring
    have hsum1_int : ∑ F₀ ∈ S, (gammaIncidenceCount ℱ t B M F₀ : ℤ) = (γ : ℤ) * (d₀ : ℤ) := by
      exact_mod_cast hsum1
    have hsum2_int : ∑ F₀ ∈ S, ((K : ℤ) - (gammaIncidenceCount ℱ t B M F₀ : ℤ)) =
        (N : ℤ) - (γ : ℤ) := by
      have hc := congrArg (Nat.cast (R := ℤ)) hsum2
      rwa [Nat.cast_sum, Int.ofNat_sub hγ_le_N, Finset.sum_congr rfl
        (fun F₀ hF₀ ↦ Int.ofNat_sub (hg_le_K F₀ hF₀))] at hc
    have hsum3_int : ∑ F₀ ∈ S, (gammaIncidenceCount ℱ t B M F₀ : ℤ) *
        ((gammaIncidenceCount ℱ t B M F₀ : ℤ) - 1) = (γ : ℤ) * ((γ : ℤ) - 1) := by
      have hc := congrArg (Nat.cast (R := ℤ)) hsum3
      rwa [Nat.cast_sum, Finset.sum_congr rfl (fun F₀ _ ↦ hpair_cast _), hpair_cast γ] at hc
    have hd₀_int : (d₀ : ℤ) * ((K : ℤ) - 1) = (N : ℤ) - 1 := by
      have hc := congrArg (Nat.cast (R := ℤ)) hd₀_K
      rwa [Nat.cast_mul, Int.ofNat_sub (Nat.qBinom_pos q (by omega)),
        Int.ofNat_sub (Nat.qBinom_pos q (by omega))] at hc
    have hquad_zero : ∑ F₀ ∈ S, ((γ : ℤ) - (gammaIncidenceCount ℱ t B M F₀ : ℤ)) *
        ((K : ℤ) - (gammaIncidenceCount ℱ t B M F₀ : ℤ)) = 0 := by
      have hpt : ∀ F₀ ∈ S, ((γ : ℤ) - (gammaIncidenceCount ℱ t B M F₀ : ℤ)) *
          ((K : ℤ) - (gammaIncidenceCount ℱ t B M F₀ : ℤ)) =
          (γ : ℤ) * ((K : ℤ) - (gammaIncidenceCount ℱ t B M F₀ : ℤ)) -
            ((K : ℤ) - 1) * (gammaIncidenceCount ℱ t B M F₀ : ℤ) +
            (gammaIncidenceCount ℱ t B M F₀ : ℤ) *
              ((gammaIncidenceCount ℱ t B M F₀ : ℤ) - 1) := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hsum2_int, hsum1_int, hsum3_int]
      have hmul_d : ((K : ℤ) - 1) * ((γ : ℤ) * (d₀ : ℤ)) = (γ : ℤ) * ((N : ℤ) - 1) := by
        calc ((K : ℤ) - 1) * ((γ : ℤ) * (d₀ : ℤ))
            = (γ : ℤ) * ((d₀ : ℤ) * ((K : ℤ) - 1)) := by ring
          _ = (γ : ℤ) * ((N : ℤ) - 1) := by rw [hd₀_int]
      rw [hmul_d]; ring
    have hnonneg : ∀ F₀ ∈ S, 0 ≤ ((γ : ℤ) - (gammaIncidenceCount ℱ t B M F₀ : ℤ)) *
        ((K : ℤ) - (gammaIncidenceCount ℱ t B M F₀ : ℤ)) :=
      fun F₀ hF₀ ↦ mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hg_le_γ F₀)))
        (sub_nonneg.mpr (Nat.cast_le.mpr (hg_le_K F₀ hF₀)))
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hquad_zero
    have hg_dich : ∀ F₀ ∈ S,
        gammaIncidenceCount ℱ t B M F₀ = γ ∨ gammaIncidenceCount ℱ t B M F₀ = K := fun F₀ hF₀ ↦
      (mul_eq_zero.mp (hterm_zero F₀ hF₀)).imp
        (fun h1 ↦ Nat.cast_inj.mp (sub_eq_zero.mp h1).symm)
        (fun h2 ↦ Nat.cast_inj.mp (sub_eq_zero.mp h2).symm)
    rcases le_or_gt K γ with hK_le_γ | hγ_lt_K
    · have hdef0 : ∀ F₀ ∈ S, K - gammaIncidenceCount ℱ t B M F₀ = 0 := fun F₀ hF₀ ↦ by
        have hle := hg_le_K F₀ hF₀
        rcases hg_dich F₀ hF₀ with hEqγ | hEqK <;> dsimp only [K, q] at * <;> omega
      rw [Finset.sum_congr rfl hdef0, Finset.sum_const_zero] at hsum2
      dsimp only [N, q, n] at hγ_le_N ⊢; omega
    · exfalso
      have hg_eq_γ : ∀ F₀ ∈ S, gammaIncidenceCount ℱ t B M F₀ = γ := fun F₀ hF₀ ↦ by
        rcases hg_dich F₀ hF₀ with hEqγ | hEqK
        · exact hEqγ
        · have := hg_le_γ F₀; dsimp only [K, q] at hγ_lt_K hEqK; omega
      have hpairs : S.card * (γ * (γ - 1)) = γ * (γ - 1) := by
        have h := hsum3
        rwa [Finset.sum_congr rfl (fun F₀ hF₀ ↦ by rw [hg_eq_γ F₀ hF₀]), Finset.sum_const,
          smul_eq_mul] at h
      have hScard1 : S.card = 1 := Nat.mul_right_cancel (Nat.mul_pos (by omega) (by omega))
        (hpairs.trans (one_mul _).symm)
      have hKN_sub : K - γ = N - γ := by
        have h := hsum2
        rwa [Finset.sum_congr rfl (fun F₀ hF₀ ↦ by rw [hg_eq_γ F₀ hF₀]), Finset.sum_const,
          smul_eq_mul, hScard1, one_mul] at h
      have hKN_eq : K = N := by dsimp only [K, N, q, n] at hγ_lt_K hγ_le_N hKN_sub ⊢; omega
      have hmul_eq := congrArg (· * (q - 1)) hKN_eq
      dsimp only [K, N] at hmul_eq
      rw [qBinom_one_right_mul_sub_one, qBinom_one_right_mul_sub_one] at hmul_eq
      have hpow_lt : q ^ (t + 1) < q ^ (n - t + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      have hpow_ge1 : 1 ≤ q ^ (t + 1) := Nat.one_le_pow _ _ (by omega)
      dsimp only [q, n] at hpow_lt hpow_ge1 hmul_eq; omega

/-- Complement-free three-value rigidity of $|\Gamma_{\ge B}|$ for $t \ge 2$,
$2t + 1 \le \dim_F V$, an extremal $(2t)$-uniform cover-free family $\mathcal{F}$, and
$B \in \mathrm{grassmannian}\ F\ V\ (t - 1)$. -/
theorem card_gammaAbove_eq_zero_or_one_or_qBinom {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 2 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {B : Submodule F V} (hB : B ∈ grassmannian F V (t - 1)) :
    (gammaAbove ℱ t B).card = 0 ∨ (gammaAbove ℱ t B).card = 1 ∨
      (gammaAbove ℱ t B).card = qBinom (Nat.card F) (Module.finrank F V - t + 1) 1 := by
  obtain ⟨ψ, -, hcompl⟩ :=
    exists_bijective_isCompl_grassmannian (F := F) (V := V) (k := t - 1) (by omega)
  rw [← card_gammaLines_eq_card_gammaAbove ℱ (by omega) hB (hcompl B hB)]
  exact card_gammaLines_eq_zero_or_one_or_qBinom ht hn hℱ_unif hℱ hEq hB (hcompl B hB)

/-- Equivalence between $B \in \Delta(\Omega)$ and $|\Gamma_{\ge B}| \le 1$ on
`grassmannian F V (t - 1)` when $t \ge 2$ and $\mathcal{F}$ is extremal $(2t)$-uniform
cover-free. -/
theorem mem_subspaceLowerShadow_omegaSubspaces_iff_gammaAbove_le_one
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 2 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) {B : Submodule F V} :
    B ∈ subspaceLowerShadow t (omegaSubspaces ℱ t) ↔
      B ∈ grassmannian F V (t - 1) ∧ (gammaAbove ℱ t B).card ≤ 1 := by
  rw [mem_subspaceLowerShadow_omegaSubspaces_iff (by omega)]
  refine and_congr_right fun hB ↦ ?_
  have hsum := card_omegaAbove_add_card_gammaAbove (by omega) hn hℱ_unif hℱ hEq hB
  have hN_ge3 : 3 ≤ qBinom (Nat.card F) (Module.finrank F V - t + 1) 1 := by
    have hq2 : 2 ≤ Nat.card F := two_le_card_ring F
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ Module.finrank F V - t + 1)
    rw [hd, qBinom_one_right, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one]; omega
  rcases card_gammaAbove_eq_zero_or_one_or_qBinom ht hn hℱ_unif hℱ hEq hB with h0 | h1 | hN <;>
    omega

/-! ### 7. Replication Upper Bound and Equality Criterion on $\Delta(\Omega)$ -/

private lemma lowerShadow_gammaLines_cases {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 2 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {B M : Submodule F V} (hB : B ∈ subspaceLowerShadow t (omegaSubspaces ℱ t))
    (hBM : IsCompl B M) :
    ((gammaLines ℱ t B M).card = 1 ∧
      (containingSubfamily ℱ B).card * ((Nat.card F) ^ t - 1) =
        (Nat.card F) ^ (Module.finrank F V - t) - 1) ∨
    ((gammaLines ℱ t B M).card = 0 ∧
      (containingSubfamily ℱ B).card * ((Nat.card F) ^ t - 1) <
        (Nat.card F) ^ (Module.finrank F V - t) - 1) := by
  classical
  let q := Nat.card F
  let n := Module.finrank F V
  have ht1 : 1 ≤ t := by omega
  have hq2 : 2 ≤ q := two_le_card_ring F
  rcases (mem_subspaceLowerShadow_omegaSubspaces_iff_gammaAbove_le_one
      ht hn hℱ_unif hℱ hEq).mp hB with ⟨hBg, hγ_le1⟩
  rw [← card_gammaLines_eq_card_gammaAbove ℱ ht1 hBg hBM] at hγ_le1
  rcases (by omega : (gammaLines ℱ t B M).card = 1 ∨ (gammaLines ℱ t B M).card = 0) with h1 | h0
  · left; refine ⟨h1, ?_⟩
    obtain ⟨E, hγ_sing⟩ := Finset.card_eq_one.mp h1
    have hEγ : E ∈ gammaLines ℱ t B M := hγ_sing ▸ Finset.mem_singleton_self E
    have hEB_eq : containingSubfamily ℱ B = containingSubfamily ℱ (E ⊔ B) := by
      refine Finset.Subset.antisymm (fun F₁ hF₁ ↦ ?_) (containingSubfamily_antitone ℱ le_sup_right)
      by_contra hnot
      rcases mem_containingSubfamily_iff.mp hF₁ with ⟨hF₁ℱ, hBF₁⟩
      have hnotE : ¬ E ≤ F₁ := fun hEF₁ ↦
        hnot (mem_containingSubfamily_iff.mpr ⟨hF₁ℱ, sup_le hEF₁ hBF₁⟩)
      have hF₁M_dim :=
        (finrank_inf_compl_eq_of_mem_containingSubfamily ht1 hℱ_unif hBg hBM hF₁).2.2
      obtain ⟨E', hE'g⟩ := grassmannianLe_nonempty (W := F₁ ⊓ M) (k := 1) (by omega)
      have hE'M : E' ∈ grassmannianLe M 1 := grassmannianLe_mono inf_le_right 1 hE'g
      have hE'F₁ : E' ≤ F₁ := (mem_grassmannianLe_iff.mp hE'g).1.trans inf_le_left
      have hne : E' ≠ E := fun hEqE ↦ hnotE (hEqE ▸ hE'F₁)
      have hE'ω : E' ∈ omegaLines ℱ t B M := by
        have hu := omegaLines_union_gammaLines ht1 hn hℱ_unif hℱ hEq hBg hBM
        rcases Finset.mem_union.mp (hu ▸ hE'M) with hω | hγ
        · exact hω
        · rw [hγ_sing, Finset.mem_singleton] at hγ; exact False.elim (hne hγ)
      obtain ⟨F₂, ⟨hF₂EB, hE'F₂⟩, -⟩ := existsUnique_mem_containingSubfamily_of_mem_gammaLines
        ht1 hn hℱ_unif hℱ hEq hBg hBM hEγ hE'M hne
      rcases mem_containingSubfamily_iff.mp hF₂EB with ⟨hF₂ℱ, hEBF₂⟩
      have hsingE' := (card_containingSubfamily_eq_one_iff_eq_singleton hF₁ℱ
        (sup_le hE'F₁ hBF₁)).mp (mem_omegaSubspaces_iff.mp (mem_omegaLines_iff.mp hE'ω).2).2
      have hF₂_mem : F₂ ∈ containingSubfamily ℱ (E' ⊔ B) :=
        mem_containingSubfamily_iff.mpr ⟨hF₂ℱ, sup_le hE'F₂ (le_sup_right.trans hEBF₂)⟩
      rw [hsingE', Finset.mem_singleton] at hF₂_mem
      exact hnot (hF₂_mem ▸ hF₂EB)
    rw [hEB_eq]; exact (mem_gammaSubspaces_iff.mp (mem_gammaLines_iff.mp hEγ).2).2
  · right; refine ⟨h0, ?_⟩
    obtain ⟨-, hsum2⟩ := sum_omega_degree_deficit_eq ht1 hn hℱ_unif hℱ hEq hBg hBM
    have hγ_emp : gammaLines ℱ t B M = ∅ := Finset.card_eq_zero.mp h0
    have hterm : ∀ F₀ ∈ containingSubfamily ℱ B,
        qBinom q (t + 1) 1 - gammaIncidenceCount ℱ t B M F₀ = qBinom q (t + 1) 1 :=
      fun F₀ _ ↦ by rw [gammaIncidenceCount]; simp [hγ_emp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, h0, Nat.sub_zero] at hsum2
    set d := (containingSubfamily ℱ B).card
    have hmul_qm1 := congrArg (· * (q - 1)) hsum2
    rw [mul_assoc, qBinom_one_right_mul_sub_one, qBinom_one_right_mul_sub_one] at hmul_qm1
    have hsplit_pow : ∀ m : ℕ, q ^ (m + 1) - 1 = q * (q ^ m - 1) + (q - 1) := fun m ↦ by
      have hm1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
      have hqm : q ≤ q ^ (m + 1) := by rw [pow_succ']; exact Nat.le_mul_of_pos_right _ hm1
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']; omega
    have hd_ge2 : 2 ≤ d := by
      have hlt_pow : q ^ (t + 1) < q ^ (n - t + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      have hge1 : 1 ≤ q ^ (t + 1) := Nat.one_le_pow _ q (by omega)
      dsimp only [q, n] at hlt_pow hge1 hmul_qm1
      by_contra! hd_lt2
      rcases (by omega : d = 0 ∨ d = 1) with hd0 | hd1
      · rw [hd0, zero_mul] at hmul_qm1; omega
      · rw [hd1, one_mul] at hmul_qm1; omega
    rw [hsplit_pow t, hsplit_pow (n - t), mul_add, ← mul_assoc, mul_comm d q, mul_assoc] at hmul_qm1
    have hqm1_lt : q - 1 < d * (q - 1) := by
      simpa only [one_mul] using
        Nat.mul_lt_mul_of_pos_right (by omega : 1 < d) (by omega : 0 < q - 1)
    dsimp only [q, n] at hqm1_lt hmul_qm1 ⊢
    exact Nat.lt_of_mul_lt_mul_left (a := Nat.card F) (by omega)

/-- Cleared-denominator `ℕ` replication upper bound on $\Delta(\Omega)$ for $t \ge 2$ and an
extremal $(2t)$-uniform cover-free family $\mathcal{F}$. -/
theorem card_containingSubfamily_mul_le_of_mem_subspaceLowerShadow
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 2 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {B : Submodule F V} (hB : B ∈ subspaceLowerShadow t (omegaSubspaces ℱ t)) :
    (containingSubfamily ℱ B).card * ((Nat.card F) ^ t - 1) ≤
      (Nat.card F) ^ (Module.finrank F V - t) - 1 := by
  have hBg := ((mem_subspaceLowerShadow_omegaSubspaces_iff (by omega)).mp hB).1
  obtain ⟨ψ, -, hcompl⟩ :=
    exists_bijective_isCompl_grassmannian (F := F) (V := V) (k := t - 1) (by omega)
  rcases lowerShadow_gammaLines_cases ht hn hℱ_unif hℱ hEq hB (hcompl B hBg) with
    ⟨-, hEq'⟩ | ⟨-, hlt⟩
  · exact hEq'.le
  · exact hlt.le

/-- Exact real-division replication upper bound on $\Delta(\Omega)$ for $t \ge 2$ and an extremal
$(2t)$-uniform cover-free family $\mathcal{F}$. -/
theorem card_containingSubfamily_cast_real_le_of_mem_subspaceLowerShadow
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 2 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {B : Submodule F V} (hB : B ∈ subspaceLowerShadow t (omegaSubspaces ℱ t)) :
    ((containingSubfamily ℱ B).card : ℝ) ≤
      ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) / ((Nat.card F : ℝ) ^ t - 1) :=
  (card_mul_pow_sub_one_le_iff_cast_real _ t _ (by omega)).mp
    (card_containingSubfamily_mul_le_of_mem_subspaceLowerShadow ht hn hℱ_unif hℱ hEq hB)

/-- Cleared-denominator `ℕ` equality criterion on $\Delta(\Omega)$ with complement `M` ($t \ge 2$,
extremal $(2t)$-uniform cover-free $\mathcal{F}$):
$|\mathcal{F}_B| \cdot (|F|^t - 1) = |F|^{\dim_F V - t} - 1$ iff $|\Gamma(B)| = 1$. -/
theorem card_containingSubfamily_mul_eq_iff_card_gammaLines_eq_one
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 2 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {B M : Submodule F V} (hB : B ∈ subspaceLowerShadow t (omegaSubspaces ℱ t))
    (hBM : IsCompl B M) :
    (containingSubfamily ℱ B).card * ((Nat.card F) ^ t - 1) =
        (Nat.card F) ^ (Module.finrank F V - t) - 1 ↔
      (gammaLines ℱ t B M).card = 1 := by
  rcases lowerShadow_gammaLines_cases ht hn hℱ_unif hℱ hEq hB hBM with
    ⟨h1, hEq'⟩ | ⟨h0, hlt⟩ <;> omega

/-- Cleared-denominator `ℕ` equality criterion on $\Delta(\Omega)$ ($t \ge 2$, extremal
$(2t)$-uniform cover-free $\mathcal{F}$):
$|\mathcal{F}_B| \cdot (|F|^t - 1) = |F|^{\dim_F V - t} - 1$ iff $|\Gamma_{\ge B}| = 1$. -/
theorem card_containingSubfamily_mul_eq_iff_card_gammaAbove_eq_one
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 2 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {B : Submodule F V} (hB : B ∈ subspaceLowerShadow t (omegaSubspaces ℱ t)) :
    (containingSubfamily ℱ B).card * ((Nat.card F) ^ t - 1) =
        (Nat.card F) ^ (Module.finrank F V - t) - 1 ↔
      (gammaAbove ℱ t B).card = 1 := by
  have hBg := ((mem_subspaceLowerShadow_omegaSubspaces_iff (by omega)).mp hB).1
  obtain ⟨ψ, -, hcompl⟩ :=
    exists_bijective_isCompl_grassmannian (F := F) (V := V) (k := t - 1) (by omega)
  rw [← card_gammaLines_eq_card_gammaAbove ℱ (by omega) hBg (hcompl B hBg)]
  exact card_containingSubfamily_mul_eq_iff_card_gammaLines_eq_one ht hn hℱ_unif hℱ hEq hB
    (hcompl B hBg)

/-- Exact real-division equality criterion on $\Delta(\Omega)$ with complement `M` ($t \ge 2$,
extremal $(2t)$-uniform cover-free $\mathcal{F}$). -/
theorem card_containingSubfamily_cast_real_eq_iff_card_gammaLines_eq_one
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 2 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {B M : Submodule F V} (hB : B ∈ subspaceLowerShadow t (omegaSubspaces ℱ t))
    (hBM : IsCompl B M) :
    ((containingSubfamily ℱ B).card : ℝ) =
        ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) / ((Nat.card F : ℝ) ^ t - 1) ↔
      (gammaLines ℱ t B M).card = 1 := by
  rw [← card_mul_pow_sub_one_eq_iff_cast_real _ t _ (by omega)]
  exact card_containingSubfamily_mul_eq_iff_card_gammaLines_eq_one ht hn hℱ_unif hℱ hEq hB hBM

/-- Exact real-division equality criterion on $\Delta(\Omega)$ ($t \ge 2$, extremal $(2t)$-uniform
cover-free $\mathcal{F}$). -/
theorem card_containingSubfamily_cast_real_eq_iff_card_gammaAbove_eq_one
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 2 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {B : Submodule F V} (hB : B ∈ subspaceLowerShadow t (omegaSubspaces ℱ t)) :
    ((containingSubfamily ℱ B).card : ℝ) =
        ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) / ((Nat.card F : ℝ) ^ t - 1) ↔
      (gammaAbove ℱ t B).card = 1 := by
  rw [← card_mul_pow_sub_one_eq_iff_cast_real _ t _ (by omega)]
  exact card_containingSubfamily_mul_eq_iff_card_gammaAbove_eq_one ht hn hℱ_unif hℱ hEq hB

end VectorSpace

/-! ### 8. Concrete Extremal Witness over `ZMod 2` -/

/-- Concrete `[Nontrivial]` witness over $\mathbb{Z}/2\mathbb{Z}$ on $(\mathbb{Z}/2\mathbb{Z})^3$
($t = 1, n = 3$) exhibiting $|\Omega| = 6$, $|\Gamma| = 1$, and distinct lines in
$\Omega \setminus \Gamma$ and $\Gamma \setminus \Omega$. -/
theorem exists_omegaSubspaces_and_gammaSubspaces_fin_three_zmod_two :
    Nontrivial (Fin 3 → ZMod 2) ∧
    ∃ (ℱ : Finset (Submodule (ZMod 2) (Fin 3 → ZMod 2)))
      (A₁ A₂ : Submodule (ZMod 2) (Fin 3 → ZMod 2)),
      ℱ ⊆ grassmannian (ZMod 2) (Fin 3 → ZMod 2) (2 * 1) ∧ IsSubspaceCoverFree ℱ ∧
      ℱ.card * qBinom (Nat.card (ZMod 2)) (2 * 1 - 1) 1 =
        qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) - 1) 1 ∧
      (omegaSubspaces ℱ 1).card = 6 ∧ (gammaSubspaces ℱ 1).card = 1 ∧
      A₁ ∈ grassmannian (ZMod 2) (Fin 3 → ZMod 2) 1 ∧
      A₁ ∈ omegaSubspaces ℱ 1 ∧ A₁ ∉ gammaSubspaces ℱ 1 ∧
      A₂ ∈ grassmannian (ZMod 2) (Fin 3 → ZMod 2) 1 ∧
      A₂ ∈ gammaSubspaces ℱ 1 ∧ A₂ ∉ omegaSubspaces ℱ 1 := by
  refine ⟨inferInstance, ?_⟩
  obtain ⟨ℱ, -, hℱ_sub, hℱ_card, hℱ_cf, -, -, -⟩ := exists_isSubspaceCoverFree_fin_three_zmod_two
  have hVdim : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun (ZMod 2)
  have hEq : ℱ.card * qBinom (Nat.card (ZMod 2)) (2 * 1 - 1) 1 =
      qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) - 1) 1 := by
    rw [hℱ_card, Nat.card_zmod 2, hVdim, show 2 * 1 - 1 = 1 by rfl, qBinom_self, mul_one,
      qBinom_one_right]; decide
  have hω_card : (omegaSubspaces ℱ 1).card = 6 := by
    rw [card_omegaSubspaces_eq le_rfl (by omega) hℱ_sub hℱ_cf hEq, Nat.card_zmod 2, hVdim,
      pow_one, qBinom_one_right]; decide
  have hγ_card : (gammaSubspaces ℱ 1).card = 1 := by
    rw [card_gammaSubspaces_eq le_rfl (by omega) hℱ_sub hℱ_cf hEq, Nat.sub_self, qBinom_zero_right]
  obtain ⟨A₁, hA₁ω⟩ := Finset.card_pos.mp (by omega : 0 < (omegaSubspaces ℱ 1).card)
  obtain ⟨A₂, hA₂γ⟩ := Finset.card_pos.mp (by omega : 0 < (gammaSubspaces ℱ 1).card)
  have hdisj := disjoint_omegaSubspaces_gammaSubspaces ℱ (t := 1) (by omega)
  exact ⟨ℱ, A₁, A₂, hℱ_sub, hℱ_cf, hEq, hω_card, hγ_card,
    omegaSubspaces_subset_grassmannian ℱ 1 hA₁ω, hA₁ω, Finset.disjoint_left.mp hdisj hA₁ω,
    gammaSubspaces_subset_grassmannian ℱ 1 hA₂γ, hA₂γ, Finset.disjoint_right.mp hdisj hA₂γ⟩

end Papers.arxiv_2407_20614
