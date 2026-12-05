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

public import Papers.arxiv_2407_20614.Shadows

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds

/-!
# Auxiliary Subspace Families and Signed-Exponent Degree Bounds

This module formalizes the signed-exponent auxiliary degree bound $t_0$ and the auxiliary subspace
family $\mathcal{A}(F_0, T)$ from Subsection 3.1 (Lemmas 3.3–3.5) of *On cover-free families of
finite vector spaces* (`arXiv:2407.20614`).

## Main declarations

- `auxDegreeBound`, `auxDegreeBound_def`, `auxDegreeBound_eq_of_ge`, `auxDegreeBound_eq_of_lt`,
  `auxDegreeBound_pos`, `auxDegreeBound_lt_pow_mul_qBinom`: signed-exponent bound $t_0$ and regime
  evaluations.
- `auxSubspaces`, `auxSubspaces_def`, `mem_auxSubspaces_iff`,
  `isPrivateSubspace_inf_of_mem_auxSubspaces`, `containingSubfamily_eq_empty_of_mem_auxSubspaces`,
  `mem_auxSubspaces_iff_exists_line_of_isCompl`: canonical auxiliary family $\mathcal{A}(F_0, T)$,
  privacy of $A \sqcap F_0$, emptiness of $\mathcal{F}_A$, and complement invariance.
- `card_exists_auxSubspaces_le_auxDegreeBound`,
  `card_containingSubfamily_auxSubspaces_le_auxDegreeBound`, `sum_card_auxSubspaces_le`,
  `card_pairs_auxSubspaces_le`, `le_sum_card_auxSubspaces`: upper and lower incidence bounds on
  `auxSubspaces`.
- `auxDegreeBound_two_five_two`, `auxDegreeBound_two_four_two`: concrete regime witnesses over
  $\mathbb{F}_2$.

## Source correspondence

- `main.tex`: Subsection 3.1 (`lines 485–492`), Lemma 3.3
  (`\label{le20}`, `lines 494–548`), Lemma 3.4 (`\label{2}`, `lines 554–563`), and Lemma 3.5
  (`\label{3}`, `lines 573–659`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_20614
open Submodule

private lemma two_le_card_ring (F : Type*) [DivisionRing F] [Finite F] : 2 ≤ Nat.card F := by
  have : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card

private lemma one_le_card_ring (F : Type*) [DivisionRing F] [Finite F] : 1 ≤ Nat.card F :=
  Nat.le_of_lt (two_le_card_ring F)

private lemma qBinom_add_one_right {R : Type*} [Semiring R] (q : R) (a d : ℕ) :
    qBinom q (a + d) 1 = qBinom q a 1 + q ^ a * qBinom q d 1 := by
  rw [qBinom_one_right, qBinom_one_right, qBinom_one_right, Finset.sum_range_add, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ pow_add q a i)

private lemma qBinom_one_right_mono (q : ℕ) {a b : ℕ} (hab : a ≤ b) :
    qBinom q a 1 ≤ qBinom q b 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [qBinom_add_one_right]; exact Nat.le_add_right _ _

private lemma qBinom_one_right_eq_div {q : ℝ} (hq : 1 < q) (m : ℕ) :
    qBinom q m 1 = (q ^ m - 1) / (q - 1) := by
  rw [eq_div_iff (sub_ne_zero.mpr hq.ne')]; simpa using qBinom_mul_pow_sub_one_ring q m 0

/-! ### 1. Signed-Exponent Auxiliary Degree Bound $t_0(q, n, t)$ -/

/-- Auxiliary degree bound
$t_0(q, n, t) = \min\bigl\{\binom{t}{1}_q,\; q^{3t - n - 1}\binom{n - 2t + 1}{1}_q\bigr\}$ over
$\mathbb{R}$, with integer exponent $3t - n - 1 \in \mathbb{Z}$. -/
noncomputable def auxDegreeBound (q n t : ℕ) : ℝ :=
  min (qBinom q t 1 : ℝ)
    ((q : ℝ) ^ (3 * (t : ℤ) - (n : ℤ) - 1) * (qBinom q (n - 2 * t + 1) 1 : ℝ))

/-- Definitional unfolding of `auxDegreeBound`. -/
theorem auxDegreeBound_def (q n t : ℕ) :
    auxDegreeBound q n t = min (qBinom q t 1 : ℝ)
      ((q : ℝ) ^ (3 * (t : ℤ) - (n : ℤ) - 1) * (qBinom q (n - 2 * t + 1) 1 : ℝ)) := rfl

/-- When $q \ge 1$ and $n \ge 3t - 1$, `auxDegreeBound q n t` equals $\binom{t}{1}_q$. -/
theorem auxDegreeBound_eq_of_ge {q n t : ℕ} (hq : 1 ≤ q) (hn : 3 * t - 1 ≤ n) :
    auxDegreeBound q n t = (qBinom q t 1 : ℝ) := by
  rw [auxDegreeBound_def, min_eq_left_iff]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [qBinom_eq_zero_of_lt (q : ℝ) Nat.zero_lt_one]
    exact mul_nonneg (zpow_nonneg hq_pos.le _) (qBinom_nonneg hq_pos.le _ _)
  · let d := n - (3 * t - 1)
    have hreal : (q : ℝ) ^ d * (qBinom q t 1 : ℝ) ≤ (qBinom q (d + t) 1 : ℝ) := by
      rw [qBinom_add_one_right]; linarith [qBinom_nonneg hq_pos.le d 1]
    rw [show 3 * (t : ℤ) - (n : ℤ) - 1 = -(d : ℤ) by omega,
      show n - 2 * t + 1 = d + t by omega, zpow_neg, zpow_natCast,
      ← inv_mul_cancel_left₀ (pow_ne_zero d hq_pos.ne') (qBinom q t 1 : ℝ)]
    exact mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr (pow_nonneg hq_pos.le d))

/-- When $2t \le n < 3t - 1$, `auxDegreeBound q n t` equals
$q^{3t - n - 1}\binom{n - 2t + 1}{1}_q$. -/
theorem auxDegreeBound_eq_of_lt {q n t : ℕ} (hn_ge : 2 * t ≤ n) (hn_lt : n < 3 * t - 1) :
    auxDegreeBound q n t = ((q ^ (3 * t - n - 1) * qBinom q (n - 2 * t + 1) 1 : ℕ) : ℝ) := by
  have hadd := qBinom_add_one_right q (3 * t - n - 1) (n - 2 * t + 1)
  rw [show (3 * t - n - 1) + (n - 2 * t + 1) = t by omega] at hadd
  rw [auxDegreeBound_def, show 3 * (t : ℤ) - (n : ℤ) - 1 = ((3 * t - n - 1 : ℕ) : ℤ) by omega,
    zpow_natCast, ← qBinom_natCast, ← qBinom_natCast, Nat.cast_mul, Nat.cast_pow, min_eq_right_iff]
  exact_mod_cast (by omega : q ^ (3 * t - n - 1) * qBinom q (n - 2 * t + 1) 1 ≤ qBinom q t 1)

/-- For $q \ge 1$ and $t \ge 1$, `auxDegreeBound q n t` is strictly positive. -/
theorem auxDegreeBound_pos {q n t : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) : 0 < auxDegreeBound q n t := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [auxDegreeBound_def, lt_min_iff]
  exact ⟨qBinom_pos hq_pos.le ht,
    mul_pos (zpow_pos hq_pos _) (qBinom_pos hq_pos.le (Nat.le_add_left 1 _))⟩

/-- Strict upper bound $t_0(q, n, t) < q^{t + 1} \binom{n - 2t}{1}_q$ for $q \ge 2$, $t \ge 2$,
and $n \ge 2t + 1$. -/
theorem auxDegreeBound_lt_pow_mul_qBinom {q n t : ℕ} (hq : 2 ≤ q) (ht : 2 ≤ t)
    (hn : 2 * t + 1 ≤ n) :
    auxDegreeBound q n t < (q : ℝ) ^ (t + 1) * (qBinom q (n - 2 * t) 1 : ℝ) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < (q : ℝ) := by linarith
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  rcases le_or_gt (3 * t - 1) n with hn_ge | hn_lt
  · rw [auxDegreeBound_eq_of_ge (by omega) hn_ge, qBinom_one_right_eq_div hq1,
      div_lt_iff₀ hqm1_pos]
    have hqb1 : (1 : ℝ) ≤ (qBinom q (n - 2 * t) 1 : ℝ) :=
      one_le_qBinom (by linarith) (by omega : 1 ≤ n - 2 * t)
    have hpow : (q : ℝ) ^ t ≤ (q : ℝ) ^ (t + 1) := pow_le_pow_right₀ hq1.le (Nat.le_succ t)
    have hqm1_ge : (1 : ℝ) ≤ (q : ℝ) - 1 := by linarith
    have h1 : (q : ℝ) ^ (t + 1) ≤ (q : ℝ) ^ (t + 1) * (qBinom q (n - 2 * t) 1 : ℝ) :=
      le_mul_of_one_le_right (pow_nonneg (by linarith) _) hqb1
    linarith [h1.trans (le_mul_of_one_le_right (le_trans (pow_nonneg (by linarith) _) h1) hqm1_ge)]
  · rw [auxDegreeBound_eq_of_lt (by omega) hn_lt, Nat.cast_mul, Nat.cast_pow, qBinom_natCast]
    let m := n - 2 * t
    rw [show t + 1 = (3 * t - n - 1) + (m + 2) by omega, pow_add, mul_assoc]
    apply mul_lt_mul_of_pos_left _ (pow_pos (by linarith : (0 : ℝ) < (q : ℝ)) _)
    rw [qBinom_one_right_eq_div hq1, qBinom_one_right_eq_div hq1, ← mul_div_assoc,
      div_lt_div_iff_of_pos_right hqm1_pos]
    have hqm_ge : (2 : ℝ) ≤ (q : ℝ) ^ m :=
      (by simpa using hq2 : (2 : ℝ) ≤ (q : ℝ) ^ 1).trans (pow_le_pow_right₀ hq1.le (by omega))
    have hpow_lt : (q : ℝ) ^ (m + 1) < (q : ℝ) ^ (m + 2) :=
      pow_lt_pow_right₀ hq1 (Nat.lt_succ_self (m + 1))
    linarith [le_mul_of_one_le_right (pow_nonneg (by linarith : (0 : ℝ) ≤ q) (m + 2))
      (by linarith : (1 : ℝ) ≤ (q : ℝ) ^ m - 1)]

/-! ### 2. Auxiliary Subspace Family $\mathcal{A}(F_0, T)$ and Complement Invariance -/

section VectorSpace

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Canonical auxiliary family $\mathcal{A}(F_0, T)$ of $t$-subspaces $A \le V$ disjoint from $T$
with $\dim_F(A \sqcap F_0) = t - 1$ and $F_0 = U \oplus (A \sqcap F_0)$ for some $(t + 1)$-subspace
$U \le F_0$ containing $T$ with $|\mathcal{F}_U| > 1$. -/
noncomputable def auxSubspaces (ℱ : Finset (Submodule F V)) (t : ℕ)
    (F₀ T : Submodule F V) : Finset (Submodule F V) :=
  ((grassmannian F V t).finite_toSet.sep (fun A ↦
    Disjoint A T ∧ Module.finrank F ↥(A ⊓ F₀) = t - 1 ∧
      ∃ U ∈ grassmannianLe F₀ (t + 1), T ≤ U ∧ 1 < (containingSubfamily ℱ U).card ∧
        Disjoint U (A ⊓ F₀) ∧ U ⊔ (A ⊓ F₀) = F₀)).toFinset

/-- Definitional unfolding of `auxSubspaces`. -/
theorem auxSubspaces_def (ℱ : Finset (Submodule F V)) (t : ℕ) (F₀ T : Submodule F V) :
    auxSubspaces ℱ t F₀ T = ((grassmannian F V t).finite_toSet.sep (fun A ↦
      Disjoint A T ∧ Module.finrank F ↥(A ⊓ F₀) = t - 1 ∧
        ∃ U ∈ grassmannianLe F₀ (t + 1), T ≤ U ∧ 1 < (containingSubfamily ℱ U).card ∧
          Disjoint U (A ⊓ F₀) ∧ U ⊔ (A ⊓ F₀) = F₀)).toFinset := rfl

@[simp, grind =]
theorem mem_auxSubspaces_iff {ℱ : Finset (Submodule F V)} {t : ℕ} {F₀ T A : Submodule F V} :
    A ∈ auxSubspaces ℱ t F₀ T ↔ A ∈ grassmannian F V t ∧ Disjoint A T ∧
      Module.finrank F ↥(A ⊓ F₀) = t - 1 ∧ ∃ U ∈ grassmannianLe F₀ (t + 1),
        T ≤ U ∧ 1 < (containingSubfamily ℱ U).card ∧ Disjoint U (A ⊓ F₀) ∧ U ⊔ (A ⊓ F₀) = F₀ := by
  simp [auxSubspaces_def, and_assoc]

/-- Every member of `auxSubspaces ℱ t F₀ T` belongs to `grassmannian F V t`. -/
theorem auxSubspaces_subset_grassmannian (ℱ : Finset (Submodule F V)) (t : ℕ)
    (F₀ T : Submodule F V) : auxSubspaces ℱ t F₀ T ⊆ grassmannian F V t :=
  fun _ hA ↦ (mem_auxSubspaces_iff.mp hA).1

/-- Every $A \in \mathrm{auxSubspaces}\ \mathcal{F}\ t\ F_0\ T$ has $A \ne T$ when $t \ge 1$. -/
theorem ne_of_mem_auxSubspaces {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t)
    {F₀ T A : Submodule F V} (hA : A ∈ auxSubspaces ℱ t F₀ T) : A ≠ T := by
  rintro rfl; rcases mem_auxSubspaces_iff.mp hA with ⟨hAg, hAA, -⟩
  have hdim : Module.finrank F A = t := mem_grassmannian_iff.mp hAg
  rw [disjoint_self.mp hAA, finrank_bot] at hdim; omega

/-- If $\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ k$ is cover-free, $F_0 \in \mathcal{F}$,
and $A \in \mathrm{auxSubspaces}\ \mathcal{F}\ t\ F_0\ T$, then $A \sqcap F_0$ is private. -/
theorem isPrivateSubspace_inf_of_mem_auxSubspaces {ℱ : Finset (Submodule F V)} {k t : ℕ}
    (hℱ_unif : ℱ ⊆ grassmannian F V k) (hℱ : IsSubspaceCoverFree ℱ)
    {F₀ T A : Submodule F V} (hF₀ : F₀ ∈ ℱ) (hA : A ∈ auxSubspaces ℱ t F₀ T) :
    IsPrivateSubspace ℱ F₀ (A ⊓ F₀) := by
  rcases mem_auxSubspaces_iff.mp hA with ⟨-, -, -, U, _, -, hUcard, -, hUsup⟩
  rcases isPrivateSubspace_or_of_sup_eq hℱ_unif hℱ hF₀ hUsup with hprivU | hprivAF
  · rw [isPrivateSubspace_iff_containingSubfamily_eq_singleton.mp hprivU,
      Finset.card_singleton] at hUcard; omega
  · exact hprivAF

/-- For $t \ge 1$, if $\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ k$ is cover-free,
$F_0 \in \mathcal{F}$, and $A \in \mathrm{auxSubspaces}\ \mathcal{F}\ t\ F_0\ T$, then
`containingSubfamily ℱ A = ∅`. -/
theorem containingSubfamily_eq_empty_of_mem_auxSubspaces {ℱ : Finset (Submodule F V)} {k t : ℕ}
    (ht : 1 ≤ t) (hℱ_unif : ℱ ⊆ grassmannian F V k) (hℱ : IsSubspaceCoverFree ℱ)
    {F₀ T A : Submodule F V} (hF₀ : F₀ ∈ ℱ) (hA : A ∈ auxSubspaces ℱ t F₀ T) :
    containingSubfamily ℱ A = ∅ := by
  have hpriv := isPrivateSubspace_inf_of_mem_auxSubspaces hℱ_unif hℱ hF₀ hA
  rcases mem_auxSubspaces_iff.mp hA with ⟨hAg, -, hAFdim, -⟩
  have hAdim : Module.finrank F A = t := mem_grassmannian_iff.mp hAg
  rw [Finset.eq_empty_iff_forall_notMem]; intro F₁ hF₁
  rcases mem_containingSubfamily_iff.mp hF₁ with ⟨hF₁ℱ, hAF₁⟩
  obtain rfl : F₁ = F₀ := hpriv.2.2 hF₁ℱ (inf_le_left.trans hAF₁)
  rw [inf_eq_left.mpr hAF₁, hAdim] at hAFdim; omega

/-- Direct-sum splitting of $F_0$ along a complement $R$ of $T \le F_0$: when
$F_0 \in \mathrm{grassmannian}\ F\ V\ (2t)$, $T \in \mathrm{grassmannianLe}\ F_0\ t$, and
`IsCompl T R`, $F_0 = T \oplus (F_0 \sqcap R)$ and $\dim_F(F_0 \sqcap R) = t$. -/
theorem finrank_inf_eq_of_isCompl {t : ℕ} {F₀ T R : Submodule F V}
    (hF₀ : F₀ ∈ grassmannian F V (2 * t)) (hT : T ∈ grassmannianLe F₀ t) (hTR : IsCompl T R) :
    T ⊔ (F₀ ⊓ R) = F₀ ∧ Disjoint T (F₀ ⊓ R) ∧ Module.finrank F ↥(F₀ ⊓ R) = t := by
  rcases mem_grassmannianLe_iff.mp hT with ⟨hTF₀, hTdim⟩
  have hF₀dim : Module.finrank F F₀ = 2 * t := mem_grassmannian_iff.mp hF₀
  have hsup : T ⊔ (F₀ ⊓ R) = F₀ := by
    have h := inf_sup_of_le (S := R) hTF₀
    rw [hTR.sup_eq_top, inf_top_eq, inf_comm R F₀] at h; exact h.symm
  have hdisj : Disjoint T (F₀ ⊓ R) := hTR.disjoint.mono_right inf_le_right
  have hmod := finrank_sup_add_finrank_inf_eq T (F₀ ⊓ R)
  rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, hF₀dim, hTdim] at hmod
  exact ⟨hsup, hdisj, by omega⟩

/-- Complement-invariance characterization of `auxSubspaces` along any `R` with `IsCompl T R`. -/
theorem mem_auxSubspaces_iff_exists_line_of_isCompl {ℱ : Finset (Submodule F V)} {t : ℕ}
    {F₀ T R A : Submodule F V} (hT : T ∈ grassmannianLe F₀ t) (hTR : IsCompl T R) :
    A ∈ auxSubspaces ℱ t F₀ T ↔ A ∈ grassmannian F V t ∧ Module.finrank F ↥(A ⊓ T) = 0 ∧
      Module.finrank F ↥(A ⊓ F₀) = t - 1 ∧ ∃ E ∈ grassmannianLe (F₀ ⊓ R) 1,
        1 < (containingSubfamily ℱ (T ⊔ E)).card ∧ Disjoint T E ∧
          Disjoint (T ⊔ E) (A ⊓ F₀) ∧ (T ⊔ E) ⊔ (A ⊓ F₀) = F₀ := by
  rcases mem_grassmannianLe_iff.mp hT with ⟨hTF₀, hTdim⟩
  rw [mem_auxSubspaces_iff, disjoint_iff, ← finrank_eq_zero]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨U, hUg, hTU, hUcard, hUdisj, hUsup⟩
    rcases mem_grassmannianLe_iff.mp hUg with ⟨hUF₀, hUdim⟩
    set E := U ⊓ R
    have hTE_eq : T ⊔ E = U := by
      have h := inf_sup_of_le (S := R) hTU
      rw [hTR.sup_eq_top, inf_top_eq, inf_comm R U] at h; exact h.symm
    have hTE_disj : Disjoint T E := hTR.disjoint.mono_right inf_le_right
    have hEdim : Module.finrank F E = 1 := by
      have hmod := finrank_sup_add_finrank_inf_eq T E
      rw [hTE_eq, hTE_disj.eq_bot, finrank_bot, add_zero, hUdim, hTdim] at hmod; omega
    exact ⟨E, mem_grassmannianLe_iff.mpr ⟨inf_le_inf_right R hUF₀, hEdim⟩,
      hTE_eq.symm ▸ hUcard, hTE_disj, hTE_eq.symm ▸ hUdisj, hTE_eq.symm ▸ hUsup⟩
  · rintro ⟨E, hEg, hcard, hTE_disj, hdisj, hsup⟩
    rcases mem_grassmannianLe_iff.mp hEg with ⟨hEFR, hEdim⟩
    have hUdim : Module.finrank F ↥(T ⊔ E) = t + 1 := by
      have hmod := finrank_sup_add_finrank_inf_eq T E
      rw [hTE_disj.eq_bot, finrank_bot, add_zero, hTdim, hEdim] at hmod; exact hmod
    exact ⟨T ⊔ E, mem_grassmannianLe_iff.mpr ⟨sup_le hTF₀ (hEFR.trans inf_le_left), hUdim⟩,
      le_sup_left, hcard, hdisj, hsup⟩

/-! ### 3. Degree and Pair-Incidence Upper Bounds on Auxiliary Subspaces -/

/-- Fiber-free degree bound for `auxSubspaces`: for $t \ge 2$,
$\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ (2t)$ cover-free, and
$A \in \mathrm{grassmannian}\ F\ V\ t$, the number of $F_0 \in \mathcal{F}$ admitting some
$T \in \mathrm{grassmannianLe}\ F_0\ t$ with $A \in \mathrm{auxSubspaces}\ \mathcal{F}\ t\ F_0\ T$
is at most `auxDegreeBound (Nat.card F) (Module.finrank F V) t`. -/
theorem card_exists_auxSubspaces_le_auxDegreeBound {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 2 ≤ t) (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    {A : Submodule F V} (hA : A ∈ grassmannian F V t) :
    (((ℱ.finite_toSet.sep (fun F₀ ↦
        ∃ T ∈ grassmannianLe F₀ t, A ∈ auxSubspaces ℱ t F₀ T)).toFinset.card : ℕ) : ℝ) ≤
      auxDegreeBound (Nat.card F) (Module.finrank F V) t := by
  classical
  let q := Nat.card F
  let n := Module.finrank F V
  have hq1 : 1 ≤ q := one_le_card_ring F
  have hAdim : Module.finrank F A = t := mem_grassmannian_iff.mp hA
  set 𝒮 := (ℱ.finite_toSet.sep (fun F₀ ↦
    ∃ T ∈ grassmannianLe F₀ t, A ∈ auxSubspaces ℱ t F₀ T)).toFinset
  rcases 𝒮.eq_empty_or_nonempty with h𝒮_emp | ⟨F₁, hF₁_mem⟩
  · rw [h𝒮_emp, Finset.card_empty, Nat.cast_zero]; exact (auxDegreeBound_pos hq1 (by omega)).le
  have hmaps : Set.MapsTo (fun F₀ ↦ A ⊓ F₀) (𝒮 : Set (Submodule F V))
      (grassmannianLe A (t - 1) : Set (Submodule F V)) := fun F₀ hF₀ ↦ by
    simp only [𝒮, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hF₀
    rcases hF₀ with ⟨-, T, -, hAT⟩
    exact mem_grassmannianLe_iff.mpr ⟨inf_le_left, (mem_auxSubspaces_iff.mp hAT).2.2.1⟩
  have hinj : Set.InjOn (fun F₀ ↦ A ⊓ F₀) (𝒮 : Set (Submodule F V)) := fun F₀ hF₀ F₀' hF₀' hEq ↦ by
    dsimp only at hEq
    simp only [𝒮, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hF₀ hF₀'
    rcases hF₀ with ⟨hF₀ℱ, T, -, hAT⟩
    exact ((isPrivateSubspace_inf_of_mem_auxSubspaces hℱ_unif hℱ hF₀ℱ hAT).2.2
      hF₀'.1 (hEq ▸ inf_le_right)).symm
  have hcard_le_t : 𝒮.card ≤ qBinom q t 1 := by
    have hle := Finset.card_le_card_of_injOn (fun F₀ ↦ A ⊓ F₀) (fun F₀ hF₀ ↦ hmaps hF₀) hinj
    rwa [card_grassmannianLe, hAdim, qBinom_symm q (by omega : 1 ≤ t)] at hle
  rcases le_or_gt (3 * t - 1) n with hn_ge | hn_lt
  · rw [auxDegreeBound_eq_of_ge hq1 hn_ge, ← qBinom_natCast]; exact_mod_cast hcard_le_t
  · have hF₁_prop : F₁ ∈ (ℱ : Set (Submodule F V)) ∧
        ∃ T ∈ grassmannianLe F₁ t, A ∈ auxSubspaces ℱ t F₁ T := by
      simpa only [𝒮, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hF₁_mem
    rcases hF₁_prop with ⟨hF₁ℱ, T₁, -, hAF₁⟩
    have hF₁dim : Module.finrank F F₁ = 2 * t := mem_grassmannian_iff.mp (hℱ_unif hF₁ℱ)
    have hn_ge : 2 * t ≤ n := hF₁dim ▸ Submodule.finrank_le F₁
    rw [auxDegreeBound_eq_of_lt hn_ge hn_lt]
    rcases mem_auxSubspaces_iff.mp hAF₁ with ⟨-, -, hAF₁dim, U₁, hU₁g, -, hU₁card, hU₁disj, hU₁sup⟩
    rcases mem_grassmannianLe_iff.mp hU₁g with ⟨hU₁F₁, hU₁dim⟩
    obtain ⟨F₂, hF₂mem, hF₂ne⟩ := Finset.exists_mem_ne hU₁card F₁
    rcases mem_containingSubfamily_iff.mp hF₂mem with ⟨hF₂ℱ, hU₁F₂⟩
    have hF₂dim : Module.finrank F F₂ = 2 * t := mem_grassmannian_iff.mp (hℱ_unif hF₂ℱ)
    have hF₁F₂_dim : 4 * t - n ≤ Module.finrank F ↥(F₁ ⊓ F₂) := by
      have hmod := finrank_sup_add_finrank_inf_eq F₁ F₂
      have hle : Module.finrank F ↥(F₁ ⊔ F₂) ≤ n := Submodule.finrank_le (F₁ ⊔ F₂)
      rw [hF₁dim, hF₂dim] at hmod; omega
    have hsplit : F₁ ⊓ F₂ = U₁ ⊔ (A ⊓ F₁ ⊓ F₂) ∧ Disjoint U₁ (A ⊓ F₁ ⊓ F₂) := by
      have hd := inf_sup_directSum_of_le (F₀ := F₁ ⊓ F₂) hU₁disj (le_inf hU₁F₁ hU₁F₂)
      have hinf_eq : (A ⊓ F₁) ⊓ (F₁ ⊓ F₂) = A ⊓ F₁ ⊓ F₂ := by ext x; simp only [mem_inf]; tauto
      rwa [hU₁sup, inf_eq_left.mpr inf_le_left, hinf_eq] at hd
    have hAF₁F₂_ge : 3 * t - n - 1 ≤ Module.finrank F ↥(A ⊓ F₁ ⊓ F₂) := by
      have hmod := finrank_sup_add_finrank_inf_eq U₁ (A ⊓ F₁ ⊓ F₂)
      rw [← hsplit.1, hsplit.2.eq_bot, finrank_bot, add_zero, hU₁dim] at hmod; omega
    have hU₁A_disj : Disjoint U₁ A := by
      rw [disjoint_iff, ← inf_eq_left.mpr hU₁F₁, inf_assoc, inf_comm F₁ A]; exact hU₁disj.eq_bot
    obtain ⟨ψ, hbij, hcompl⟩ :=
      exists_bijective_isCompl_grassmannianLe (W := A) (k := 1) (by omega)
    rw [hAdim] at hbij
    let ℒ := grassmannianLe (A ⊓ F₁ ⊓ F₂) 1
    have hℒ_sub : ℒ ⊆ grassmannianLe A 1 := grassmannianLe_mono (inf_le_left.trans inf_le_left) 1
    have hmiss : ∀ G ∈ ℒ, ∀ F₃ ∈ ℱ, ¬ ψ G ≤ F₃ := by
      intro G hG F₃ hF₃ hψF₃; obtain ⟨-, hGsup⟩ := hcompl G (hℒ_sub hG)
      have hGAF : G ≤ A ⊓ F₁ ⊓ F₂ := (mem_grassmannianLe_iff.mp hG).1
      have hGF₁ : G ≤ F₁ := hGAF.trans (inf_le_left.trans inf_le_right)
      have hGF₂ : G ≤ F₂ := hGAF.trans inf_le_right
      rcases eq_or_ne F₁ F₃ with rfl | h13
      · rw [inf_eq_left.mpr (hGsup ▸ sup_le hGF₁ hψF₃), hAdim] at hAF₁dim; omega
      rcases eq_or_ne F₂ F₃ with rfl | h23
      · have hmod := finrank_sup_add_finrank_inf_eq U₁ A
        rw [hU₁A_disj.eq_bot, finrank_bot, add_zero, hU₁dim, hAdim] at hmod
        have hle := finrank_mono (sup_le hU₁F₂ (hGsup ▸ sup_le hGF₂ hψF₃))
        rw [hmod, hF₂dim] at hle; omega
      · have hAF₁_eq : A ⊓ F₁ = G ⊔ (ψ G ⊓ F₁) := by
          have h := inf_sup_of_le (S := ψ G) hGF₁; rwa [hGsup, inf_comm F₁ A] at h
        have hcov : F₁ ≤ (F₁ ⊓ F₂) ⊔ (F₁ ⊓ F₃) := hU₁sup.symm.le.trans <| by
          rw [hAF₁_eq]
          exact sup_le ((le_inf hU₁F₁ hU₁F₂).trans le_sup_left)
            (sup_le ((le_inf hGF₁ hGF₂).trans le_sup_left)
              ((inf_le_inf_right F₁ hψF₃).trans (by rw [inf_comm]; exact le_sup_right)))
        exact hℱ.not_le_inf_sup_inf_of_subset_grassmannian hℱ_unif hF₁ℱ hF₂ℱ hF₃
          hF₂ne.symm h13 hcov
    let 𝒥 := 𝒮.image (fun F₀ ↦ A ⊓ F₀)
    let ℐ := ℒ.image ψ
    have h𝒥_sub : 𝒥 ⊆ grassmannianLe A (t - 1) := by
      intro X hX; rcases Finset.mem_image.mp hX with ⟨F₀, hF₀, rfl⟩; exact hmaps hF₀
    have hℐ_sub : ℐ ⊆ grassmannianLe A (t - 1) := by
      intro X hX; rcases Finset.mem_image.mp hX with ⟨G, hG, rfl⟩; exact hbij.mapsTo (hℒ_sub hG)
    have hdisj_𝒥ℐ : Disjoint 𝒥 ℐ := by
      rw [Finset.disjoint_left]; intro X hX𝒥 hXℐ
      rcases Finset.mem_image.mp hX𝒥 with ⟨F₀, hF₀, rfl⟩
      rcases Finset.mem_image.mp hXℐ with ⟨G, hG, hψEq⟩
      have hm : F₀ ∈ (ℱ : Set (Submodule F V)) ∧
          ∃ T ∈ grassmannianLe F₀ t, A ∈ auxSubspaces ℱ t F₀ T := by
        simpa only [𝒮, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hF₀
      exact hmiss G hG F₀ hm.1 (hψEq ▸ inf_le_right)
    have h𝒥_card : 𝒥.card = 𝒮.card := Finset.card_image_of_injOn hinj
    have hℐ_card : ℐ.card = qBinom q (Module.finrank F ↥(A ⊓ F₁ ⊓ F₂)) 1 := by
      rw [Finset.card_image_of_injOn (hbij.injOn.mono hℒ_sub), card_grassmannianLe]
    have hunion_le : 𝒥.card + ℐ.card ≤ qBinom q t 1 := by
      rw [← Finset.card_union_of_disjoint hdisj_𝒥ℐ]
      have hle := Finset.card_le_card (Finset.union_subset h𝒥_sub hℐ_sub)
      rwa [card_grassmannianLe, hAdim, qBinom_symm q (by omega : 1 ≤ t)] at hle
    have hmono := qBinom_one_right_mono q hAF₁F₂_ge
    have ht_eq := qBinom_add_one_right q (3 * t - n - 1) (n - 2 * t + 1)
    rw [show (3 * t - n - 1) + (n - 2 * t + 1) = t by omega] at ht_eq
    rw [h𝒥_card, hℐ_card, ht_eq] at hunion_le
    exact_mod_cast (by omega : 𝒮.card ≤ q ^ (3 * t - n - 1) * qBinom q (n - 2 * t + 1) 1)

/-- Restricted degree bound in $\mathcal{F}_T$: for $t \ge 2$,
$\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ (2t)$ cover-free, and
$A, T \in \mathrm{grassmannian}\ F\ V\ t$,
$|\{F_0 \in \mathcal{F}_T : A \in \mathrm{auxSubspaces}\ \mathcal{F}\ t\ F_0\ T\}| \le t_0$. -/
theorem card_containingSubfamily_auxSubspaces_le_auxDegreeBound
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 2 ≤ t)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    {A T : Submodule F V} (hA : A ∈ grassmannian F V t) (hT : T ∈ grassmannian F V t) :
    ((((containingSubfamily ℱ T).finite_toSet.sep
        (fun F₀ ↦ A ∈ auxSubspaces ℱ t F₀ T)).toFinset.card : ℕ) : ℝ) ≤
      auxDegreeBound (Nat.card F) (Module.finrank F V) t := by
  have hTdim : Module.finrank F T = t := mem_grassmannian_iff.mp hT
  have hsub : ((containingSubfamily ℱ T).finite_toSet.sep
      (fun F₀ ↦ A ∈ auxSubspaces ℱ t F₀ T)).toFinset ⊆
    (ℱ.finite_toSet.sep
      (fun F₀ ↦ ∃ T' ∈ grassmannianLe F₀ t, A ∈ auxSubspaces ℱ t F₀ T')).toFinset := by
    intro F₀ hF₀
    simp only [Set.Finite.mem_toFinset, Finset.mem_coe, mem_containingSubfamily_iff,
      Set.mem_ofPred_eq] at hF₀ ⊢
    exact ⟨hF₀.1.1, T, mem_grassmannianLe_iff.mpr ⟨hF₀.1.2, hTdim⟩, hF₀.2⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (card_exists_auxSubspaces_le_auxDegreeBound ht hℱ_unif hℱ hA)

/-- Sum-of-fibers upper bound on pairs $(F_0, T)$ with $T \in \mathrm{grassmannianLe}\ F_0\ t$ and
$A \in \mathrm{auxSubspaces}\ \mathcal{F}\ t\ F_0\ T$. -/
theorem sum_card_auxSubspaces_le {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 2 ≤ t)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    {A : Submodule F V} (hA : A ∈ grassmannian F V t) :
    ((∑ F₀ ∈ ℱ, ((grassmannianLe F₀ t).finite_toSet.sep
        (fun T ↦ A ∈ auxSubspaces ℱ t F₀ T)).toFinset.card : ℕ) : ℝ) ≤
      auxDegreeBound (Nat.card F) (Module.finrank F V) t *
        (Nat.card F : ℝ) ^ (t * (t - 1)) * (qBinom (Nat.card F) (t + 1) 1 : ℝ) := by
  let q := Nat.card F
  let fib : Submodule F V → Finset (Submodule F V) := fun F₀ ↦
    ((grassmannianLe F₀ t).finite_toSet.sep (fun T ↦ A ∈ auxSubspaces ℱ t F₀ T)).toFinset
  set 𝒮 := (ℱ.finite_toSet.sep (fun F₀ ↦
    ∃ T ∈ grassmannianLe F₀ t, A ∈ auxSubspaces ℱ t F₀ T)).toFinset
  have h𝒮_sub : 𝒮 ⊆ ℱ := fun F₀ hF₀ ↦ by
    simp only [𝒮, Set.Finite.mem_toFinset, Finset.mem_coe, Set.mem_ofPred_eq] at hF₀; exact hF₀.1
  have hsum_eq : ∑ F₀ ∈ ℱ, (fib F₀).card = ∑ F₀ ∈ 𝒮, (fib F₀).card := by
    refine (Finset.sum_subset h𝒮_sub fun F₀ hF₀ℱ hnot ↦ ?_).symm
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro T hT
    simp only [fib, Set.Finite.mem_toFinset, Finset.mem_coe, Set.mem_ofPred_eq] at hT
    apply hnot; simp only [𝒮, Set.Finite.mem_toFinset, Finset.mem_coe, Set.mem_ofPred_eq]
    exact ⟨hF₀ℱ, T, hT.1, hT.2⟩
  have hfib_le : ∀ F₀ ∈ 𝒮, (fib F₀).card ≤ q ^ (t * (t - 1)) * qBinom q (t + 1) 1 := by
    intro F₀ hF₀
    simp only [𝒮, Set.Finite.mem_toFinset, Finset.mem_coe, Set.mem_ofPred_eq] at hF₀
    rcases hF₀ with ⟨hF₀ℱ, T₀, -, hAT₀⟩
    have hF₀dim : Module.finrank F F₀ = 2 * t := mem_grassmannian_iff.mp (hℱ_unif hF₀ℱ)
    have hAF₀dim : Module.finrank F ↥(A ⊓ F₀) = t - 1 := (mem_auxSubspaces_iff.mp hAT₀).2.2.1
    have hsub : fib F₀ ⊆ disjointSubspaces F₀ (A ⊓ F₀) t := fun T hT ↦ by
      simp only [fib, Set.Finite.mem_toFinset, Finset.mem_coe, Set.mem_ofPred_eq] at hT
      rcases mem_grassmannianLe_iff.mp hT.1 with ⟨hTF₀, hTdim⟩
      exact mem_disjointSubspaces_iff.mpr
        ⟨hTF₀, (mem_auxSubspaces_iff.mp hT.2).2.1.mono_left inf_le_left, hTdim⟩
    have hcard := Finset.card_le_card hsub
    have hsymm := qBinom_symm q (by omega : 1 ≤ t + 1)
    rw [show t + 1 - 1 = t by omega] at hsymm
    rwa [card_disjointSubspaces inf_le_right t, hF₀dim, hAF₀dim,
      show 2 * t - (t - 1) = t + 1 by omega, hsymm] at hcard
  have hnat : ∑ F₀ ∈ ℱ, (fib F₀).card ≤ 𝒮.card * (q ^ (t * (t - 1)) * qBinom q (t + 1) 1) := by
    rw [hsum_eq]; exact (Finset.sum_le_sum hfib_le).trans (by rw [Finset.sum_const, smul_eq_mul])
  have hnonneg : (0 : ℝ) ≤ (q : ℝ) ^ (t * (t - 1)) * (qBinom q (t + 1) 1 : ℝ) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg q) _) (qBinom_nonneg (Nat.cast_nonneg q) _ _)
  have hcast : ((∑ F₀ ∈ ℱ, (fib F₀).card : ℕ) : ℝ) ≤
      (𝒮.card : ℝ) * ((q : ℝ) ^ (t * (t - 1)) * (qBinom q (t + 1) 1 : ℝ)) := by
    rw [← qBinom_natCast]; exact_mod_cast hnat
  have hmul := mul_le_mul_of_nonneg_right
    (card_exists_auxSubspaces_le_auxDegreeBound ht hℱ_unif hℱ hA) hnonneg
  linarith [hcast, hmul]

/-- Pair-`Finset` form of the total incidence upper bound on
$\{(F_0, T) \in \mathcal{F} \times \mathrm{grassmannian}\ F\ V\ t : T \le F_0 \wedge
A \in \mathrm{auxSubspaces}\ \mathcal{F}\ t\ F_0\ T\}$. -/
theorem card_pairs_auxSubspaces_le {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 2 ≤ t)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    {A : Submodule F V} (hA : A ∈ grassmannian F V t) :
    (((((ℱ ×ˢ grassmannian F V t).finite_toSet.sep
        (fun p ↦ p.2 ≤ p.1 ∧ A ∈ auxSubspaces ℱ t p.1 p.2)).toFinset).card : ℕ) : ℝ) ≤
      auxDegreeBound (Nat.card F) (Module.finrank F V) t *
        (Nat.card F : ℝ) ^ (t * (t - 1)) * (qBinom (Nat.card F) (t + 1) 1 : ℝ) := by
  classical
  let fib : Submodule F V → Finset (Submodule F V) := fun F₀ ↦
    ((grassmannianLe F₀ t).finite_toSet.sep (fun T ↦ A ∈ auxSubspaces ℱ t F₀ T)).toFinset
  have hEq : ((ℱ ×ˢ grassmannian F V t).finite_toSet.sep
      (fun p ↦ p.2 ≤ p.1 ∧ A ∈ auxSubspaces ℱ t p.1 p.2)).toFinset =
    ℱ.biUnion (fun F₀ ↦ (fib F₀).image (fun T ↦ (F₀, T))) := by
    ext ⟨F₀, T⟩
    simp only [Set.Finite.mem_toFinset, Finset.mem_coe, Finset.mem_product, mem_grassmannian_iff,
      Set.mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq, fib,
      mem_grassmannianLe_iff]
    exact ⟨fun ⟨⟨hF₀, hTdim⟩, hTF₀, hAT⟩ ↦ ⟨F₀, hF₀, T, ⟨⟨hTF₀, hTdim⟩, hAT⟩, rfl, rfl⟩,
      fun ⟨_, hF₀', _, ⟨⟨hTF₀, hTdim⟩, hAT⟩, rfl, rfl⟩ ↦ ⟨⟨hF₀', hTdim⟩, hTF₀, hAT⟩⟩
  have hdisj : (ℱ : Set (Submodule F V)).PairwiseDisjoint
      (fun F₀ ↦ (fib F₀).image (fun T ↦ (F₀, T))) := by
    intro F₁ _ F₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨_, -, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨_, -, hEqp⟩
    exact hne (Prod.mk.inj hEqp).1.symm
  have hcard : (((ℱ ×ˢ grassmannian F V t).finite_toSet.sep
      (fun p ↦ p.2 ≤ p.1 ∧ A ∈ auxSubspaces ℱ t p.1 p.2)).toFinset).card =
    ∑ F₀ ∈ ℱ, (fib F₀).card := by
    rw [hEq, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦
      (Prod.mk.inj h).2
  rw [hcard]; exact sum_card_auxSubspaces_le ht hℱ_unif hℱ hA

/-! ### 4. Lower Bound on $\sum_{F_0 \in \mathcal{F}_T} |\mathcal{A}(F_0, T)|$ -/

private lemma card_auxSubspaces_ge_of_isCompl {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 2 ≤ t) (hn : 2 * t ≤ Module.finrank F V) (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t))
    {T R F₀ : Submodule F V} (hT : T ∈ grassmannian F V t) (hTR : IsCompl T R)
    (hF₀ : F₀ ∈ containingSubfamily ℱ T) :
    (Nat.card F) ^ (t ^ 2 + 1) * qBinom (Nat.card F) (Module.finrank F V - 2 * t) 1 *
        (((grassmannianLe (F₀ ⊓ R) 1).finite_toSet.sep
          (fun E ↦ 1 < (containingSubfamily ℱ (T ⊔ E)).card)).toFinset).card ≤
      (auxSubspaces ℱ t F₀ T).card := by
  classical
  let q := Nat.card F
  let n := Module.finrank F V
  rcases mem_containingSubfamily_iff.mp hF₀ with ⟨hF₀ℱ, hTF₀⟩
  have hF₀dim : Module.finrank F F₀ = 2 * t := mem_grassmannian_iff.mp (hℱ_unif hF₀ℱ)
  have hTdim : Module.finrank F T = t := mem_grassmannian_iff.mp hT
  obtain ⟨-, hTFR_disj, hFR_dim⟩ :=
    finrank_inf_eq_of_isCompl (hℱ_unif hF₀ℱ) (mem_grassmannianLe_iff.mpr ⟨hTF₀, hTdim⟩) hTR
  obtain ⟨ψ, hbij, hcompl⟩ :=
    exists_bijective_isCompl_grassmannianLe (W := F₀ ⊓ R) (k := 1) (by omega)
  rw [hFR_dim] at hbij
  set ℒ := ((grassmannianLe (F₀ ⊓ R) 1).finite_toSet.sep
    (fun E ↦ 1 < (containingSubfamily ℱ (T ⊔ E)).card)).toFinset
  have hℒ_sub : ℒ ⊆ grassmannianLe (F₀ ⊓ R) 1 := fun E hE ↦ by
    simp only [ℒ, Set.Finite.mem_toFinset, Finset.mem_coe, Set.mem_ofPred_eq] at hE; exact hE.1
  let ℬ := ℒ.biUnion (fun E ↦ disjointSubspaces (ψ E ⊔ T) T (t - 1))
  have hℬ_disj : (ℒ : Set (Submodule F V)).PairwiseDisjoint
      (fun E ↦ disjointSubspaces (ψ E ⊔ T) T (t - 1)) := fun E₁ hE₁ E₂ hE₂ hne ↦
    disjoint_disjointSubspaces_of_ne hTFR_disj (hbij.mapsTo (hℒ_sub hE₁))
      (hbij.mapsTo (hℒ_sub hE₂)) (fun hEq ↦ hne (hbij.injOn (hℒ_sub hE₁) (hℒ_sub hE₂) hEq))
  have hℬ_card : ℬ.card = ℒ.card * q ^ ((t - 1) * t) := by
    rw [Finset.card_biUnion hℬ_disj]
    have hterm : ∀ E ∈ ℒ, (disjointSubspaces (ψ E ⊔ T) T (t - 1)).card = q ^ ((t - 1) * t) :=
      fun E hE ↦ by
        rcases mem_grassmannianLe_iff.mp (hbij.mapsTo (hℒ_sub hE)) with ⟨hψFR, hψdim⟩
        rw [card_disjointSubspaces_sup (hTFR_disj.mono_right hψFR) hψdim, hTdim]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  let 𝒜 : Submodule F V → Finset (Submodule F V) :=
    fun B ↦ containingSubspaces B t \ grassmannianLe F₀ t
  have hB_props : ∀ B ∈ ℬ, B ≤ F₀ ∧ Disjoint T B ∧ Module.finrank F B = t - 1 ∧
      ∃ E ∈ ℒ, Disjoint (T ⊔ E) B ∧ (T ⊔ E) ⊔ B = F₀ := by
    intro B hB; rcases Finset.mem_biUnion.mp hB with ⟨E, hEℒ, hBmem⟩
    have hEg : E ∈ grassmannianLe (F₀ ⊓ R) 1 := hℒ_sub hEℒ
    rcases mem_grassmannianLe_iff.mp hEg with ⟨hEFR, hEdim⟩
    rcases mem_grassmannianLe_iff.mp (hbij.mapsTo hEg) with ⟨hψFR, -⟩
    rcases mem_disjointSubspaces_iff.mp hBmem with ⟨hB_le_sup, hTB, hBdim⟩
    have hBF₀ : B ≤ F₀ := hB_le_sup.trans (sup_le (hψFR.trans inf_le_left) hTF₀)
    have hTE_disj_B : Disjoint (T ⊔ E) B := by
      rw [disjoint_iff, eq_bot_iff]
      have hle1 : (T ⊔ E) ⊓ B ≤ (T ⊔ E) ⊓ (T ⊔ ψ E) :=
        inf_le_inf_left _ (hB_le_sup.trans (by rw [sup_comm]))
      rw [sup_inf_sup_of_disjoint hTFR_disj hEFR hψFR, (hcompl E hEg).1, sup_bot_eq] at hle1
      exact (le_inf hle1 inf_le_right).trans hTB.eq_bot.le
    have hTE_dim : Module.finrank F ↥(T ⊔ E) = t + 1 := by
      have hm := finrank_sup_add_finrank_inf_eq T E
      rw [(hTFR_disj.mono_right hEFR).eq_bot, finrank_bot, add_zero, hTdim, hEdim] at hm; exact hm
    have hTEB_sup : (T ⊔ E) ⊔ B = F₀ := by
      refine eq_of_le_of_finrank_eq (sup_le (sup_le hTF₀ (hEFR.trans inf_le_left)) hBF₀) ?_
      have hm := finrank_sup_add_finrank_inf_eq (T ⊔ E) B
      rw [hTE_disj_B.eq_bot, finrank_bot, add_zero, hTE_dim, hBdim] at hm; rw [hm, hF₀dim]; omega
    exact ⟨hBF₀, hTB, hBdim, E, hEℒ, hTE_disj_B, hTEB_sup⟩
  have hAF₀_eq : ∀ B ∈ ℬ, ∀ A ∈ 𝒜 B, A ⊓ F₀ = B := by
    intro B hB A hA; obtain ⟨hBF₀, -, hBdim, -⟩ := hB_props B hB
    rcases Finset.mem_sdiff.mp hA with ⟨hAc, hAnot⟩
    rcases mem_containingSubspaces_iff.mp hAc with ⟨hBA, hAdim⟩
    have hnot_le : ¬ A ≤ F₀ := fun hle ↦ hAnot (mem_grassmannianLe_iff.mpr ⟨hle, hAdim⟩)
    have hle_inf : B ≤ A ⊓ F₀ := le_inf hBA hBF₀
    have hlt : Module.finrank F ↥(A ⊓ F₀) < t := by
      by_contra! hge
      have hle_t : Module.finrank F ↥(A ⊓ F₀) ≤ t := hAdim ▸ finrank_mono inf_le_left
      have hEqA : A ⊓ F₀ = A := eq_of_le_of_finrank_eq inf_le_left (by omega)
      exact hnot_le (hEqA ▸ inf_le_right)
    have hge_B : t - 1 ≤ Module.finrank F ↥(A ⊓ F₀) := hBdim ▸ finrank_mono hle_inf
    exact (eq_of_le_of_finrank_eq hle_inf (by omega)).symm
  have h𝒜_sub : ℬ.biUnion 𝒜 ⊆ auxSubspaces ℱ t F₀ T := by
    intro A hA; rcases Finset.mem_biUnion.mp hA with ⟨B, hB, hAB⟩
    obtain ⟨-, hTB, hBdim, E, hEℒ, hTEB_disj, hTEB_sup⟩ := hB_props B hB
    have hAF₀ : A ⊓ F₀ = B := hAF₀_eq B hB A hAB
    have hAdim : Module.finrank F A = t :=
      (mem_containingSubspaces_iff.mp (Finset.mem_sdiff.mp hAB).1).2
    have hAT_disj : Disjoint A T := by
      rw [disjoint_iff, ← inf_eq_right.mpr hTF₀, ← inf_assoc, hAF₀]; exact hTB.symm.eq_bot
    rcases mem_grassmannianLe_iff.mp (hℒ_sub hEℒ) with ⟨hEFR, hEdim⟩
    have hEcard : 1 < (containingSubfamily ℱ (T ⊔ E)).card := by
      simp only [ℒ, Set.Finite.mem_toFinset, Finset.mem_coe, Set.mem_ofPred_eq] at hEℒ; exact hEℒ.2
    have hTE_dim : Module.finrank F ↥(T ⊔ E) = t + 1 := by
      have hm := finrank_sup_add_finrank_inf_eq T E
      rw [(hTFR_disj.mono_right hEFR).eq_bot, finrank_bot, add_zero, hTdim, hEdim] at hm; exact hm
    exact mem_auxSubspaces_iff.mpr ⟨mem_grassmannian_iff.mpr hAdim, hAT_disj, hAF₀ ▸ hBdim,
      T ⊔ E, mem_grassmannianLe_iff.mpr ⟨sup_le hTF₀ (hEFR.trans inf_le_left), hTE_dim⟩,
      le_sup_left, hEcard, hAF₀.symm ▸ hTEB_disj, hAF₀.symm ▸ hTEB_sup⟩
  have h𝒜_disj : (ℬ : Set (Submodule F V)).PairwiseDisjoint 𝒜 := fun B₁ hB₁ B₂ hB₂ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    exact fun A hA₁ hA₂ ↦ hne ((hAF₀_eq B₁ hB₁ A hA₁).symm.trans (hAF₀_eq B₂ hB₂ A hA₂))
  have h𝒜_card : ∀ B ∈ ℬ, (𝒜 B).card = q ^ (t + 1) * qBinom q (n - 2 * t) 1 := by
    intro B hB; obtain ⟨hBF₀, -, hBdim, -⟩ := hB_props B hB
    let ℐB := ((grassmannianLe F₀ t).finite_toSet.sep (fun A ↦ B ≤ A)).toFinset
    have hℐB_sub : ℐB ⊆ containingSubspaces B t := fun A hA ↦ by
      simp only [ℐB, Set.Finite.mem_toFinset, Finset.mem_coe, mem_grassmannianLe_iff,
        Set.mem_ofPred_eq] at hA
      exact mem_containingSubspaces_iff.mpr ⟨hA.2, hA.1.2⟩
    have hsdiff_eq : 𝒜 B = containingSubspaces B t \ ℐB := by
      ext A; simp only [𝒜, ℐB, Finset.mem_sdiff, mem_containingSubspaces_iff,
        mem_grassmannianLe_iff, Set.Finite.mem_toFinset, Finset.mem_coe, Set.mem_ofPred_eq]; tauto
    have hsum_card : (𝒜 B).card + ℐB.card = (containingSubspaces B t).card := by
      rw [hsdiff_eq, ← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hℐB_sub]
    have hc_all := card_containingSubspaces (F := F) (V := V) (U := B) (k := t) (by omega)
    have hc_in : ℐB.card = qBinom q (t + 1) 1 := by
      have h := card_filter_le_grassmannianLe (k := t) hBF₀ (by omega)
      rwa [hF₀dim, hBdim, show 2 * t - (t - 1) = t + 1 by omega,
        show t - (t - 1) = 1 by omega] at h
    rw [hBdim, show t - (t - 1) = 1 by omega] at hc_all
    rw [hc_in, hc_all, show Module.finrank F V - (t - 1) = (t + 1) + (n - 2 * t) by omega,
      qBinom_add_one_right (Nat.card F) (t + 1) (n - 2 * t)] at hsum_card
    dsimp only [q, n] at hsum_card ⊢; omega
  have htotal : (ℬ.biUnion 𝒜).card = q ^ (t ^ 2 + 1) * qBinom q (n - 2 * t) 1 * ℒ.card := by
    rw [Finset.card_biUnion h𝒜_disj, Finset.sum_congr rfl h𝒜_card, Finset.sum_const,
      smul_eq_mul, hℬ_card]
    have hexp : (t - 1) * t + (t + 1) = t ^ 2 + 1 := by zify [show 1 ≤ t by omega]; ring
    rw [show ℒ.card * q ^ ((t - 1) * t) * (q ^ (t + 1) * qBinom q (n - 2 * t) 1) =
      (q ^ ((t - 1) * t) * q ^ (t + 1)) * qBinom q (n - 2 * t) 1 * ℒ.card by ring,
      ← pow_add, hexp]
  exact htotal ▸ Finset.card_le_card h𝒜_sub

/-- Lower bound on $\sum_{F_0 \in \mathcal{F}_T} |\mathcal{A}(F_0, T)|$ for every $(2t)$-uniform
family $\mathcal{F}$ (without requiring cover-freeness). -/
theorem le_sum_card_auxSubspaces {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 2 ≤ t) (hn : 2 * t ≤ Module.finrank F V) (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t))
    {T : Submodule F V} (hT : T ∈ grassmannian F V t) :
    (Nat.card F : ℝ) ^ (t ^ 2 + 1) * (qBinom (Nat.card F) (Module.finrank F V - 2 * t) 1 : ℝ) *
      ((qBinom (Nat.card F) t 1 : ℝ) * ((containingSubfamily ℱ T).card : ℝ) -
        (qBinom (Nat.card F) (Module.finrank F V - t) 1 : ℝ)) ≤
      ∑ F₀ ∈ containingSubfamily ℱ T, ((auxSubspaces ℱ t F₀ T).card : ℝ) := by
  classical
  let q := Nat.card F
  let n := Module.finrank F V
  obtain ⟨ψc, hbij_c, hcompl_c⟩ := exists_bijective_isCompl_grassmannian (F := F) (V := V)
    (k := t) (by omega)
  let R := ψc T
  have hTR : IsCompl T R := hcompl_c T hT
  have hRdim : Module.finrank F R = n - t := mem_grassmannian_iff.mp (hbij_c.mapsTo hT)
  let ℒ : Submodule F V → Finset (Submodule F V) := fun F₀ ↦
    ((grassmannianLe (F₀ ⊓ R) 1).finite_toSet.sep
      (fun E ↦ 1 < (containingSubfamily ℱ (T ⊔ E)).card)).toFinset
  have hswap : ∀ f : Submodule F V → Submodule F V → ℕ,
      ∑ F₀ ∈ containingSubfamily ℱ T, ∑ E ∈ grassmannianLe (F₀ ⊓ R) 1, f F₀ E =
        ∑ E ∈ grassmannianLe R 1, ∑ F₀ ∈ containingSubfamily ℱ (T ⊔ E), f F₀ E := fun f ↦ by
    have hL : ∀ F₀ ∈ containingSubfamily ℱ T, ∑ E ∈ grassmannianLe (F₀ ⊓ R) 1, f F₀ E =
        ∑ E ∈ grassmannianLe R 1, if E ≤ F₀ then f F₀ E else 0 := fun F₀ _ ↦ by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext; simp [le_inf_iff]; tauto) fun _ _ ↦ rfl
    have hR : ∀ E ∈ grassmannianLe R 1, ∑ F₀ ∈ containingSubfamily ℱ (T ⊔ E), f F₀ E =
        ∑ F₀ ∈ containingSubfamily ℱ T, if E ≤ F₀ then f F₀ E else 0 := fun E _ ↦ by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext; simp [sup_le_iff]; tauto) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hL, Finset.sum_comm, Finset.sum_congr rfl hR]
  have heq9 : ∑ E ∈ grassmannianLe R 1, (containingSubfamily ℱ (T ⊔ E)).card =
      qBinom q t 1 * (containingSubfamily ℱ T).card := by
    have h := (hswap (fun _ _ ↦ 1)).symm
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h; rw [h]
    have hFR_card : ∀ F₀ ∈ containingSubfamily ℱ T,
        (grassmannianLe (F₀ ⊓ R) 1).card = qBinom q t 1 := fun F₀ hF₀ ↦ by
      rcases mem_containingSubfamily_iff.mp hF₀ with ⟨hF₀ℱ, hTF₀⟩
      have hTg := mem_grassmannianLe_iff.mpr ⟨hTF₀, mem_grassmannian_iff.mp hT⟩
      rw [card_grassmannianLe, (finrank_inf_eq_of_isCompl (hℱ_unif hF₀ℱ) hTg hTR).2.2]
    rw [Finset.sum_congr rfl hFR_card, Finset.sum_const, smul_eq_mul, mul_comm]
  have heq7 : ∑ F₀ ∈ containingSubfamily ℱ T, (ℒ F₀).card =
      ∑ E ∈ grassmannianLe R 1, if 1 < (containingSubfamily ℱ (T ⊔ E)).card then
        (containingSubfamily ℱ (T ⊔ E)).card else 0 := by
    have hℒ_eq : ∀ F₀ ∈ containingSubfamily ℱ T, (ℒ F₀).card = ∑ E ∈ grassmannianLe (F₀ ⊓ R) 1,
        if 1 < (containingSubfamily ℱ (T ⊔ E)).card then 1 else 0 := fun F₀ _ ↦ by
      rw [← Finset.card_filter]; exact congrArg Finset.card (by ext E; simp [ℒ])
    rw [Finset.sum_congr rfl hℒ_eq,
      hswap (fun _ E ↦ if 1 < (containingSubfamily ℱ (T ⊔ E)).card then 1 else 0)]
    exact Finset.sum_congr rfl fun E _ ↦ by split_ifs <;> simp
  have hnat_ineq : qBinom q t 1 * (containingSubfamily ℱ T).card ≤
      (∑ F₀ ∈ containingSubfamily ℱ T, (ℒ F₀).card) + qBinom q (n - t) 1 := by
    have hc1 : qBinom q (n - t) 1 = ∑ _E ∈ grassmannianLe R 1, 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, card_grassmannianLe, hRdim]
    rw [← heq9, heq7, hc1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun E _ ↦ ?_
    set c := (containingSubfamily ℱ (T ⊔ E)).card
    change c ≤ (if 1 < c then c else 0) + 1; split_ifs <;> omega
  have hreal_sub :
      (qBinom q t 1 : ℝ) * ((containingSubfamily ℱ T).card : ℝ) - (qBinom q (n - t) 1 : ℝ) ≤
        ∑ F₀ ∈ containingSubfamily ℱ T, ((ℒ F₀).card : ℝ) := by
    rw [← qBinom_natCast, ← qBinom_natCast]
    have hcast : ((qBinom q t 1 : ℕ) : ℝ) * ((containingSubfamily ℱ T).card : ℝ) ≤
        (∑ F₀ ∈ containingSubfamily ℱ T, ((ℒ F₀).card : ℝ)) + ((qBinom q (n - t) 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat_ineq
    linarith
  have hfac_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ (t ^ 2 + 1) * (qBinom q (n - 2 * t) 1 : ℝ) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg q) _) (qBinom_nonneg (Nat.cast_nonneg q) _ _)
  refine (mul_le_mul_of_nonneg_left hreal_sub hfac_nonneg).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun F₀ hF₀ ↦ ?_
  rw [← qBinom_natCast]; exact_mod_cast card_auxSubspaces_ge_of_isCompl ht hn hℱ_unif hT hTR hF₀


end VectorSpace

/-! ### 5. Concrete Regime Witnesses -/

/-- Concrete evaluation of `auxDegreeBound` in the $n \ge 3t - 1$ regime ($q = 2, n = 5, t = 2$):
`auxDegreeBound 2 5 2 = 3`. -/
theorem auxDegreeBound_two_five_two : auxDegreeBound 2 5 2 = 3 := by
  rw [auxDegreeBound_eq_of_ge (by decide) (by decide), ← qBinom_natCast (R := ℝ) 2 2 1]
  have h : qBinom (2 : ℕ) 2 1 = 3 := by decide
  rw [h]; norm_num

/-- Concrete evaluation of `auxDegreeBound` in the $2t \le n < 3t - 1$ regime
($q = 2, n = 4, t = 2$): `auxDegreeBound 2 4 2 = 2`. -/
theorem auxDegreeBound_two_four_two : auxDegreeBound 2 4 2 = 2 := by
  rw [auxDegreeBound_eq_of_lt (by decide) (by decide)]
  have h : (2 : ℕ) ^ (3 * 2 - 4 - 1) * qBinom 2 (4 - 2 * 2 + 1) 1 = 2 := by decide
  rw [h]; norm_num


end Papers.arxiv_2407_20614
