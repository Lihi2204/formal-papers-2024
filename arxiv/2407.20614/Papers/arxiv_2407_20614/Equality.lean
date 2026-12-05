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

public import Papers.arxiv_2407_20614.DegreeBounds
public import Papers.arxiv_2407_20614.FiberShadow

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.FiniteDimensional.HsiehMiddle

/-!
# Shadow Lower Bound on $\Omega$, Line-Fiber Rigidity, and Even-Rank Extremal Equality

This module completes Subsection 3.2 (`lines 460–466` and `1035–1221`) of *On cover-free families
of finite vector spaces* (`arXiv:2407.20614`), characterizing equality in the $(2t)$-uniform
cover-free upper bound:

- **Intersecting equality and middle-dimension classification of $N_t(F_0)$**: biconditional
  equality in $|M_t(F_0)| \ge q^t \binom{2t - 1}{t}_q$ and pullback to the middle-dimension Hsieh
  theorem showing $N_t(F_0)$ is either a line star in $F_0$ or $\left[Y \atop t\right]$ for a
  hyperplane $Y \in \left[F_0 \atop 2t - 1\right]$.
- **Lower-shadow bound on $\Delta(\Omega)$ and star rigidity**: computing $|\Delta(M_t(F_0))|$ in
  both cases and double counting incidences yields $|\Delta(\Omega)| \ge q^{t - 1}
  \binom{n - 1}{t - 1}_q$, with equality forcing every $N_t(F_0)$ to be a line star.
- **Exact shadow count, line-fiber partition, and shadow disjointness**: upward $\Gamma$-degree
  rigidity forces $|\Delta(\Omega)| = q^{t - 1} \binom{n - 1}{t - 1}_q$; partitioning by unique
  star centers (`starCenterSubfamily`, `activeStarLines`,
  `omegaByLine`, `gammaByLine`), proving pairwise disjointness of
  $\Delta(\Omega_t(E))$ for $t \ge 2$ via a hyperplane-shift inside $P \sqcup E = P \sqcup E'$, and
  applying the fiber-shadow bound forces a single common line across $\mathcal{F}$.
- **Direct-sum $q$-Steiner equality characterization**: for $t \ge 1$ and $\dim_F V \ge 2t + 1$, a
  $(2t)$-uniform cover-free family $\mathcal{F}$ attains the upper bound if and only if
  $\mathcal{F} = \{E \sqcup S : S \in \mathcal{S}\}$ for a line $E$, a complement $W$, and an
  $S_q(t, 2t - 1, \dim_F V - 1)$ $\mathcal{S}$ on $W$.

## Main declarations

- `card_privateSubspaces_eq_iff_isIntersectingFamily_and_card_eq`,
  `nonPrivateSubspaces_star_or_hyperplane_of_card_eq`
- `privateSubspaces_eq_disjointSubspaces_of_nonPrivate_star`,
  `subspaceLowerShadow_privateSubspaces_of_nonPrivate_star`,
  `subspaceLowerShadow_privateSubspaces_of_nonPrivate_hyperplane`,
  `pow_mul_qBinom_le_card_subspaceLowerShadow_omega`,
  `exists_star_nonPrivateSubspaces_of_card_subspaceLowerShadow_omega_eq`
- `card_subspaceLowerShadow_omega_eq`,
  `exists_star_nonPrivateSubspaces_of_even_extremal`,
  `starCenterSubfamily`, `activeStarLines`, `omegaByLine`,
  `gammaByLine`, `eq_of_mem_starCenterSubfamily_of_nonPrivate_star`,
  `pairwiseDisjoint_starCenterSubfamily`, `pairwiseDisjoint_omegaByLine`,
  `disjoint_subspaceLowerShadow_omegaByLine`, `card_activeStarLines_eq_one`
- `exists_common_line_of_even_extremal`,
  `isQSteinerSystemOn_image_inf_of_even_extremal`,
  `exists_isQSteinerSystemOn_of_even_extremal`,
  `card_mul_qBinom_eq_iff_exists_isQSteinerSystemOn_image`,
  `card_cast_real_eq_div_iff_exists_isQSteinerSystemOn_image`,
  `card_mul_qBinom_eq_iff_exists_isQSteinerSystemOn`,
  `card_cast_real_eq_div_iff_exists_isQSteinerSystemOn`,
  `even_extremal_iff_exists_isQSteinerSystemOn_image`,
  `exists_activeStarLines_and_omegaByLine_fin_three_zmod_two`

## Source correspondence

- `main.tex`: Lemma 3.2 (`\label{s}`, `lines 460–466` and
  `1050–1058`), Lemma 3.12 (`\label{cc}`, `lines 1035–1114`, `\eqref{eq33}`, `\eqref{ea}`,
  `\eqref{43}`), proof of Theorem 1.2(i) equality (`\label{vsc}`, `lines 139–144` and `1122–1220`,
  `\eqref{eq34}`, `\eqref{ee}`, `\eqref{e203}`, `\eqref{e100}`, `\eqref{e1000}`, `\eqref{eq50}`,
  `\eqref{a1}`, `\eqref{a2}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_20614
open Submodule Real

private lemma two_le_card_ring (F : Type*) [DivisionRing F] [Finite F] : 2 ≤ Nat.card F := by
  have : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card

private lemma three_le_qBinom_one_right {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    3 ≤ qBinom q m 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [qBinom_one_right, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one]; omega

private lemma disjoint_iff_not_le_of_finrank_eq_one {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {E H : Submodule F V}
    (hEdim : Module.finrank F E = 1) : Disjoint E H ↔ ¬ E ≤ H := by
  refine ⟨fun hdisj hEH ↦ ?_, fun hnot ↦ ?_⟩
  · have hbot : E = ⊥ := eq_bot_iff.mpr ((le_inf le_rfl hEH).trans hdisj.eq_bot.le)
    rw [hbot, finrank_bot] at hEdim; omega
  · rw [disjoint_iff_inf_le]; by_contra hne
    have hpos : 0 < Module.finrank F ↥(E ⊓ H) :=
      Nat.pos_of_ne_zero fun h0 ↦ hne (finrank_eq_zero.mp h0).le
    have hle1 : Module.finrank F ↥(E ⊓ H) ≤ 1 := hEdim ▸ finrank_mono inf_le_left
    have heqE : E ⊓ H = E := eq_of_le_of_finrank_eq inf_le_left (by omega)
    exact hnot (heqE ▸ inf_le_right)

private lemma disjoint_of_finrank_eq_one_of_ne {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {E₁ E₂ : Submodule F V}
    (h₁ : Module.finrank F E₁ = 1) (h₂ : Module.finrank F E₂ = 1) (hne : E₁ ≠ E₂) :
    Disjoint E₁ E₂ :=
  (disjoint_iff_not_le_of_finrank_eq_one h₁).mpr fun hle ↦
    hne (eq_of_le_of_finrank_eq hle (h₁.trans h₂.symm))

section VectorSpace

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

private lemma exists_compl_grassmannianLe {W A : Submodule F V} {k : ℕ}
    (hA : A ∈ grassmannianLe W k) :
    ∃ C ≤ W, Module.finrank F C = Module.finrank F W - k ∧ Disjoint A C ∧ A ⊔ C = W := by
  have hk : k ≤ Module.finrank F W :=
    (mem_grassmannianLe_iff.mp hA).2 ▸ finrank_mono (mem_grassmannianLe_iff.mp hA).1
  obtain ⟨ψ, hbij, hcompl⟩ := exists_bijective_isCompl_grassmannianLe (W := W) (k := k) hk
  rcases mem_grassmannianLe_iff.mp (hbij.mapsTo hA) with ⟨hCW, hCdim⟩
  obtain ⟨hbot, hsup⟩ := hcompl A hA
  exact ⟨ψ A, hCW, hCdim, disjoint_iff_inf_le.mpr hbot.le, hsup⟩

private lemma card_subspaceLowerShadow_omega_one {ℱ : Finset (Submodule F V)}
    (hn : 2 * 1 + 1 ≤ Module.finrank F V) (hℱ_unif : ℱ ⊆ grassmannian F V (2 * 1))
    (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * 1 - 1) 1 =
      qBinom (Nat.card F) (Module.finrank F V - 1) 1) :
    (subspaceLowerShadow 1 (omegaSubspaces ℱ 1)).card = 1 := by
  have hq2 := two_le_card_ring F
  have hω_pos : 0 < (omegaSubspaces ℱ 1).card := by
    rw [card_omegaSubspaces_eq le_rfl hn hℱ_unif hℱ hEq]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.qBinom_pos _ (by omega))
  rw [subspaceLowerShadow_one_of_nonempty (Finset.card_pos.mp hω_pos), Finset.card_singleton]

/-! ### 1. Intersecting Equality and Middle-Dimension Structure of $N_t(F_0)$ -/

/-- For $t \ge 1$, a $(2t)$-uniform cover-free family $\mathcal{F}$, and $F_0 \in \mathcal{F}$,
$|M_t(F_0)| = |F|^t \binom{2t - 1}{t}_{|F|}$ holds if and only if $N_t(F_0)$ is intersecting of
cardinality $\binom{2t - 1}{t - 1}_{|F|}$. -/
theorem card_privateSubspaces_eq_iff_isIntersectingFamily_and_card_eq
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t))
    (hℱ : IsSubspaceCoverFree ℱ) {F₀ : Submodule F V} (hF₀ : F₀ ∈ ℱ) :
    (privateSubspaces ℱ t F₀).card = (Nat.card F) ^ t * qBinom (Nat.card F) (2 * t - 1) t ↔
      IsIntersectingFamily (nonPrivateSubspaces ℱ t F₀ : Set (Submodule F V)) ∧
        (nonPrivateSubspaces ℱ t F₀).card = qBinom (Nat.card F) (2 * t - 1) (t - 1) :=
  ⟨fun hcard ↦ ⟨isIntersectingFamily_nonPrivateSubspaces hℱ_unif hℱ hF₀,
      (card_privateSubspaces_eq_iff_card_nonPrivateSubspaces_eq ht hℱ_unif hF₀).mp hcard⟩,
    fun h ↦ (card_privateSubspaces_eq_iff_card_nonPrivateSubspaces_eq ht hℱ_unif hF₀).mpr h.2⟩

/-- Middle-dimension structure of $N_t(F_0)$: for $t \ge 1$ and $F_0 \in \mathrm{grassmannian}\ F\
V\ (2t)$, if `nonPrivateSubspaces ℱ t F₀` is intersecting of cardinality
$\binom{2t - 1}{t - 1}_{|F|}$, then it is either a line star inside $F_0$ or
`grassmannianLe Y t` for a hyperplane $Y \in \mathrm{grassmannianLe}\ F_0\ (2t - 1)$. -/
theorem nonPrivateSubspaces_star_or_hyperplane_of_card_eq
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) {F₀ : Submodule F V}
    (hF₀ : F₀ ∈ grassmannian F V (2 * t))
    (hint : IsIntersectingFamily (nonPrivateSubspaces ℱ t F₀ : Set (Submodule F V)))
    (hcard : (nonPrivateSubspaces ℱ t F₀).card = qBinom (Nat.card F) (2 * t - 1) (t - 1)) :
    (∃ E ∈ grassmannianLe F₀ 1,
      ∀ H, H ∈ nonPrivateSubspaces ℱ t F₀ ↔ H ∈ grassmannianLe F₀ t ∧ E ≤ H) ∨
    (∃ Y ∈ grassmannianLe F₀ (2 * t - 1),
      ∀ H, H ∈ nonPrivateSubspaces ℱ t F₀ ↔ H ∈ grassmannianLe Y t) := by
  have hF₀dim : Module.finrank F F₀ = 2 * t := mem_grassmannian_iff.mp hF₀
  have hmap_eq : ∀ {H : Submodule F V}, H ≤ F₀ → (H.comap F₀.subtype).map F₀.subtype = H :=
    fun hHF₀ ↦ by rw [map_comap_eq, range_subtype, inf_eq_right.mpr hHF₀]
  let 𝒩₀ : Finset (Submodule F F₀) := ((grassmannian F F₀ t).finite_toSet.sep
    (fun U ↦ U.map F₀.subtype ∈ nonPrivateSubspaces ℱ t F₀)).toFinset
  have hmem₀ : ∀ {U : Submodule F F₀}, U ∈ 𝒩₀ ↔ U.map F₀.subtype ∈ nonPrivateSubspaces ℱ t F₀ := by
    intro U
    simp only [𝒩₀, Set.Finite.mem_toFinset, Finset.mem_coe, Set.mem_ofPred_eq, mem_grassmannian_iff]
    exact ⟨And.right, fun hU ↦ ⟨(finrank_map_subtype_eq F₀ U).symm.trans
      (mem_grassmannianLe_iff.mp (mem_nonPrivateSubspaces_iff.mp hU).1).2, hU⟩⟩
  have hsz₀ : ∀ ⦃U⦄, U ∈ 𝒩₀ → Module.finrank F U = t := fun U hU ↦
    (finrank_map_subtype_eq F₀ U).symm.trans
      (mem_grassmannianLe_iff.mp (mem_nonPrivateSubspaces_iff.mp (hmem₀.mp hU)).1).2
  have hint₀ : IsIntersectingFamily (𝒩₀ : Set (Submodule F F₀)) := by
    rw [isIntersectingFamily_iff]; intro U₁ h₁ U₂ h₂ hbot
    apply isIntersectingFamily_iff.mp hint (hmem₀.mp h₁) (hmem₀.mp h₂)
    rw [← map_inf F₀.subtype F₀.injective_subtype, hbot, Submodule.map_bot]
  have hcard₀ : 𝒩₀.card = qBinom (Nat.card F) (2 * t - 1) (t - 1) := by
    rw [← hcard]
    refine Finset.card_bij (fun U _ ↦ U.map F₀.subtype) (fun _ hU ↦ hmem₀.mp hU)
      (fun U₁ _ U₂ _ hEq ↦ by rw [← comap_map_eq_of_injective F₀.injective_subtype U₁, hEq,
        comap_map_eq_of_injective F₀.injective_subtype U₂]) (fun H hH ↦ ?_)
    have hmap := hmap_eq (mem_grassmannianLe_iff.mp (mem_nonPrivateSubspaces_iff.mp hH).1).1
    exact ⟨H.comap F₀.subtype, hmem₀.mpr (hmap.symm ▸ hH), hmap⟩
  rcases (card_eq_qBinom_middle_iff ht hF₀dim hsz₀ hint₀).mp hcard₀ with
    ⟨L, hLdim, hLiff⟩ | ⟨Y₀, hY₀dim, hY₀iff⟩
  · left; refine ⟨L.map F₀.subtype, mem_grassmannianLe_iff.mpr
      ⟨map_subtype_le F₀ L, (finrank_map_subtype_eq F₀ L).trans hLdim⟩, fun H ↦ ⟨fun hH ↦ ?_, ?_⟩⟩
    · have hHg := (mem_nonPrivateSubspaces_iff.mp hH).1
      have hmap := hmap_eq (mem_grassmannianLe_iff.mp hHg).1
      exact ⟨hHg, hmap ▸ map_mono ((hLiff _).mp (hmem₀.mpr (hmap.symm ▸ hH))).1⟩
    · rintro ⟨hHg, hLH⟩; rcases mem_grassmannianLe_iff.mp hHg with ⟨hHF₀, hHdim⟩
      have hmap := hmap_eq hHF₀
      have hLU : L ≤ H.comap F₀.subtype := by
        simpa [comap_map_eq_of_injective F₀.injective_subtype L] using
          comap_mono (f := F₀.subtype) hLH
      exact hmap ▸ hmem₀.mp ((hLiff _).mpr ⟨hLU, by rw [← finrank_map_subtype_eq F₀, hmap, hHdim]⟩)
  · right; refine ⟨Y₀.map F₀.subtype, mem_grassmannianLe_iff.mpr
      ⟨map_subtype_le F₀ Y₀, (finrank_map_subtype_eq F₀ Y₀).trans hY₀dim⟩,
      fun H ↦ ⟨fun hH ↦ ?_, ?_⟩⟩
    · rcases mem_grassmannianLe_iff.mp (mem_nonPrivateSubspaces_iff.mp hH).1 with ⟨hHF₀, hHdim⟩
      have hmap := hmap_eq hHF₀
      exact mem_grassmannianLe_iff.mpr
        ⟨hmap ▸ map_mono ((hY₀iff _).mp (hmem₀.mpr (hmap.symm ▸ hH))).1, hHdim⟩
    · intro hHY; rcases mem_grassmannianLe_iff.mp hHY with ⟨hH_le_Y, hHdim⟩
      have hmap := hmap_eq (hH_le_Y.trans (map_subtype_le F₀ Y₀))
      have hUY₀ : H.comap F₀.subtype ≤ Y₀ := by
        simpa [comap_map_eq_of_injective F₀.injective_subtype Y₀] using
          comap_mono (f := F₀.subtype) hH_le_Y
      exact hmap ▸ hmem₀.mp
        ((hY₀iff _).mpr ⟨hUY₀, by rw [← finrank_map_subtype_eq F₀, hmap, hHdim]⟩)

/-! ### 2. Lower Shadow of $\Omega$ and Star Rigidity of $N_t(F_0)$ -/

/-- When $N_t(F_0)$ is the full star of $t$-subspaces of $F_0$ containing a line
$E \in \mathrm{grassmannianLe}\ F_0\ 1$, $M_t(F_0) = \mathrm{disjointSubspaces}\ F_0\ E\ t$. -/
theorem privateSubspaces_eq_disjointSubspaces_of_nonPrivate_star
    {ℱ : Finset (Submodule F V)} {t : ℕ} {F₀ E : Submodule F V} (hE : E ∈ grassmannianLe F₀ 1)
    (hstar : ∀ H, H ∈ nonPrivateSubspaces ℱ t F₀ ↔ H ∈ grassmannianLe F₀ t ∧ E ≤ H) :
    privateSubspaces ℱ t F₀ = disjointSubspaces F₀ E t := by
  ext H
  rw [mem_privateSubspaces_iff, mem_disjointSubspaces_iff,
    disjoint_iff_not_le_of_finrank_eq_one (mem_grassmannianLe_iff.mp hE).2]
  refine ⟨fun ⟨hHg, hpriv⟩ ↦ ⟨(mem_grassmannianLe_iff.mp hHg).1,
    fun hEH ↦ (mem_nonPrivateSubspaces_iff.mp ((hstar H).mpr ⟨hHg, hEH⟩)).2 hpriv,
    (mem_grassmannianLe_iff.mp hHg).2⟩, fun ⟨hHF₀, hnotEH, hHdim⟩ ↦ ?_⟩
  have hHg : H ∈ grassmannianLe F₀ t := mem_grassmannianLe_iff.mpr ⟨hHF₀, hHdim⟩
  refine ⟨hHg, ?_⟩; by_contra hnotpriv
  exact hnotEH ((hstar H).mp (mem_nonPrivateSubspaces_iff.mpr ⟨hHg, hnotpriv⟩)).2

/-- Lower shadow of $M_t(F_0)$ in the line-star case: $\Delta(M_t(F_0)) =
\mathrm{disjointSubspaces}\ F_0\ E\ (t - 1)$. -/
theorem subspaceLowerShadow_privateSubspaces_of_nonPrivate_star
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) {F₀ E : Submodule F V}
    (hF₀ : F₀ ∈ grassmannian F V (2 * t)) (hE : E ∈ grassmannianLe F₀ 1)
    (hstar : ∀ H, H ∈ nonPrivateSubspaces ℱ t F₀ ↔ H ∈ grassmannianLe F₀ t ∧ E ≤ H) :
    subspaceLowerShadow t (privateSubspaces ℱ t F₀) = disjointSubspaces F₀ E (t - 1) := by
  have hF₀dim : Module.finrank F F₀ = 2 * t := mem_grassmannian_iff.mp hF₀
  obtain ⟨G, -, hGdim, hEG_disj, hEG_sup⟩ := exists_compl_grassmannianLe hE
  have hGE_sup : G ⊔ E = F₀ := by rw [sup_comm, hEG_sup]
  rw [privateSubspaces_eq_disjointSubspaces_of_nonPrivate_star hE hstar, ← hGE_sup,
    subspaceLowerShadow_disjointSubspaces_sup_of_le ht (by omega) hEG_disj]

/-- Lower shadow of $M_t(F_0)$ in the hyperplane co-star case ($t \ge 2$):
$\Delta(M_t(F_0)) = \mathrm{grassmannianLe}\ F_0\ (t - 1)$. -/
theorem subspaceLowerShadow_privateSubspaces_of_nonPrivate_hyperplane
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 2 ≤ t) {F₀ Y : Submodule F V}
    (hF₀ : F₀ ∈ grassmannian F V (2 * t)) (hY : Y ∈ grassmannianLe F₀ (2 * t - 1))
    (hhyp : ∀ H, H ∈ nonPrivateSubspaces ℱ t F₀ ↔ H ∈ grassmannianLe Y t) :
    subspaceLowerShadow t (privateSubspaces ℱ t F₀) = grassmannianLe F₀ (t - 1) := by
  have hF₀dim : Module.finrank F F₀ = 2 * t := mem_grassmannian_iff.mp hF₀
  have hYdim : Module.finrank F Y = 2 * t - 1 := (mem_grassmannianLe_iff.mp hY).2
  have hpriv_iff : ∀ {H : Submodule F V},
      H ∈ privateSubspaces ℱ t F₀ ↔ H ∈ grassmannianLe F₀ t ∧ ¬ H ≤ Y := fun {H} ↦ by
    rw [mem_privateSubspaces_iff]
    refine ⟨fun ⟨hHg, hpriv⟩ ↦ ⟨hHg, fun hHY ↦ (mem_nonPrivateSubspaces_iff.mp ((hhyp H).mpr
      (mem_grassmannianLe_iff.mpr ⟨hHY, (mem_grassmannianLe_iff.mp hHg).2⟩))).2 hpriv⟩,
      fun ⟨hHg, hnotHY⟩ ↦ ⟨hHg, ?_⟩⟩
    by_contra hnotpriv
    exact hnotHY (mem_grassmannianLe_iff.mp
      ((hhyp H).mp (mem_nonPrivateSubspaces_iff.mpr ⟨hHg, hnotpriv⟩))).1
  obtain ⟨v, hvF₀, hvY⟩ :=
    IsConcreteLE.not_le_iff_exists.mp (fun hle : F₀ ≤ Y ↦ by have := finrank_mono hle; omega)
  ext G; rw [mem_subspaceLowerShadow_iff, mem_grassmannianLe_iff]
  refine ⟨?_, fun ⟨hGF₀, hGdim⟩ ↦ ⟨by omega, hGdim, ?_⟩⟩
  · rintro ⟨-, hGdim, H, hHp, hGH⟩
    exact ⟨hGH.trans (mem_grassmannianLe_iff.mp (hpriv_iff.mp hHp).1).1, hGdim⟩
  · by_cases hvG : v ∈ G
    · obtain ⟨w, hwF₀, hwG⟩ :=
        IsConcreteLE.not_le_iff_exists.mp (fun hle : F₀ ≤ G ↦ by have := finrank_mono hle; omega)
      refine ⟨G ⊔ (F ∙ w), hpriv_iff.mpr ⟨mem_grassmannianLe_iff.mpr
        ⟨sup_le hGF₀ (span_le.mpr (Set.singleton_subset_iff.mpr hwF₀)), ?_⟩,
        fun hle ↦ hvY (hle (mem_sup_left hvG))⟩, le_sup_left⟩
      rw [finrank_sup_span_singleton hwG, hGdim]; omega
    · refine ⟨G ⊔ (F ∙ v), hpriv_iff.mpr ⟨mem_grassmannianLe_iff.mpr
        ⟨sup_le hGF₀ (span_le.mpr (Set.singleton_subset_iff.mpr hvF₀)), ?_⟩,
        fun hle ↦ hvY (hle (mem_sup_right (mem_span_singleton_self v)))⟩, le_sup_left⟩
      rw [finrank_sup_span_singleton hvG, hGdim]; omega

private lemma local_lowerShadow_privateSubspaces_ge_and_star_iff
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 2 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) {F₀ : Submodule F V} (hF₀ : F₀ ∈ ℱ) :
    (Nat.card F) ^ (t - 1) * qBinom (Nat.card F) (2 * t - 1) (t - 1) ≤
      (subspaceLowerShadow t (privateSubspaces ℱ t F₀)).card ∧
    ((subspaceLowerShadow t (privateSubspaces ℱ t F₀)).card =
        (Nat.card F) ^ (t - 1) * qBinom (Nat.card F) (2 * t - 1) (t - 1) →
      ∃ E ∈ grassmannianLe F₀ 1,
        ∀ H, H ∈ nonPrivateSubspaces ℱ t F₀ ↔ H ∈ grassmannianLe F₀ t ∧ E ≤ H) := by
  have hF₀g := hℱ_unif hF₀
  have hint := isIntersectingFamily_nonPrivateSubspaces hℱ_unif hℱ hF₀
  have hNcard := card_nonPrivateSubspaces_eq_of_even_extremal (by omega) hn hℱ_unif hℱ hEq hF₀
  rcases nonPrivateSubspaces_star_or_hyperplane_of_card_eq (by omega) hF₀g hint hNcard with
    ⟨E, hE, hstar⟩ | ⟨Y, hY, hhyp⟩
  · rcases mem_grassmannianLe_iff.mp hE with ⟨hEF₀, hEdim⟩
    have hEq_loc : (subspaceLowerShadow t (privateSubspaces ℱ t F₀)).card =
        (Nat.card F) ^ (t - 1) * qBinom (Nat.card F) (2 * t - 1) (t - 1) := by
      rw [subspaceLowerShadow_privateSubspaces_of_nonPrivate_star (by omega) hF₀g hE hstar,
        card_disjointSubspaces hEF₀ (t - 1), mem_grassmannian_iff.mp hF₀g, hEdim, mul_one]
    exact ⟨hEq_loc.symm.le, fun _ ↦ ⟨E, hE, hstar⟩⟩
  · have hrec := qBinom_succ_succ (Nat.card F) (2 * t - 1) (t - 2)
    rw [show 2 * t - 1 + 1 = 2 * t by omega, show t - 2 + 1 = t - 1 by omega] at hrec
    have hpos := Nat.qBinom_pos (Nat.card F) (by omega : t - 2 ≤ 2 * t - 1)
    have hlt : (Nat.card F) ^ (t - 1) * qBinom (Nat.card F) (2 * t - 1) (t - 1) <
        (subspaceLowerShadow t (privateSubspaces ℱ t F₀)).card := by
      rw [subspaceLowerShadow_privateSubspaces_of_nonPrivate_hyperplane ht hF₀g hY hhyp,
        card_grassmannianLe, mem_grassmannian_iff.mp hF₀g, hrec]; omega
    exact ⟨hlt.le, fun hEq_loc ↦ absurd hEq_loc hlt.ne'⟩

private lemma double_count_subspaceLowerShadow_omega_chain
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 2 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) :
    ((Nat.card F) ^ (t - 1) * qBinom (Nat.card F) (Module.finrank F V - 1) (t - 1)) *
        ((Nat.card F) ^ (Module.finrank F V - t) - 1) =
      (∑ _F₀ ∈ ℱ, (Nat.card F) ^ (t - 1) * qBinom (Nat.card F) (2 * t - 1) (t - 1)) *
        ((Nat.card F) ^ t - 1) ∧
    (∑ F₀ ∈ ℱ, (subspaceLowerShadow t (privateSubspaces ℱ t F₀)).card) *
        ((Nat.card F) ^ t - 1) ≤
      (subspaceLowerShadow t (omegaSubspaces ℱ t)).card *
        ((Nat.card F) ^ (Module.finrank F V - t) - 1) := by
  classical
  let q := Nat.card F
  let n := Module.finrank F V
  let ΔΩ := subspaceLowerShadow t (omegaSubspaces ℱ t)
  have hsymm : qBinom q (2 * t - 1) (t - 1) = qBinom q (2 * t - 1) t := by
    have hs := qBinom_symm q (by omega : t ≤ 2 * t - 1)
    rwa [show 2 * t - 1 - t = t - 1 by omega] at hs
  have habs : qBinom q (n - 1) t * (q ^ t - 1) = qBinom q (n - 1) (t - 1) * (q ^ (n - t) - 1) := by
    have h := qBinom_mul_pow_sub_one q (n - 1) (t - 1)
    rwa [show t - 1 + 1 = t by omega, show n - 1 - (t - 1) = n - t by omega] at h
  have hLHS : (q ^ (t - 1) * qBinom q (n - 1) (t - 1)) * (q ^ (n - t) - 1) =
      (∑ _F₀ ∈ ℱ, q ^ (t - 1) * qBinom q (2 * t - 1) (t - 1)) * (q ^ t - 1) := by
    rw [Finset.sum_const, smul_eq_mul, hsymm]
    calc (q ^ (t - 1) * qBinom q (n - 1) (t - 1)) * (q ^ (n - t) - 1)
        = q ^ (t - 1) * (qBinom q (n - 1) t * (q ^ t - 1)) := by rw [mul_assoc, ← habs]
      _ = (ℱ.card * (q ^ (t - 1) * qBinom q (2 * t - 1) t)) * (q ^ t - 1) := by rw [← hEq]; ring
  have hinc : ∑ F₀ ∈ ℱ, (subspaceLowerShadow t (privateSubspaces ℱ t F₀)).card ≤
      ∑ B ∈ ΔΩ, (containingSubfamily ℱ B).card := by
    have hsub : ∀ F₀ ∈ ℱ,
        subspaceLowerShadow t (privateSubspaces ℱ t F₀) ⊆ ΔΩ.filter (fun B ↦ B ≤ F₀) := by
      intro F₀ hF₀ B hB
      rcases mem_subspaceLowerShadow_iff.mp hB with ⟨ht1, hBdim, H, hHp, hBH⟩
      exact Finset.mem_filter.mpr ⟨mem_subspaceLowerShadow_iff.mpr ⟨ht1, hBdim, H,
        mem_omegaSubspaces_iff_exists_privateSubspaces.mpr ⟨F₀, hF₀, hHp⟩, hBH⟩,
        hBH.trans (mem_grassmannianLe_iff.mp (mem_privateSubspaces_iff.mp hHp).1).1⟩
    have hle1 := Finset.sum_le_sum fun F₀ hF₀ ↦ Finset.card_le_card (hsub F₀ hF₀)
    have hL : ∀ F₀ ∈ ℱ, (ΔΩ.filter (fun B ↦ B ≤ F₀)).card = ∑ B ∈ ΔΩ, if B ≤ F₀ then 1 else 0 :=
      fun _ _ ↦ by rw [← Finset.card_filter]
    have hR : ∀ B ∈ ΔΩ, (∑ F₀ ∈ ℱ, if B ≤ F₀ then 1 else 0) = (containingSubfamily ℱ B).card :=
      fun B _ ↦ by rw [← Finset.card_filter]; exact congrArg Finset.card (by ext F₀; simp)
    rwa [Finset.sum_congr rfl hL, Finset.sum_comm, Finset.sum_congr rfl hR] at hle1
  have hdeg : (∑ B ∈ ΔΩ, (containingSubfamily ℱ B).card) * (q ^ t - 1) ≤
      ΔΩ.card * (q ^ (n - t) - 1) := by
    rw [Finset.sum_mul]
    have hle := Finset.sum_le_sum fun B hB ↦
      card_containingSubfamily_mul_le_of_mem_subspaceLowerShadow ht hn hℱ_unif hℱ hEq hB
    rwa [Finset.sum_const, smul_eq_mul] at hle
  exact ⟨hLHS, (Nat.mul_le_mul_right _ hinc).trans hdeg⟩

/-- Lower bound on $|\Delta(\Omega)|$ for an extremal $(2t)$-uniform cover-free family ($t \ge 1$,
$2t + 1 \le \dim_F V$): $|F|^{t - 1} \binom{\dim_F V - 1}{t - 1}_{|F|} \le |\Delta(\Omega)|$. -/
theorem pow_mul_qBinom_le_card_subspaceLowerShadow_omega
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) :
    (Nat.card F) ^ (t - 1) * qBinom (Nat.card F) (Module.finrank F V - 1) (t - 1) ≤
      (subspaceLowerShadow t (omegaSubspaces ℱ t)).card := by
  have hq2 := two_le_card_ring F
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [card_subspaceLowerShadow_omega_one hn hℱ_unif hℱ hEq, Nat.sub_self, pow_zero,
      qBinom_zero_right, mul_one]
  · obtain ⟨hLHS, hRHS⟩ := double_count_subspaceLowerShadow_omega_chain ht2 hn hℱ_unif hℱ hEq
    have hsum_ge := Finset.sum_le_sum fun F₀ hF₀ ↦
      (local_lowerShadow_privateSubspaces_ge_and_star_iff ht2 hn hℱ_unif hℱ hEq hF₀).1
    have hden_pos : 0 < (Nat.card F) ^ (Module.finrank F V - t) - 1 := by
      have : 2 ≤ (Nat.card F) ^ (Module.finrank F V - t) :=
        (by simpa using hq2 : 2 ≤ (Nat.card F) ^ 1).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    exact Nat.le_of_mul_le_mul_right (hLHS.le.trans ((Nat.mul_le_mul_right _ hsum_ge).trans hRHS))
      hden_pos

/-- Star rigidity of $N_t(F_0)$ under equality $|\Delta(\Omega)| = |F|^{t - 1}
\binom{\dim_F V - 1}{t - 1}_{|F|}$ ($t \ge 1$, $2t + 1 \le \dim_F V$). -/
theorem exists_star_nonPrivateSubspaces_of_card_subspaceLowerShadow_omega_eq
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    (hShadEq : (subspaceLowerShadow t (omegaSubspaces ℱ t)).card =
      (Nat.card F) ^ (t - 1) * qBinom (Nat.card F) (Module.finrank F V - 1) (t - 1)) :
    ∀ F₀ ∈ ℱ, ∃ E ∈ grassmannianLe F₀ 1,
      ∀ H, H ∈ nonPrivateSubspaces ℱ t F₀ ↔ H ∈ grassmannianLe F₀ t ∧ E ≤ H := by
  have hq2 := two_le_card_ring F
  rcases eq_or_lt_of_le ht with rfl | ht2
  · intro F₀ hF₀
    have hN1 := card_nonPrivateSubspaces_eq_of_even_extremal le_rfl hn hℱ_unif hℱ hEq hF₀
    rw [Nat.sub_self, qBinom_zero_right] at hN1
    obtain ⟨E, hsing⟩ := Finset.card_eq_one.mp hN1
    have hEg := (mem_nonPrivateSubspaces_iff.mp (hsing ▸ Finset.mem_singleton_self E)).1
    refine ⟨E, hEg, fun H ↦ ?_⟩; rw [hsing, Finset.mem_singleton]
    exact ⟨fun h ↦ by subst h; exact ⟨hEg, le_rfl⟩, fun ⟨hHg, hEH⟩ ↦ (eq_of_le_of_finrank_eq hEH
      ((mem_grassmannianLe_iff.mp hEg).2.trans (mem_grassmannianLe_iff.mp hHg).2.symm)).symm⟩
  · obtain ⟨hLHS, hRHS⟩ := double_count_subspaceLowerShadow_omega_chain ht2 hn hℱ_unif hℱ hEq
    rw [hShadEq, hLHS] at hRHS
    have hqt_pos : 0 < (Nat.card F) ^ t - 1 := by
      have : 2 ≤ (Nat.card F) ^ t := (by simpa using hq2 : 2 ≤ (Nat.card F) ^ 1).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have hloc_ge : ∀ F₀ ∈ ℱ, (Nat.card F) ^ (t - 1) * qBinom (Nat.card F) (2 * t - 1) (t - 1) ≤
        (subspaceLowerShadow t (privateSubspaces ℱ t F₀)).card :=
      fun F₀ hF₀ ↦ (local_lowerShadow_privateSubspaces_ge_and_star_iff ht2 hn hℱ_unif hℱ hEq hF₀).1
    have hterm_eq := (Finset.sum_eq_sum_iff_of_le hloc_ge).mp
      (le_antisymm (Finset.sum_le_sum hloc_ge) (Nat.le_of_mul_le_mul_right hRHS hqt_pos))
    exact fun F₀ hF₀ ↦
      (local_lowerShadow_privateSubspaces_ge_and_star_iff ht2 hn hℱ_unif hℱ hEq hF₀).2
        (hterm_eq F₀ hF₀).symm

/-! ### 3. Exact Shadow Size, Line-Fiber Decomposition, and Gap-Free Shadow Disjointness -/

/-- Exact lower-shadow cardinality
$|\Delta(\Omega)| = |F|^{t - 1} \binom{\dim_F V - 1}{t - 1}_{|F|}$ for every extremal
$(2t)$-uniform cover-free family ($t \ge 1$, $2t + 1 \le \dim_F V$). -/
theorem card_subspaceLowerShadow_omega_eq
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) :
    (subspaceLowerShadow t (omegaSubspaces ℱ t)).card =
      (Nat.card F) ^ (t - 1) * qBinom (Nat.card F) (Module.finrank F V - 1) (t - 1) := by
  classical
  have hq2 := two_le_card_ring F
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [card_subspaceLowerShadow_omega_one hn hℱ_unif hℱ hEq, Nat.sub_self, pow_zero,
      qBinom_zero_right, mul_one]
  · let q := Nat.card F
    let n := Module.finrank F V
    let ΔΩ := subspaceLowerShadow t (omegaSubspaces ℱ t)
    let G := grassmannian F V (t - 1)
    let N := qBinom q (n - t + 1) 1
    let x := ΔΩ.card
    let x₀ := q ^ (t - 1) * qBinom q (n - 1) (t - 1)
    have hx₀_le : x₀ ≤ x := pow_mul_qBinom_le_card_subspaceLowerShadow_omega ht hn hℱ_unif hℱ hEq
    have hsub : ΔΩ ⊆ G := fun B hB ↦ ((mem_subspaceLowerShadow_omegaSubspaces_iff ht).mp hB).1
    have hx_le_G : x ≤ qBinom q n (t - 1) := by
      have h := Finset.card_le_card hsub; rwa [card_grassmannian] at h
    have hsum_split : ∑ B ∈ G \ ΔΩ, (gammaAbove ℱ t B).card + ∑ B ∈ ΔΩ, (gammaAbove ℱ t B).card =
        qBinom q t (t - 1) * qBinom q (n - 1) (t - 1) := by
      rw [Finset.sum_sdiff hsub, sum_card_gammaAbove_eq,
        card_gammaSubspaces_eq ht hn hℱ_unif hℱ hEq]
    have hsum_sdiff : ∑ B ∈ G \ ΔΩ, (gammaAbove ℱ t B).card = (qBinom q n (t - 1) - x) * N := by
      have hterm : ∀ B ∈ G \ ΔΩ, (gammaAbove ℱ t B).card = N := fun B hB ↦ by
        rcases Finset.mem_sdiff.mp hB with ⟨hBG, hBnot⟩
        have hnotle1 : ¬ (gammaAbove ℱ t B).card ≤ 1 := fun hle1 ↦ hBnot
          ((mem_subspaceLowerShadow_omegaSubspaces_iff_gammaAbove_le_one ht2 hn hℱ_unif hℱ hEq).mpr
            ⟨hBG, hle1⟩)
        rcases card_gammaAbove_eq_zero_or_one_or_qBinom ht2 hn hℱ_unif hℱ hEq hBG with h0 | h1 | hN
        · omega
        · omega
        · exact hN
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hsub, card_grassmannian]
    have hsum_Δ : ∑ B ∈ ΔΩ, (gammaAbove ℱ t B).card ≤ x := by
      have hle := Finset.sum_le_sum fun B hB ↦
        ((mem_subspaceLowerShadow_omegaSubspaces_iff_gammaAbove_le_one
          ht2 hn hℱ_unif hℱ hEq).mp hB).2
      rwa [Finset.sum_const, smul_eq_mul, mul_one] at hle
    have hpascal : qBinom q n (t - 1) = x₀ + qBinom q (n - 1) (t - 2) := by
      have hrec := qBinom_succ_succ q (n - 1) (t - 2)
      rwa [show n - 1 + 1 = n by omega, show t - 2 + 1 = t - 1 by omega] at hrec
    have habs : qBinom q (n - 1) (t - 2) * N = qBinom q (t - 1) 1 * qBinom q (n - 1) (t - 1) := by
      apply Nat.mul_right_cancel (by omega : 0 < q - 1)
      have hstep := qBinom_mul_pow_sub_one q (n - 1) (t - 2)
      rw [show t - 2 + 1 = t - 1 by omega, show n - 1 - (t - 2) = n - t + 1 by omega] at hstep
      calc qBinom q (n - 1) (t - 2) * N * (q - 1)
          = qBinom q (n - 1) (t - 2) * (qBinom q (n - t + 1) 1 * (q - 1)) := by ring
        _ = qBinom q (n - 1) (t - 1) * (q ^ (t - 1) - 1) := by
            rw [qBinom_one_right_mul_sub_one, hstep]
        _ = qBinom q (t - 1) 1 * qBinom q (n - 1) (t - 1) * (q - 1) := by
            rw [← qBinom_one_right_mul_sub_one]; ring
    have ht_step : qBinom q t (t - 1) = q ^ (t - 1) + qBinom q (t - 1) 1 := by
      have hsym := qBinom_symm q (by omega : t - 1 ≤ t)
      rw [show t - (t - 1) = 1 by omega] at hsym
      have hdual := qBinom_succ_succ_dual q (t - 1) 0
      rw [show t - 1 + 1 = t by omega, show 0 + 1 = 1 by rfl, Nat.sub_zero, qBinom_zero_right,
        mul_one] at hdual
      exact hsym.symm.trans hdual
    have heq_x₀ : (qBinom q n (t - 1) - x₀) * N + x₀ =
        qBinom q t (t - 1) * qBinom q (n - 1) (t - 1) := by
      rw [show qBinom q n (t - 1) - x₀ = qBinom q (n - 1) (t - 2) by omega, habs, ht_step]
      dsimp only [x₀]; ring
    have hN_ge3 : 3 ≤ N := three_le_qBinom_one_right hq2 (by omega)
    obtain ⟨d, hxd⟩ := Nat.exists_eq_add_of_le hx₀_le
    have hN1 : d + d * (N - 1) = d * N := by
      calc d + d * (N - 1) = d * (1 + (N - 1)) := by ring
        _ = d * N := by rw [show 1 + (N - 1) = N by omega]
    have halg_d : (qBinom q n (t - 1) - x) * N + x + d * (N - 1) =
        (qBinom q n (t - 1) - x₀) * N + x₀ := by
      rw [show qBinom q n (t - 1) - x₀ = (qBinom q n (t - 1) - x) + d by omega, add_mul]; omega
    rcases Nat.mul_eq_zero.mp (by omega : d * (N - 1) = 0) with rfl | hN0
    · simpa only [Nat.add_zero] using hxd
    · omega

/-- Unconditional line-star structure of $N_t(F_0)$ for every extremal $(2t)$-uniform cover-free
family ($t \ge 1$, $2t + 1 \le \dim_F V$). -/
theorem exists_star_nonPrivateSubspaces_of_even_extremal
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) :
    ∀ F₀ ∈ ℱ, ∃ E ∈ grassmannianLe F₀ 1,
      ∀ H, H ∈ nonPrivateSubspaces ℱ t F₀ ↔ H ∈ grassmannianLe F₀ t ∧ E ≤ H :=
  exists_star_nonPrivateSubspaces_of_card_subspaceLowerShadow_omega_eq ht hn hℱ_unif hℱ hEq
    (card_subspaceLowerShadow_omega_eq ht hn hℱ_unif hℱ hEq)

/-- Subfamily $\mathcal{F}(E) = \{F_0 \in \mathcal{F} : \forall H \in N_t(F_0),\; E \le H\}$ of
blocks whose non-private $t$-subspaces all contain $E$. -/
noncomputable def starCenterSubfamily (ℱ : Finset (Submodule F V)) (t : ℕ)
    (E : Submodule F V) : Finset (Submodule F V) :=
  (ℱ.finite_toSet.sep (fun F₀ ↦ ∀ ⦃H⦄, H ∈ nonPrivateSubspaces ℱ t F₀ → E ≤ H)).toFinset

/-- Definitional unfolding of `starCenterSubfamily`. -/
theorem starCenterSubfamily_def (ℱ : Finset (Submodule F V)) (t : ℕ) (E : Submodule F V) :
    starCenterSubfamily ℱ t E =
      (ℱ.finite_toSet.sep (fun F₀ ↦ ∀ ⦃H⦄, H ∈ nonPrivateSubspaces ℱ t F₀ → E ≤ H)).toFinset := rfl

@[simp, grind =] theorem mem_starCenterSubfamily_iff {ℱ : Finset (Submodule F V)} {t : ℕ}
    {E F₀ : Submodule F V} :
    F₀ ∈ starCenterSubfamily ℱ t E ↔
      F₀ ∈ ℱ ∧ ∀ ⦃H⦄, H ∈ nonPrivateSubspaces ℱ t F₀ → E ≤ H := by
  simp [starCenterSubfamily_def]

/-- `starCenterSubfamily ℱ t E` is a subset of `ℱ`. -/
theorem starCenterSubfamily_subset (ℱ : Finset (Submodule F V)) (t : ℕ) (E : Submodule F V) :
    starCenterSubfamily ℱ t E ⊆ ℱ := fun _ hF₀ ↦ (mem_starCenterSubfamily_iff.mp hF₀).1

/-- Family $\mathcal{E} = \{E \in \mathrm{grassmannian}\ F\ V\ 1 : \mathcal{F}(E) \ne \emptyset\}$
of active $1$-dimensional star centers. -/
noncomputable def activeStarLines (ℱ : Finset (Submodule F V)) (t : ℕ) : Finset (Submodule F V) :=
  ((grassmannian F V 1).finite_toSet.sep (fun E ↦ (starCenterSubfamily ℱ t E).Nonempty)).toFinset

/-- Definitional unfolding of `activeStarLines`. -/
theorem activeStarLines_def (ℱ : Finset (Submodule F V)) (t : ℕ) :
    activeStarLines ℱ t = ((grassmannian F V 1).finite_toSet.sep
      (fun E ↦ (starCenterSubfamily ℱ t E).Nonempty)).toFinset := rfl

@[simp, grind =] theorem mem_activeStarLines_iff {ℱ : Finset (Submodule F V)} {t : ℕ}
    {E : Submodule F V} :
    E ∈ activeStarLines ℱ t ↔ E ∈ grassmannian F V 1 ∧ (starCenterSubfamily ℱ t E).Nonempty := by
  simp [activeStarLines_def]

/-- Every active star line belongs to `grassmannian F V 1`. -/
theorem activeStarLines_subset_grassmannian (ℱ : Finset (Submodule F V)) (t : ℕ) :
    activeStarLines ℱ t ⊆ grassmannian F V 1 := fun _ hE ↦ (mem_activeStarLines_iff.mp hE).1

/-- Line-indexed private $t$-subspace family
$\Omega_t(E) = \{H \in \Omega : \exists F_0 \in \mathcal{F}(E),\; H \in M_t(F_0)\}$. -/
noncomputable def omegaByLine (ℱ : Finset (Submodule F V)) (t : ℕ)
    (E : Submodule F V) : Finset (Submodule F V) :=
  ((omegaSubspaces ℱ t).finite_toSet.sep
    (fun H ↦ ∃ F₀ ∈ starCenterSubfamily ℱ t E, H ∈ privateSubspaces ℱ t F₀)).toFinset

/-- Definitional unfolding of `omegaByLine`. -/
theorem omegaByLine_def (ℱ : Finset (Submodule F V)) (t : ℕ) (E : Submodule F V) :
    omegaByLine ℱ t E = ((omegaSubspaces ℱ t).finite_toSet.sep
      (fun H ↦ ∃ F₀ ∈ starCenterSubfamily ℱ t E, H ∈ privateSubspaces ℱ t F₀)).toFinset := rfl

@[simp, grind =] theorem mem_omegaByLine_iff {ℱ : Finset (Submodule F V)} {t : ℕ}
    {E H : Submodule F V} : H ∈ omegaByLine ℱ t E ↔ H ∈ omegaSubspaces ℱ t ∧
      ∃ F₀ ∈ starCenterSubfamily ℱ t E, H ∈ privateSubspaces ℱ t F₀ := by simp [omegaByLine_def]

/-- Every member of `omegaByLine ℱ t E` belongs to `omegaSubspaces ℱ t`. -/
theorem omegaByLine_subset_omegaSubspaces (ℱ : Finset (Submodule F V)) (t : ℕ)
    (E : Submodule F V) : omegaByLine ℱ t E ⊆ omegaSubspaces ℱ t :=
  fun _ hH ↦ (mem_omegaByLine_iff.mp hH).1

/-- Existential characterization of `omegaByLine ℱ t E` via `privateSubspaces`. -/
theorem mem_omegaByLine_iff_exists_privateSubspaces {ℱ : Finset (Submodule F V)} {t : ℕ}
    {E H : Submodule F V} :
    H ∈ omegaByLine ℱ t E ↔ ∃ F₀ ∈ starCenterSubfamily ℱ t E, H ∈ privateSubspaces ℱ t F₀ :=
  ⟨fun hH ↦ (mem_omegaByLine_iff.mp hH).2, fun ⟨F₀, hF₀E, hHp⟩ ↦
    mem_omegaByLine_iff.mpr ⟨mem_omegaSubspaces_iff_exists_privateSubspaces.mpr
      ⟨F₀, starCenterSubfamily_subset ℱ t E hF₀E, hHp⟩, F₀, hF₀E, hHp⟩⟩

/-- Line-indexed non-private $t$-subspace family
$\Gamma_t(E) = \{H \in \Gamma : \exists F_0 \in \mathcal{F}(E),\; H \in N_t(F_0)\}$. -/
noncomputable def gammaByLine (ℱ : Finset (Submodule F V)) (t : ℕ)
    (E : Submodule F V) : Finset (Submodule F V) :=
  ((gammaSubspaces ℱ t).finite_toSet.sep
    (fun H ↦ ∃ F₀ ∈ starCenterSubfamily ℱ t E, H ∈ nonPrivateSubspaces ℱ t F₀)).toFinset

/-- Definitional unfolding of `gammaByLine`. -/
theorem gammaByLine_def (ℱ : Finset (Submodule F V)) (t : ℕ) (E : Submodule F V) :
    gammaByLine ℱ t E = ((gammaSubspaces ℱ t).finite_toSet.sep
      (fun H ↦ ∃ F₀ ∈ starCenterSubfamily ℱ t E, H ∈ nonPrivateSubspaces ℱ t F₀)).toFinset := rfl

@[simp, grind =] theorem mem_gammaByLine_iff {ℱ : Finset (Submodule F V)} {t : ℕ}
    {E H : Submodule F V} : H ∈ gammaByLine ℱ t E ↔ H ∈ gammaSubspaces ℱ t ∧
      ∃ F₀ ∈ starCenterSubfamily ℱ t E, H ∈ nonPrivateSubspaces ℱ t F₀ := by simp [gammaByLine_def]

/-- Every member of `gammaByLine ℱ t E` belongs to `gammaSubspaces ℱ t`. -/
theorem gammaByLine_subset_gammaSubspaces (ℱ : Finset (Submodule F V)) (t : ℕ)
    (E : Submodule F V) : gammaByLine ℱ t E ⊆ gammaSubspaces ℱ t :=
  fun _ hH ↦ (mem_gammaByLine_iff.mp hH).1

/-- Uniqueness of the star center of $N_t(F_0)$: for $t \ge 1$ and
$F_0 \in \mathrm{grassmannian}\ F\ V\ (2t)$, if $E_0 \in \mathrm{grassmannianLe}\ F_0\ 1$ is a star
center of $N_t(F_0)$ and $E_1 \in \mathrm{grassmannian}\ F\ V\ 1$ satisfies
$F_0 \in \mathrm{starCenterSubfamily}\ \mathcal{F}\ t\ E_1$, then $E_1 = E_0$. -/
theorem eq_of_mem_starCenterSubfamily_of_nonPrivate_star
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) {F₀ E₀ E₁ : Submodule F V}
    (hF₀ : F₀ ∈ grassmannian F V (2 * t)) (hE₀ : E₀ ∈ grassmannianLe F₀ 1)
    (hstar : ∀ H, H ∈ nonPrivateSubspaces ℱ t F₀ ↔ H ∈ grassmannianLe F₀ t ∧ E₀ ≤ H)
    (hE₁ : E₁ ∈ grassmannian F V 1) (hF₀E₁ : F₀ ∈ starCenterSubfamily ℱ t E₁) : E₁ = E₀ := by
  rcases mem_grassmannianLe_iff.mp hE₀ with ⟨hE₀F₀, hE₀dim⟩
  have hE₁dim : Module.finrank F E₁ = 1 := mem_grassmannian_iff.mp hE₁
  have hF₀dim : Module.finrank F F₀ = 2 * t := mem_grassmannian_iff.mp hF₀
  have hall₁ := (mem_starCenterSubfamily_iff.mp hF₀E₁).2
  have hpos : 0 < ((grassmannianLe F₀ t).finite_toSet.sep (fun B ↦ E₀ ≤ B)).toFinset.card := by
    rw [card_filter_le_grassmannianLe hE₀F₀ (by omega), hF₀dim, hE₀dim]
    exact Nat.qBinom_pos _ (by omega)
  obtain ⟨H₀, hH₀s⟩ := Finset.card_pos.mp hpos
  simp only [Set.Finite.mem_toFinset, Finset.mem_coe, Set.mem_ofPred_eq] at hH₀s
  have hH₀ : H₀ ∈ nonPrivateSubspaces ℱ t F₀ := (hstar H₀).mpr hH₀s
  have hE₁F₀ : E₁ ≤ F₀ := (hall₁ hH₀).trans (mem_grassmannianLe_iff.mp hH₀s.1).1
  by_contra hne
  have hdisj01 := disjoint_of_finrank_eq_one_of_ne hE₀dim hE₁dim (Ne.symm hne)
  have h01_dim : Module.finrank F ↥(E₀ ⊔ E₁) = 2 := by
    have hm := finrank_sup_add_finrank_inf_eq E₀ E₁
    rw [hdisj01.eq_bot, finrank_bot, add_zero, hE₀dim, hE₁dim] at hm; exact hm
  obtain ⟨C, hCF₀, hCdim, h01C_disj, -⟩ :=
    exists_compl_grassmannianLe (mem_grassmannianLe_iff.mpr ⟨sup_le hE₀F₀ hE₁F₀, h01_dim⟩)
  obtain ⟨R, hRC⟩ := grassmannianLe_nonempty (W := C) (k := t - 1) (by omega)
  rcases mem_grassmannianLe_iff.mp hRC with ⟨hR_le_C, hRdim⟩
  have hE₀R_disj : Disjoint E₀ R := (h01C_disj.mono_left le_sup_left).mono_right hR_le_C
  have hH_dim : Module.finrank F ↥(E₀ ⊔ R) = t := by
    have hm := finrank_sup_add_finrank_inf_eq E₀ R
    rw [hE₀R_disj.eq_bot, finrank_bot, add_zero, hE₀dim, hRdim] at hm; omega
  have hE₁_le_H := hall₁ ((hstar (E₀ ⊔ R)).mpr
    ⟨mem_grassmannianLe_iff.mpr ⟨sup_le hE₀F₀ (hR_le_C.trans hCF₀), hH_dim⟩, le_sup_left⟩)
  have hR_inf_bot : R ⊓ (E₀ ⊔ E₁) = ⊥ := (h01C_disj.symm.mono_left hR_le_C).eq_bot
  have hinf_eq : (E₀ ⊔ E₁) ⊓ (E₀ ⊔ R) = E₀ := by
    rw [inf_sup_of_le (le_sup_left : E₀ ≤ E₀ ⊔ E₁), hR_inf_bot, sup_bot_eq]
  exact hne (eq_of_le_of_finrank_eq (hinf_eq ▸ le_inf le_sup_right hE₁_le_H)
    (hE₁dim.trans hE₀dim.symm))

private lemma starCenterSubfamily_characterization {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {E F₀ : Submodule F V} (hE : E ∈ grassmannian F V 1) (hF₀E : F₀ ∈ starCenterSubfamily ℱ t E) :
    E ∈ grassmannianLe F₀ 1 ∧
      (∀ H, H ∈ nonPrivateSubspaces ℱ t F₀ ↔ H ∈ grassmannianLe F₀ t ∧ E ≤ H) ∧
      privateSubspaces ℱ t F₀ = disjointSubspaces F₀ E t := by
  have hF₀ := starCenterSubfamily_subset ℱ t E hF₀E
  obtain ⟨E₀, hE₀, hstar⟩ :=
    exists_star_nonPrivateSubspaces_of_even_extremal ht hn hℱ_unif hℱ hEq F₀ hF₀
  obtain rfl : E = E₀ :=
    eq_of_mem_starCenterSubfamily_of_nonPrivate_star ht (hℱ_unif hF₀) hE₀ hstar hE hF₀E
  exact ⟨hE₀, hstar, privateSubspaces_eq_disjointSubspaces_of_nonPrivate_star hE₀ hstar⟩

/-- For an extremal $(2t)$-uniform cover-free family, `starCenterSubfamily ℱ t` is pairwise
disjoint across lines in `grassmannian F V 1`. -/
theorem pairwiseDisjoint_starCenterSubfamily
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) :
    (grassmannian F V 1 : Set (Submodule F V)).PairwiseDisjoint (starCenterSubfamily ℱ t) := by
  intro E₁ hE₁ E₂ hE₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro F₀ h₁ h₂
  obtain ⟨hE₁F₀, hstar₁, -⟩ := starCenterSubfamily_characterization ht hn hℱ_unif hℱ hEq hE₁ h₁
  exact hne (eq_of_mem_starCenterSubfamily_of_nonPrivate_star ht
    (hℱ_unif (starCenterSubfamily_subset ℱ t E₁ h₁)) hE₁F₀ hstar₁ hE₂ h₂).symm

/-- For an extremal $(2t)$-uniform cover-free family, `starCenterSubfamily ℱ t` indexed over
`activeStarLines ℱ t` partitions `ℱ`. -/
theorem activeStarLines_biUnion_starCenterSubfamily [DecidableEq (Submodule F V)]
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) :
    (activeStarLines ℱ t).biUnion (starCenterSubfamily ℱ t) = ℱ := by
  refine Finset.Subset.antisymm
    (Finset.biUnion_subset.mpr fun E _ ↦ starCenterSubfamily_subset _ _ _) fun F₀ hF₀ ↦ ?_
  obtain ⟨E, hEF₀, hstar⟩ :=
    exists_star_nonPrivateSubspaces_of_even_extremal ht hn hℱ_unif hℱ hEq F₀ hF₀
  have hF₀E := mem_starCenterSubfamily_iff.mpr ⟨hF₀, fun H hH ↦ ((hstar H).mp hH).2⟩
  exact Finset.mem_biUnion.mpr ⟨E, mem_activeStarLines_iff.mpr
    ⟨grassmannianLe_subset_grassmannian F₀ 1 hEF₀, ⟨F₀, hF₀E⟩⟩, hF₀E⟩

/-- For an extremal $(2t)$-uniform cover-free family, `omegaByLine ℱ t` is pairwise disjoint across
lines in `grassmannian F V 1`. -/
theorem pairwiseDisjoint_omegaByLine
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) :
    (grassmannian F V 1 : Set (Submodule F V)).PairwiseDisjoint (omegaByLine ℱ t) := by
  intro E₁ hE₁ E₂ hE₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro H hH₁ hH₂
  rcases mem_omegaByLine_iff_exists_privateSubspaces.mp hH₁ with ⟨F₁, hF₁E₁, hHp₁⟩
  rcases mem_omegaByLine_iff_exists_privateSubspaces.mp hH₂ with ⟨F₂, hF₂E₂, hHp₂⟩
  obtain rfl : F₁ = F₂ := by
    by_contra hFne
    exact Finset.disjoint_left.mp (pairwiseDisjoint_privateSubspaces ℱ t
      (starCenterSubfamily_subset ℱ t E₁ hF₁E₁) (starCenterSubfamily_subset ℱ t E₂ hF₂E₂) hFne)
      hHp₁ hHp₂
  exact Finset.disjoint_left.mp
    (pairwiseDisjoint_starCenterSubfamily ht hn hℱ_unif hℱ hEq hE₁ hE₂ hne) hF₁E₁ hF₂E₂

/-- For an extremal $(2t)$-uniform cover-free family, `omegaByLine ℱ t` indexed over
`activeStarLines ℱ t` partitions `omegaSubspaces ℱ t`. -/
theorem activeStarLines_biUnion_omegaByLine [DecidableEq (Submodule F V)]
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) :
    (activeStarLines ℱ t).biUnion (omegaByLine ℱ t) = omegaSubspaces ℱ t := by
  refine Finset.Subset.antisymm
    (Finset.biUnion_subset.mpr fun E _ ↦ omegaByLine_subset_omegaSubspaces ℱ t E) fun H hHω ↦ ?_
  obtain ⟨F₀, hF₀, hHp⟩ := mem_omegaSubspaces_iff_exists_privateSubspaces.mp hHω
  rcases Finset.mem_biUnion.mp
      ((activeStarLines_biUnion_starCenterSubfamily ht hn hℱ_unif hℱ hEq).symm ▸ hF₀) with
    ⟨E, hEact, hF₀E⟩
  exact Finset.mem_biUnion.mpr ⟨E, hEact,
    mem_omegaByLine_iff_exists_privateSubspaces.mpr ⟨F₀, hF₀E, hHp⟩⟩

/-- Disjointness from $E$ and fiber closure of `omegaByLine ℱ t E` for an extremal $(2t)$-uniform
cover-free family and $E \in \mathrm{grassmannian}\ F\ V\ 1$. -/
theorem omegaByLine_subset_disjointSubspaces_and_fiber_closed
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) {E : Submodule F V}
    (hE : E ∈ grassmannian F V 1) :
    omegaByLine ℱ t E ⊆ disjointSubspaces (⊤ : Submodule F V) E t ∧
      ∀ ⦃A⦄, A ∈ omegaByLine ℱ t E → disjointSubspaces (A ⊔ E) E t ⊆ omegaByLine ℱ t E := by
  refine ⟨fun A hA ↦ ?_, fun A hA A' hA' ↦ ?_⟩
  · rcases mem_omegaByLine_iff_exists_privateSubspaces.mp hA with ⟨F₀, hF₀E, hAp⟩
    obtain ⟨-, -, hpriv_eq⟩ := starCenterSubfamily_characterization ht hn hℱ_unif hℱ hEq hE hF₀E
    rcases mem_disjointSubspaces_iff.mp (hpriv_eq ▸ hAp) with ⟨-, hEA, hAdim⟩
    exact mem_disjointSubspaces_iff.mpr ⟨le_top, hEA, hAdim⟩
  · rcases mem_omegaByLine_iff_exists_privateSubspaces.mp hA with ⟨F₀, hF₀E, hAp⟩
    obtain ⟨hEF₀, -, hpriv_eq⟩ := starCenterSubfamily_characterization ht hn hℱ_unif hℱ hEq hE hF₀E
    rcases mem_disjointSubspaces_iff.mp (hpriv_eq ▸ hAp) with ⟨hAF₀, -, -⟩
    rcases mem_disjointSubspaces_iff.mp hA' with ⟨hA'AE, hEA', hA'dim⟩
    exact mem_omegaByLine_iff_exists_privateSubspaces.mpr ⟨F₀, hF₀E, hpriv_eq.symm ▸
      mem_disjointSubspaces_iff.mpr
        ⟨hA'AE.trans (sup_le hAF₀ (mem_grassmannianLe_iff.mp hEF₀).1), hEA', hA'dim⟩⟩

private lemma exists_block_and_sup_mem_gammaAbove_of_mem_shadow_omegaByLine
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {E P : Submodule F V} (hE : E ∈ activeStarLines ℱ t)
    (hP : P ∈ subspaceLowerShadow t (omegaByLine ℱ t E)) :
    ∃ F₀ ∈ starCenterSubfamily ℱ t E, Module.finrank F ↥(P ⊔ E) = t ∧
      P ⊔ E ≤ F₀ ∧ P ⊔ E ∈ gammaAbove ℱ t P := by
  have hEg := activeStarLines_subset_grassmannian ℱ t hE
  rcases mem_subspaceLowerShadow_iff.mp hP with ⟨-, hPdim, H, hHωE, hPH⟩
  rcases mem_omegaByLine_iff_exists_privateSubspaces.mp hHωE with ⟨F₀, hF₀E, hHp⟩
  obtain ⟨hEF₀, hstar, hpriv_eq⟩ :=
    starCenterSubfamily_characterization ht hn hℱ_unif hℱ hEq hEg hF₀E
  rcases mem_disjointSubspaces_iff.mp (hpriv_eq ▸ hHp) with ⟨hHF₀, hEH, -⟩
  have hEP : Disjoint E P := hEH.mono_right hPH
  have hPE_le : P ⊔ E ≤ F₀ := sup_le (hPH.trans hHF₀) (mem_grassmannianLe_iff.mp hEF₀).1
  have hPE_dim : Module.finrank F ↥(P ⊔ E) = t := by
    have hm := finrank_sup_add_finrank_inf_eq P E
    rw [hEP.symm.eq_bot, finrank_bot, add_zero, hPdim, mem_grassmannian_iff.mp hEg] at hm; omega
  have hPE_γ := (mem_gammaSubspaces_iff_exists_nonPrivateSubspaces ht hn hℱ_unif hℱ hEq).mpr
    ⟨F₀, starCenterSubfamily_subset ℱ t E hF₀E,
      (hstar (P ⊔ E)).mpr ⟨mem_grassmannianLe_iff.mpr ⟨hPE_le, hPE_dim⟩, le_sup_right⟩⟩
  exact ⟨F₀, hF₀E, hPE_dim, hPE_le, mem_gammaAbove_iff.mpr ⟨hPE_γ, le_sup_left⟩⟩

/-- Gap-free pairwise disjointness of the lower shadows $\Delta(\Omega_t(E))$ across distinct active
star lines $E \ne E'$ for $t \ge 2$ and an extremal $(2t)$-uniform cover-free family. -/
theorem disjoint_subspaceLowerShadow_omegaByLine
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 2 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {E E' : Submodule F V} (hE : E ∈ activeStarLines ℱ t) (hE' : E' ∈ activeStarLines ℱ t)
    (hne : E ≠ E') :
    Disjoint (subspaceLowerShadow t (omegaByLine ℱ t E))
      (subspaceLowerShadow t (omegaByLine ℱ t E')) := by
  have ht1 : 1 ≤ t := by omega
  have hEg := activeStarLines_subset_grassmannian ℱ t hE
  have hE'g := activeStarLines_subset_grassmannian ℱ t hE'
  have hEdim : Module.finrank F E = 1 := mem_grassmannian_iff.mp hEg
  have hE'dim : Module.finrank F E' = 1 := mem_grassmannian_iff.mp hE'g
  rw [Finset.disjoint_left]; intro P hPE hPE'
  obtain ⟨F₀, hF₀E, hTdim, hTF₀, hT₁γ⟩ :=
    exists_block_and_sup_mem_gammaAbove_of_mem_shadow_omegaByLine ht1 hn hℱ_unif hℱ hEq hE hPE
  obtain ⟨F', hF'E', -, hT₂F', hT₂γ⟩ :=
    exists_block_and_sup_mem_gammaAbove_of_mem_shadow_omegaByLine ht1 hn hℱ_unif hℱ hEq hE' hPE'
  obtain ⟨-, hstar₀, -⟩ := starCenterSubfamily_characterization ht1 hn hℱ_unif hℱ hEq hEg hF₀E
  obtain ⟨-, -, hpriv'⟩ := starCenterSubfamily_characterization ht1 hn hℱ_unif hℱ hEq hE'g hF'E'
  have hPω := subspaceLowerShadow_mono (omegaByLine_subset_omegaSubspaces ℱ t E) hPE
  have hγP_le1 :=
    ((mem_subspaceLowerShadow_omegaSubspaces_iff_gammaAbove_le_one ht hn hℱ_unif hℱ hEq).mp hPω).2
  have hTeq : P ⊔ E = P ⊔ E' := Finset.card_le_one_iff.mp hγP_le1 hT₁γ hT₂γ
  set T := P ⊔ E
  have hTF' : T ≤ F' := by rw [hTeq]; exact hT₂F'
  have hET : E ≤ T := le_sup_right
  have hE'T : E' ≤ T := by rw [hTeq]; exact le_sup_right
  have hEE'_disj := disjoint_of_finrank_eq_one_of_ne hEdim hE'dim hne
  have hEE'_dim : Module.finrank F ↥(E ⊔ E') = 2 := by
    have hm := finrank_sup_add_finrank_inf_eq E E'
    rw [hEE'_disj.eq_bot, finrank_bot, add_zero, hEdim, hE'dim] at hm; exact hm
  obtain ⟨R₀, hR₀T, hR₀dim, hEE'R₀_disj, -⟩ :=
    exists_compl_grassmannianLe (mem_grassmannianLe_iff.mpr ⟨sup_le hET hE'T, hEE'_dim⟩)
  let Q := E ⊔ R₀
  have hQT : Q ≤ T := sup_le hET hR₀T
  have hER₀_disj : Disjoint E R₀ := hEE'R₀_disj.mono_left le_sup_left
  have hQdim : Module.finrank F Q = t - 1 := by
    have hm := finrank_sup_add_finrank_inf_eq E R₀
    rw [hER₀_disj.eq_bot, finrank_bot, add_zero, hEdim, hR₀dim, hTdim] at hm
    dsimp only [Q]; omega
  have hE'Q_disj : Disjoint E' Q := by
    rw [disjoint_iff_inf_le]
    have hQ_inf : (E ⊔ E') ⊓ Q = E := by
      dsimp only [Q]
      rw [inf_sup_of_le (le_sup_left : E ≤ E ⊔ E'), hEE'R₀_disj.symm.eq_bot, sup_bot_eq]
    have hleE : E' ⊓ Q ≤ E := hQ_inf ▸ inf_le_inf_right Q (le_sup_right : E' ≤ E ⊔ E')
    exact (le_inf inf_le_left hleE).trans hEE'_disj.symm.eq_bot.le
  have hF'dim : Module.finrank F F' = 2 * t :=
    mem_grassmannian_iff.mp (hℱ_unif (starCenterSubfamily_subset ℱ t E' hF'E'))
  obtain ⟨C', hC'F', hC'dim, hTC'_disj, -⟩ :=
    exists_compl_grassmannianLe (mem_grassmannianLe_iff.mpr ⟨hTF', hTdim⟩)
  obtain ⟨L, hLC'⟩ := grassmannianLe_nonempty (W := C') (k := 1) (by omega)
  rcases mem_grassmannianLe_iff.mp hLC' with ⟨hL_le_C', hLdim⟩
  let K' := Q ⊔ L
  have hQL_disj : Disjoint Q L := (hTC'_disj.mono_left hQT).mono_right hL_le_C'
  have hK'dim : Module.finrank F K' = t := by
    have hm := finrank_sup_add_finrank_inf_eq Q L
    rw [hQL_disj.eq_bot, finrank_bot, add_zero, hQdim, hLdim] at hm
    dsimp only [K']; omega
  have hE'K'_disj : Disjoint E' K' := by
    rw [disjoint_iff_not_le_of_finrank_eq_one hE'dim]; intro hE'K'
    have hTK' : T ⊓ K' = Q := by
      dsimp only [K']
      rw [inf_sup_of_le hQT, (hTC'_disj.symm.mono_left hL_le_C').eq_bot, sup_bot_eq]
    exact (disjoint_iff_not_le_of_finrank_eq_one hE'dim).mp hE'Q_disj (hTK' ▸ le_inf hE'T hE'K')
  have hK'priv : K' ∈ privateSubspaces ℱ t F' := hpriv'.symm ▸ mem_disjointSubspaces_iff.mpr
    ⟨sup_le (hQT.trans hTF') (hL_le_C'.trans hC'F'), hE'K'_disj, hK'dim⟩
  have hQω : Q ∈ subspaceLowerShadow t (omegaSubspaces ℱ t) :=
    mem_subspaceLowerShadow_iff.mpr ⟨ht1, hQdim, K',
      mem_omegaSubspaces_iff_exists_privateSubspaces.mpr
        ⟨F', starCenterSubfamily_subset ℱ t E' hF'E', hK'priv⟩, le_sup_left⟩
  have hγQ_le1 :=
    ((mem_subspaceLowerShadow_omegaSubspaces_iff_gammaAbove_le_one ht hn hℱ_unif hℱ hEq).mp hQω).2
  let 𝒮₀ := ((grassmannianLe F₀ t).finite_toSet.sep (fun K ↦ Q ≤ K)).toFinset
  have h𝒮₀_sub : 𝒮₀ ⊆ gammaAbove ℱ t Q := fun K hK ↦ by
    simp only [𝒮₀, Set.Finite.mem_toFinset, Finset.mem_coe, Set.mem_ofPred_eq] at hK
    exact mem_gammaAbove_iff.mpr
      ⟨(mem_gammaSubspaces_iff_exists_nonPrivateSubspaces ht1 hn hℱ_unif hℱ hEq).mpr
        ⟨F₀, starCenterSubfamily_subset ℱ t E hF₀E,
          (hstar₀ K).mpr ⟨hK.1, (le_sup_left : E ≤ Q).trans hK.2⟩⟩, hK.2⟩
  have hF₀dim : Module.finrank F F₀ = 2 * t :=
    mem_grassmannian_iff.mp (hℱ_unif (starCenterSubfamily_subset ℱ t E hF₀E))
  have h𝒮₀_card : 𝒮₀.card = qBinom (Nat.card F) (t + 1) 1 := by
    rw [card_filter_le_grassmannianLe (hQT.trans hTF₀) (by omega), hF₀dim, hQdim,
      show 2 * t - (t - 1) = t + 1 by omega, show t - (t - 1) = 1 by omega]
  have h3le : 3 ≤ 𝒮₀.card := h𝒮₀_card ▸ three_le_qBinom_one_right (two_le_card_ring F) (by omega)
  have hcard_le := Finset.card_le_card h𝒮₀_sub
  omega

private lemma realQBinom_step_le_and_eq_iff {q n t : ℕ} {x : ℝ} (hq : 2 ≤ q) (ht : 2 ≤ t)
    (hn : 2 * t + 1 ≤ n) (hxt : (t : ℝ) ≤ x) (hxn : x ≤ ((n - 1 : ℕ) : ℝ)) :
    ((q : ℝ) ^ t - 1) * realQBinom (q : ℝ) x t ≤
        ((q : ℝ) ^ (n - t) - 1) * realQBinom (q : ℝ) x (t - 1) ∧
      (((q : ℝ) ^ t - 1) * realQBinom (q : ℝ) x t =
          ((q : ℝ) ^ (n - t) - 1) * realQBinom (q : ℝ) x (t - 1) → x = ((n - 1 : ℕ) : ℝ)) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have habs := mul_realQBinom_of_pos hq1 x (by omega : 1 ≤ t)
  have hm_lt : (((t - 1) - 1 : ℕ) : ℝ) < x :=
    (by exact_mod_cast (by omega : t - 2 < t) : (((t - 1) - 1 : ℕ) : ℝ) < (t : ℝ)).trans_le hxt
  have hqb_pos := realQBinom_pos_of_sub_one_lt hq1 (by omega : 1 ≤ t - 1) hm_lt
  have hexp_eq : ((n - 1 : ℕ) : ℝ) - (t : ℝ) + 1 = ((n - t : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : t ≤ n)]; push_cast; ring
  have hpow_le : (q : ℝ) ^ (x - (t : ℝ) + 1) - 1 ≤ (q : ℝ) ^ (n - t) - 1 := by
    rw [← Real.rpow_natCast]
    exact sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)) 1
  refine ⟨habs.trans_le (mul_le_mul_of_nonneg_right hpow_le hqb_pos.le), fun hEq_step ↦ ?_⟩
  have hpow_eq : (q : ℝ) ^ (x - (t : ℝ) + 1) - 1 = (q : ℝ) ^ ((n - t : ℕ) : ℝ) - 1 := by
    rw [Real.rpow_natCast]; exact mul_right_cancel₀ hqb_pos.ne' (habs.symm.trans hEq_step)
  have hrpow_eq : (q : ℝ) ^ (x - (t : ℝ) + 1) = (q : ℝ) ^ ((n - t : ℕ) : ℝ) := by linarith
  have hexp_eq' : x - (t : ℝ) + 1 = ((n - t : ℕ) : ℝ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Real.rpow_lt_rpow_of_exponent_lt hq1 hlt).ne hrpow_eq
    · exact (Real.rpow_lt_rpow_of_exponent_lt hq1 hgt).ne' hrpow_eq
  linarith

/-- For every extremal $(2t)$-uniform cover-free family ($t \ge 1$, $2t + 1 \le \dim_F V$), there is
a unique active star line: `(activeStarLines ℱ t).card = 1`. -/
theorem card_activeStarLines_eq_one
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) :
    (activeStarLines ℱ t).card = 1 := by
  classical
  let q := Nat.card F
  let n := Module.finrank F V
  have hq2 : 2 ≤ q := two_le_card_ring F
  rcases eq_or_lt_of_le ht with rfl | ht2
  · have hcard1 : ℱ.card = qBinom q (n - 1) 1 := by simpa [qBinom_self] using hEq
    obtain ⟨E, hEg, hall, -⟩ := exists_common_line_of_even_extremal_two hn hℱ_unif hℱ hcard1
    have hℱ_gt1 : 1 < ℱ.card := by
      rw [hcard1]; have := three_le_qBinom_one_right hq2 (by omega : 2 ≤ n - 1); omega
    have hEN : ∀ F₀ ∈ ℱ, E ∈ nonPrivateSubspaces ℱ 1 F₀ := fun F₀ hF₀ ↦
      mem_nonPrivateSubspaces_iff.mpr ⟨mem_grassmannianLe_iff.mpr
        ⟨hall F₀ hF₀, mem_grassmannian_iff.mp hEg⟩, fun hpriv ↦ by
          obtain ⟨F₁, hF₁, hF₁ne⟩ := Finset.exists_mem_ne hℱ_gt1 F₀
          exact hF₁ne (hpriv.2.2 hF₁ (hall F₁ hF₁))⟩
    have hact_eq : activeStarLines ℱ 1 = {E} := by
      refine Finset.Subset.antisymm (fun E' hE' ↦ ?_) ?_
      · rcases mem_activeStarLines_iff.mp hE' with ⟨hE'g, F₀, hF₀E'⟩
        have hE'leE := (mem_starCenterSubfamily_iff.mp hF₀E').2
          (hEN F₀ (starCenterSubfamily_subset ℱ 1 E' hF₀E'))
        exact Finset.mem_singleton.mpr (eq_of_le_of_finrank_eq hE'leE
          ((mem_grassmannian_iff.mp hE'g).trans (mem_grassmannian_iff.mp hEg).symm))
      · obtain ⟨F₀, hF₀⟩ := Finset.card_pos.mp (by omega : 0 < ℱ.card)
        have hN1 := card_nonPrivateSubspaces_eq_of_even_extremal le_rfl hn hℱ_unif hℱ hEq hF₀
        rw [Nat.sub_self, qBinom_zero_right] at hN1
        rw [Finset.singleton_subset_iff, mem_activeStarLines_iff]
        exact ⟨hEg, F₀, mem_starCenterSubfamily_iff.mpr ⟨hF₀, fun H hH ↦
          (Finset.card_le_one_iff.mp hN1.le (hEN F₀ hF₀) hH).le⟩⟩
    rw [hact_eq, Finset.card_singleton]
  · let ℰ := activeStarLines ℱ t
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
    have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
    have hex_m : ∀ E : Submodule F V, ∃ m ≥ ((t - 1 : ℕ) : ℝ),
        realQBinom (q : ℝ) m t = ((omegaByLine ℱ t E).card : ℝ) / ((q : ℝ) ^ t) :=
      fun E ↦ exists_realQBinom_eq hq1 ht (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hq_pos.le t))
    let m : Submodule F V → ℝ := fun E ↦ Classical.choose (hex_m E)
    have hm_ge : ∀ E, ((t - 1 : ℕ) : ℝ) ≤ m E := fun E ↦ (Classical.choose_spec (hex_m E)).1
    have hm_card : ∀ E, ((omegaByLine ℱ t E).card : ℝ) =
        (q : ℝ) ^ t * realQBinom (q : ℝ) (m E) t := fun E ↦ by
      rw [(Classical.choose_spec (hex_m E)).2, mul_div_cancel₀ _ (pow_pos hq_pos t).ne']
    have hm_t : ∀ E ∈ ℰ, (t : ℝ) ≤ m E := fun E hE ↦ by
      obtain ⟨F₀, hF₀E⟩ := (mem_activeStarLines_iff.mp hE).2
      have hc := Finset.card_le_card (fun H hHp ↦
        mem_omegaByLine_iff_exists_privateSubspaces.mpr ⟨F₀, hF₀E, hHp⟩ :
          privateSubspaces ℱ t F₀ ⊆ omegaByLine ℱ t E)
      rw [card_privateSubspaces_eq_of_even_extremal ht hn hℱ_unif hℱ hEq
        (starCenterSubfamily_subset ℱ t E hF₀E)] at hc
      have hqt_nat := (Nat.le_mul_of_pos_right _ (Nat.qBinom_pos q (by omega))).trans hc
      have hqt_real : (q : ℝ) ^ t * 1 ≤ (q : ℝ) ^ t * realQBinom (q : ℝ) (m E) t := by
        rw [mul_one, ← hm_card E]; exact_mod_cast hqt_nat
      have h1_le : realQBinom (q : ℝ) (t : ℝ) t ≤ realQBinom (q : ℝ) (m E) t := by
        rw [realQBinom_self hq1 t]; exact le_of_mul_le_mul_left hqt_real (pow_pos hq_pos t)
      exact (realQBinom_le_iff_le hq1 ht (by exact_mod_cast Nat.sub_le t 1) (hm_ge E)).mp h1_le
    have hsum_m : ∑ E ∈ ℰ, realQBinom (q : ℝ) (m E) t = ((qBinom q (n - 1) t : ℕ) : ℝ) := by
      apply mul_left_cancel₀ (pow_pos hq_pos t).ne'
      have hpart_ω : ∑ E ∈ ℰ, (omegaByLine ℱ t E).card = q ^ t * qBinom q (n - 1) t := by
        rw [← Finset.card_biUnion ((pairwiseDisjoint_omegaByLine ht hn hℱ_unif hℱ hEq).subset
            (activeStarLines_subset_grassmannian ℱ t)),
          activeStarLines_biUnion_omegaByLine ht hn hℱ_unif hℱ hEq,
          card_omegaSubspaces_eq ht hn hℱ_unif hℱ hEq]
      rw [Finset.mul_sum, Finset.sum_congr rfl fun E _ ↦ (hm_card E).symm, ← Nat.cast_sum,
        hpart_ω, Nat.cast_mul, Nat.cast_pow]
    have hm_le : ∀ E ∈ ℰ, m E ≤ ((n - 1 : ℕ) : ℝ) := fun E hE ↦ by
      have hle_sum : realQBinom (q : ℝ) (m E) t ≤ realQBinom (q : ℝ) ((n - 1 : ℕ) : ℝ) t := by
        rw [realQBinom_natCast_both hq2, ← hsum_m]
        exact Finset.single_le_sum
          (fun E' _ ↦ realQBinom_nonneg_of_sub_one_le hq1 (hm_ge E')) hE
      exact (realQBinom_le_iff_le hq1 ht (hm_ge E)
        (by exact_mod_cast (by omega : t - 1 ≤ n - 1))).mp hle_sum
    have hshad_E : ∀ E ∈ ℰ, (q : ℝ) ^ (t - 1) * realQBinom (q : ℝ) (m E) (t - 1) ≤
        ((subspaceLowerShadow t (omegaByLine ℱ t E)).card : ℝ) := fun E hE ↦ by
      have hEg := activeStarLines_subset_grassmannian ℱ t hE
      obtain ⟨hsubE, hfibE⟩ :=
        omegaByLine_subset_disjointSubspaces_and_fiber_closed ht hn hℱ_unif hℱ hEq hEg
      exact pow_mul_realQBinom_le_card_subspaceLowerShadow_of_mem_grassmannian_one
        hEg ht hsubE (hm_t E hE) (hm_card E) hfibE
    have hshad_part : ∑ E ∈ ℰ, (subspaceLowerShadow t (omegaByLine ℱ t E)).card =
        q ^ (t - 1) * qBinom q (n - 1) (t - 1) := by
      rw [← Finset.card_biUnion (fun E₁ h₁ E₂ h₂ hne ↦
          disjoint_subspaceLowerShadow_omegaByLine ht2 hn hℱ_unif hℱ hEq h₁ h₂ hne),
        ← subspaceLowerShadow_biUnion, activeStarLines_biUnion_omegaByLine ht hn hℱ_unif hℱ hEq,
        card_subspaceLowerShadow_omega_eq ht hn hℱ_unif hℱ hEq]
    have habs_nat : ((q : ℝ) ^ t - 1) * ((qBinom q (n - 1) t : ℕ) : ℝ) =
        ((q : ℝ) ^ (n - t) - 1) * ((qBinom q (n - 1) (t - 1) : ℕ) : ℝ) := by
      have h := qBinom_mul_pow_sub_one q (n - 1) (t - 1)
      rw [show t - 1 + 1 = t by omega, show n - 1 - (t - 1) = n - t by omega] at h
      have hqt1 := Nat.one_le_pow t q (by omega)
      have hqnt1 := Nat.one_le_pow (n - t) q (by omega)
      simpa [Nat.cast_mul, Nat.cast_sub hqt1, Nat.cast_sub hqnt1, Nat.cast_pow, mul_comm] using
        congrArg (Nat.cast (R := ℝ)) h
    have hsum_step_ge : ∑ E ∈ ℰ, ((q : ℝ) ^ (n - t) - 1) * realQBinom (q : ℝ) (m E) (t - 1) ≤
        ∑ E ∈ ℰ, ((q : ℝ) ^ t - 1) * realQBinom (q : ℝ) (m E) t := by
      have hqnt_pos : (0 : ℝ) < (q : ℝ) ^ (n - t) - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
      apply le_of_mul_le_mul_left _ (pow_pos hq_pos (t - 1))
      calc (q : ℝ) ^ (t - 1) *
            ∑ E ∈ ℰ, ((q : ℝ) ^ (n - t) - 1) * realQBinom (q : ℝ) (m E) (t - 1)
          = ((q : ℝ) ^ (n - t) - 1) *
              ∑ E ∈ ℰ, (q : ℝ) ^ (t - 1) * realQBinom (q : ℝ) (m E) (t - 1) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm]
        _ ≤ ((q : ℝ) ^ (n - t) - 1) *
              ∑ E ∈ ℰ, ((subspaceLowerShadow t (omegaByLine ℱ t E)).card : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshad_E) hqnt_pos.le
        _ = (q : ℝ) ^ (t - 1) *
              (((q : ℝ) ^ (n - t) - 1) * ((qBinom q (n - 1) (t - 1) : ℕ) : ℝ)) := by
            rw [← Nat.cast_sum, hshad_part, Nat.cast_mul, Nat.cast_pow]; ring
        _ = (q : ℝ) ^ (t - 1) * ∑ E ∈ ℰ, ((q : ℝ) ^ t - 1) * realQBinom (q : ℝ) (m E) t := by
            rw [← habs_nat, ← hsum_m, Finset.mul_sum]
    have hstep_le_all : ∀ E ∈ ℰ, ((q : ℝ) ^ t - 1) * realQBinom (q : ℝ) (m E) t ≤
        ((q : ℝ) ^ (n - t) - 1) * realQBinom (q : ℝ) (m E) (t - 1) :=
      fun E hE ↦ (realQBinom_step_le_and_eq_iff hq2 ht2 hn (hm_t E hE) (hm_le E hE)).1
    have hterm_eq := (Finset.sum_eq_sum_iff_of_le hstep_le_all).mp
      (le_antisymm (Finset.sum_le_sum hstep_le_all) hsum_step_ge)
    have hm_eq_all : ∀ E ∈ ℰ, realQBinom (q : ℝ) (m E) t = ((qBinom q (n - 1) t : ℕ) : ℝ) :=
      fun E hE ↦ by
        rw [(realQBinom_step_le_and_eq_iff hq2 ht2 hn (hm_t E hE) (hm_le E hE)).2 (hterm_eq E hE),
          realQBinom_natCast_both hq2]
    rw [Finset.sum_congr rfl hm_eq_all, Finset.sum_const, nsmul_eq_mul] at hsum_m
    have hqb_pos_nat : (0 : ℝ) < ((qBinom q (n - 1) t : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.qBinom_pos q (by omega))
    exact_mod_cast mul_right_cancel₀ hqb_pos_nat.ne' (hsum_m.trans (one_mul _).symm)

/-! ### 4. Common-Line Theorem and Even-Rank Extremal Equality Characterization -/

/-- Every extremal $(2t)$-uniform cover-free family ($t \ge 1$, $2t + 1 \le \dim_F V$) contains a
common $1$-dimensional line $E \in \mathrm{grassmannian}\ F\ V\ 1$ across all $F_0 \in
\mathcal{F}$. -/
theorem exists_common_line_of_even_extremal
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) :
    ∃ E ∈ grassmannian F V 1, ∀ F₀ ∈ ℱ, E ≤ F₀ := by
  classical
  obtain ⟨E, hsing⟩ := Finset.card_eq_one.mp (card_activeStarLines_eq_one ht hn hℱ_unif hℱ hEq)
  have hEg := activeStarLines_subset_grassmannian ℱ t (hsing ▸ Finset.mem_singleton_self E)
  have hbi := activeStarLines_biUnion_starCenterSubfamily ht hn hℱ_unif hℱ hEq
  rw [hsing, Finset.singleton_biUnion] at hbi
  exact ⟨E, hEg, fun F₀ hF₀ ↦ (mem_grassmannianLe_iff.mp
    (starCenterSubfamily_characterization ht hn hℱ_unif hℱ hEq hEg (hbi.symm ▸ hF₀)).1).1⟩

/-- Universal-complement $q$-Steiner projection: if an extremal $(2t)$-uniform cover-free family
($t \ge 1$, $2t + 1 \le \dim_F V$) contains a common line $E \in \mathrm{grassmannian}\ F\ V\ 1$,
then for every complement $W$ of $E$, `ℱ.image (fun F₀ ↦ F₀ ⊓ W)` is an
$S_q(t, 2t - 1, \dim_F V - 1)$ on $W$ whose `E ⊔ ·` lift equals `ℱ`. -/
theorem isQSteinerSystemOn_image_inf_of_even_extremal [DecidableEq (Submodule F V)]
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t)
    {E W : Submodule F V} (hE : E ∈ grassmannian F V 1) (hall : ∀ F₀ ∈ ℱ, E ≤ F₀)
    (hEW : IsCompl E W) :
    IsQSteinerSystemOn t (2 * t - 1) W (ℱ.image (fun F₀ ↦ F₀ ⊓ W)) ∧
      ℱ = (ℱ.image (fun F₀ ↦ F₀ ⊓ W)).image (fun S ↦ E ⊔ S) := by
  have hEdim : Module.finrank F E = 1 := mem_grassmannian_iff.mp hE
  have hWdim : Module.finrank F W = Module.finrank F V - 1 :=
    mem_grassmannian_iff.mp (mem_grassmannian_sub_one_of_isCompl hE hEW)
  let 𝒮 := ℱ.image (fun F₀ ↦ F₀ ⊓ W)
  have hsup_eq : ∀ F₀ ∈ ℱ, E ⊔ (F₀ ⊓ W) = F₀ := fun F₀ hF₀ ↦ by
    have h := inf_sup_of_le (S := W) (hall F₀ hF₀)
    rw [hEW.sup_eq_top, inf_top_eq, inf_comm W F₀] at h; exact h.symm
  have h𝒮_sub : 𝒮 ⊆ grassmannianLe W (2 * t - 1) := fun S hS ↦ by
    rcases Finset.mem_image.mp hS with ⟨F₀, hF₀, rfl⟩
    have hm := finrank_sup_add_finrank_inf_eq E (F₀ ⊓ W)
    rw [hsup_eq F₀ hF₀, (hEW.disjoint.mono_right inf_le_right).eq_bot, finrank_bot, add_zero,
      hEdim, mem_grassmannian_iff.mp (hℱ_unif hF₀)] at hm
    exact mem_grassmannianLe_iff.mpr ⟨inf_le_right, by omega⟩
  have hinj : Set.InjOn (fun F₀ ↦ F₀ ⊓ W) ℱ := fun F₁ h₁ F₂ h₂ hEqInf ↦ by
    dsimp only at hEqInf; rw [← hsup_eq F₁ h₁, hEqInf, hsup_eq F₂ h₂]
  have h𝒮_card : 𝒮.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F W) t := by
    rw [Finset.card_image_of_injOn hinj, hWdim, hEq]
  have hinf_lt : ∀ ⦃S₁⦄, S₁ ∈ 𝒮 → ∀ ⦃S₂⦄, S₂ ∈ 𝒮 → S₁ ≠ S₂ →
      Module.finrank F ↥(S₁ ⊓ S₂) < t := fun S₁ hS₁ S₂ hS₂ hne ↦ by
    rcases Finset.mem_image.mp hS₁ with ⟨F₁, hF₁, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨F₂, hF₂, rfl⟩
    have hF_inf_le := finrank_inf_le_of_even_extremal ht hn hℱ_unif hℱ hEq hF₁ hF₂
      (fun hEqF ↦ hne (hEqF ▸ rfl))
    have hdisjE : Disjoint E ((F₁ ⊓ W) ⊓ (F₂ ⊓ W)) :=
      hEW.disjoint.mono_right (inf_le_left.trans inf_le_right)
    have hm := finrank_sup_add_finrank_inf_eq E ((F₁ ⊓ W) ⊓ (F₂ ⊓ W))
    rw [hdisjE.eq_bot, finrank_bot, add_zero, hEdim] at hm
    have hmono := finrank_mono (sup_le (le_inf (hall F₁ hF₁) (hall F₂ hF₂))
      (inf_le_inf inf_le_left inf_le_left) : E ⊔ ((F₁ ⊓ W) ⊓ (F₂ ⊓ W)) ≤ F₁ ⊓ F₂)
    omega
  refine ⟨isQSteinerSystemOn_of_card_mul_eq_of_finrank_inf_lt ht (by omega) (by omega)
    h𝒮_sub h𝒮_card hinf_lt, ?_⟩
  ext F₀; simp only [Finset.mem_image]
  refine ⟨fun hF₀ ↦ ⟨F₀ ⊓ W, ⟨F₀, hF₀, rfl⟩, hsup_eq F₀ hF₀⟩, ?_⟩
  rintro ⟨_, ⟨F₁, hF₁, rfl⟩, rfl⟩; rwa [hsup_eq F₁ hF₁]

/-- Forward structural decomposition for extremal $(2t)$-uniform cover-free families ($t \ge 1$,
$2t + 1 \le \dim_F V$). -/
theorem exists_isQSteinerSystemOn_of_even_extremal [DecidableEq (Submodule F V)]
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) :
    ∃ E ∈ grassmannian F V 1, (∀ F₀ ∈ ℱ, E ≤ F₀) ∧
      (∀ W ∈ grassmannian F V (Module.finrank F V - 1), IsCompl E W →
        IsQSteinerSystemOn t (2 * t - 1) W (ℱ.image (fun F₀ ↦ F₀ ⊓ W)) ∧
          ℱ = (ℱ.image (fun F₀ ↦ F₀ ⊓ W)).image (fun S ↦ E ⊔ S)) ∧
      ∃ W ∈ grassmannian F V (Module.finrank F V - 1), ∃ 𝒮 : Finset (Submodule F V),
        IsCompl E W ∧ IsQSteinerSystemOn t (2 * t - 1) W 𝒮 ∧ ℱ = 𝒮.image (fun S ↦ E ⊔ S) := by
  obtain ⟨E, hEg, hall⟩ := exists_common_line_of_even_extremal ht hn hℱ_unif hℱ hEq
  have hforW : ∀ W ∈ grassmannian F V (Module.finrank F V - 1), IsCompl E W →
      IsQSteinerSystemOn t (2 * t - 1) W (ℱ.image (fun F₀ ↦ F₀ ⊓ W)) ∧
        ℱ = (ℱ.image (fun F₀ ↦ F₀ ⊓ W)).image (fun S ↦ E ⊔ S) :=
    fun _ _ hEW ↦ isQSteinerSystemOn_image_inf_of_even_extremal ht hn hℱ_unif hℱ hEq hEg hall hEW
  obtain ⟨W, hEW⟩ := E.exists_isCompl
  have hWg := mem_grassmannian_sub_one_of_isCompl hEg hEW
  obtain ⟨h𝒮, himg⟩ := hforW W hWg hEW
  exact ⟨E, hEg, hall, hforW, W, hWg, ℱ.image (fun F₀ ↦ F₀ ⊓ W), hEW, h𝒮, himg⟩

/-- Necessary and sufficient cleared-denominator `Finset.image` equality characterization for
$(2t)$-uniform cover-free families ($t \ge 1$, $2t + 1 \le \dim_F V$). -/
theorem card_mul_qBinom_eq_iff_exists_isQSteinerSystemOn_image [DecidableEq (Submodule F V)]
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ) :
    ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
        qBinom (Nat.card F) (Module.finrank F V - 1) t ↔
      ∃ E ∈ grassmannian F V 1, ∃ W ∈ grassmannian F V (Module.finrank F V - 1),
        ∃ 𝒮 : Finset (Submodule F V),
          IsCompl E W ∧ IsQSteinerSystemOn t (2 * t - 1) W 𝒮 ∧ ℱ = 𝒮.image (fun S ↦ E ⊔ S) := by
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · obtain ⟨E, hEg, -, -, W, hWg, 𝒮, hEW, h𝒮, himg⟩ :=
      exists_isQSteinerSystemOn_of_even_extremal ht hn hℱ_unif hℱ hEq
    exact ⟨E, hEg, W, hWg, 𝒮, hEW, h𝒮, himg⟩
  · rintro ⟨E, -, W, hWg, 𝒮, hEW, h𝒮, rfl⟩
    have h𝒮W : ∀ S ∈ 𝒮, S ≤ W :=
      fun S hS ↦ (mem_grassmannianLe_iff.mp ((isQSteinerSystemOn_iff.mp h𝒮).2.2.2.1 hS)).1
    rw [card_image_sup_of_disjoint hEW.disjoint h𝒮W, ← mem_grassmannian_iff.mp hWg]
    exact h𝒮.card_mul_qBinom_eq

/-- Necessary and sufficient exact real-division `Finset.image` equality characterization for
$(2t)$-uniform cover-free families ($t \ge 1$, $2t + 1 \le \dim_F V$). -/
theorem card_cast_real_eq_div_iff_exists_isQSteinerSystemOn_image [DecidableEq (Submodule F V)]
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ) :
    (ℱ.card : ℝ) = (qBinom (Nat.card F) (Module.finrank F V - 1) t : ℝ) /
        (qBinom (Nat.card F) (2 * t - 1) t : ℝ) ↔
      ∃ E ∈ grassmannian F V 1, ∃ W ∈ grassmannian F V (Module.finrank F V - 1),
        ∃ 𝒮 : Finset (Submodule F V),
          IsCompl E W ∧ IsQSteinerSystemOn t (2 * t - 1) W 𝒮 ∧ ℱ = 𝒮.image (fun S ↦ E ⊔ S) := by
  rw [eq_div_iff (qBinom_pos (Nat.cast_nonneg _) (by omega : t ≤ 2 * t - 1)).ne',
    ← qBinom_natCast, ← qBinom_natCast, ← Nat.cast_mul, Nat.cast_inj]
  exact card_mul_qBinom_eq_iff_exists_isQSteinerSystemOn_image ht hn hℱ_unif hℱ

/-- `DecidableEq`-free cleared-denominator equality characterization for $(2t)$-uniform cover-free
families ($t \ge 1$, $2t + 1 \le \dim_F V$). -/
theorem card_mul_qBinom_eq_iff_exists_isQSteinerSystemOn
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ) :
    ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
        qBinom (Nat.card F) (Module.finrank F V - 1) t ↔
      ∃ E ∈ grassmannian F V 1, ∃ W ∈ grassmannian F V (Module.finrank F V - 1),
        ∃ 𝒮 : Finset (Submodule F V), IsCompl E W ∧ IsQSteinerSystemOn t (2 * t - 1) W 𝒮 ∧
          ∀ F₀, F₀ ∈ ℱ ↔ ∃ S ∈ 𝒮, F₀ = E ⊔ S := by
  classical
  rw [card_mul_qBinom_eq_iff_exists_isQSteinerSystemOn_image ht hn hℱ_unif hℱ]
  constructor
  · rintro ⟨E, hEg, W, hWg, 𝒮, hEW, h𝒮, rfl⟩
    refine ⟨E, hEg, W, hWg, 𝒮, hEW, h𝒮, fun F₀ ↦ ?_⟩
    rw [Finset.mem_image]; simp only [eq_comm]
  · rintro ⟨E, hEg, W, hWg, 𝒮, hEW, h𝒮, hmem⟩
    refine ⟨E, hEg, W, hWg, 𝒮, hEW, h𝒮, ?_⟩
    ext F₀; rw [hmem, Finset.mem_image]; simp only [eq_comm]

/-- `DecidableEq`-free exact real-division equality characterization for $(2t)$-uniform cover-free
families ($t \ge 1$, $2t + 1 \le \dim_F V$). -/
theorem card_cast_real_eq_div_iff_exists_isQSteinerSystemOn
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ) :
    (ℱ.card : ℝ) = (qBinom (Nat.card F) (Module.finrank F V - 1) t : ℝ) /
        (qBinom (Nat.card F) (2 * t - 1) t : ℝ) ↔
      ∃ E ∈ grassmannian F V 1, ∃ W ∈ grassmannian F V (Module.finrank F V - 1),
        ∃ 𝒮 : Finset (Submodule F V), IsCompl E W ∧ IsQSteinerSystemOn t (2 * t - 1) W 𝒮 ∧
          ∀ F₀, F₀ ∈ ℱ ↔ ∃ S ∈ 𝒮, F₀ = E ⊔ S := by
  rw [eq_div_iff (qBinom_pos (Nat.cast_nonneg _) (by omega : t ≤ 2 * t - 1)).ne',
    ← qBinom_natCast, ← qBinom_natCast, ← Nat.cast_mul, Nat.cast_inj]
  exact card_mul_qBinom_eq_iff_exists_isQSteinerSystemOn ht hn hℱ_unif hℱ

/-- Bundled necessary and sufficient characterization of $(2t)$-uniform cover-free families of
extremal size ($t \ge 1$, $2t + 1 \le \dim_F V$). -/
theorem even_extremal_iff_exists_isQSteinerSystemOn_image [DecidableEq (Submodule F V)]
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V) :
    (ℱ ⊆ grassmannian F V (2 * t) ∧ IsSubspaceCoverFree ℱ ∧
        ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
          qBinom (Nat.card F) (Module.finrank F V - 1) t) ↔
      ∃ E ∈ grassmannian F V 1, ∃ W ∈ grassmannian F V (Module.finrank F V - 1),
        ∃ 𝒮 : Finset (Submodule F V),
          IsCompl E W ∧ IsQSteinerSystemOn t (2 * t - 1) W 𝒮 ∧ ℱ = 𝒮.image (fun S ↦ E ⊔ S) := by
  refine ⟨fun ⟨hℱ_unif, hℱ, hEq⟩ ↦
    (card_mul_qBinom_eq_iff_exists_isQSteinerSystemOn_image ht hn hℱ_unif hℱ).mp hEq, ?_⟩
  rintro ⟨E, hEg, W, hWg, 𝒮, hEW, h𝒮, rfl⟩
  obtain ⟨hunif, hcf, -⟩ :=
    h𝒮.isSubspaceCoverFree_image_sup hEW.disjoint (mem_grassmannian_iff.mp hEg)
  have h𝒮W : ∀ S ∈ 𝒮, S ≤ W :=
    fun S hS ↦ (mem_grassmannianLe_iff.mp ((isQSteinerSystemOn_iff.mp h𝒮).2.2.2.1 hS)).1
  refine ⟨hunif, hcf, ?_⟩
  rw [card_image_sup_of_disjoint hEW.disjoint h𝒮W, ← mem_grassmannian_iff.mp hWg]
  exact h𝒮.card_mul_qBinom_eq

end VectorSpace

/-! ### 5. Concrete Line-Fiber and Extremal Equality Witness over `ZMod 2` -/

/-- Concrete `[Nontrivial]` witness over $\mathbb{Z}/2\mathbb{Z}$ on $(\mathbb{Z}/2\mathbb{Z})^3$
($t = 1, n = 3$) exhibiting positive and negative membership witnesses for
`starCenterSubfamily`, `activeStarLines`, `omegaByLine`, and `gammaByLine`. -/
theorem exists_activeStarLines_and_omegaByLine_fin_three_zmod_two :
    Nontrivial (Fin 3 → ZMod 2) ∧
    ∃ (ℱ : Finset (Submodule (ZMod 2) (Fin 3 → ZMod 2)))
      (E E' F₀ A₁ A₂ : Submodule (ZMod 2) (Fin 3 → ZMod 2)),
      ℱ ⊆ grassmannian (ZMod 2) (Fin 3 → ZMod 2) (2 * 1) ∧ IsSubspaceCoverFree ℱ ∧
      E ∈ activeStarLines ℱ 1 ∧ E' ∈ grassmannian (ZMod 2) (Fin 3 → ZMod 2) 1 ∧
      E' ∉ activeStarLines ℱ 1 ∧
      F₀ ∈ starCenterSubfamily ℱ 1 E ∧ F₀ ∉ starCenterSubfamily ℱ 1 E' ∧
      A₁ ∈ omegaByLine ℱ 1 E ∧ A₂ ∉ omegaByLine ℱ 1 E ∧ A₁ ∉ omegaByLine ℱ 1 E' ∧
      A₂ ∈ gammaByLine ℱ 1 E ∧ A₁ ∉ gammaByLine ℱ 1 E ∧ A₂ ∉ gammaByLine ℱ 1 E' := by
  refine ⟨inferInstance, ?_⟩
  obtain ⟨-, ℱ, A₁, A₂, hℱ_unif, hℱ_cf, hEq, -, -, -, hA₁ω, hA₁notγ, -, hA₂γ, hA₂notω⟩ :=
    exists_omegaSubspaces_and_gammaSubspaces_fin_three_zmod_two
  have hVdim : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun (ZMod 2)
  obtain ⟨E, hact_sing⟩ :=
    Finset.card_eq_one.mp (card_activeStarLines_eq_one (t := 1) le_rfl (by omega) hℱ_unif hℱ_cf hEq)
  have hEact : E ∈ activeStarLines ℱ 1 := hact_sing ▸ Finset.mem_singleton_self E
  have hbi_ℱ := activeStarLines_biUnion_starCenterSubfamily (t := 1) le_rfl (by omega)
    hℱ_unif hℱ_cf hEq
  rw [hact_sing, Finset.singleton_biUnion] at hbi_ℱ
  have hbi_ω := activeStarLines_biUnion_omegaByLine (t := 1) le_rfl (by omega) hℱ_unif hℱ_cf hEq
  rw [hact_sing, Finset.singleton_biUnion] at hbi_ω
  obtain ⟨F₀, hF₀E⟩ := (mem_activeStarLines_iff.mp hEact).2
  have hG1_gt1 : 1 < (grassmannian (ZMod 2) (Fin 3 → ZMod 2) 1).card := by
    rw [card_grassmannian, Nat.card_zmod 2, hVdim, qBinom_two_three_one]; decide
  obtain ⟨E', hE'g, hE'ne⟩ := Finset.exists_mem_ne hG1_gt1 E
  have hE'notact : E' ∉ activeStarLines ℱ 1 := by
    rw [hact_sing, Finset.mem_singleton]; exact hE'ne
  obtain ⟨F₂, hF₂, hA₂non⟩ := (mem_gammaSubspaces_iff_exists_nonPrivateSubspaces (t := 1)
    le_rfl (by omega) hℱ_unif hℱ_cf hEq).mp hA₂γ
  exact ⟨ℱ, E, E', F₀, A₁, A₂, hℱ_unif, hℱ_cf, hEact, hE'g, hE'notact, hF₀E,
    fun hmem ↦ hE'notact (mem_activeStarLines_iff.mpr ⟨hE'g, ⟨F₀, hmem⟩⟩),
    hbi_ω.symm ▸ hA₁ω, fun hmem ↦ hA₂notω (omegaByLine_subset_omegaSubspaces ℱ 1 E hmem),
    fun hmem ↦ by
      rcases mem_omegaByLine_iff_exists_privateSubspaces.mp hmem with ⟨F₁, hF₁E', -⟩
      exact hE'notact (mem_activeStarLines_iff.mpr ⟨hE'g, ⟨F₁, hF₁E'⟩⟩),
    mem_gammaByLine_iff.mpr ⟨hA₂γ, F₂, hbi_ℱ.symm ▸ hF₂, hA₂non⟩,
    fun hmem ↦ hA₁notγ (gammaByLine_subset_gammaSubspaces ℱ 1 E hmem),
    fun hmem ↦ by
      rcases (mem_gammaByLine_iff.mp hmem).2 with ⟨F₁, hF₁E', -⟩
      exact hE'notact (mem_activeStarLines_iff.mpr ⟨hE'g, ⟨F₁, hF₁E'⟩⟩)⟩

end Papers.arxiv_2407_20614
