module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José Joaquín Bernal, "Generalized Reed-Muller codes: A new construction of information sets",
   arXiv:2401.16911 (v1), https://arxiv.org/abs/2401.16911. Original paper copyright (c) 2024
   José Joaquín Bernal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2401_16911.GRM.SecondOrderFibers

/-!
# Second-Order Representatives, Orbit Multiplicities, and Lemma 23

Middle part of Section V.B (*Second-order GRM codes*, `main.tex` lines 432–459) of José Joaquín
Bernal, *"Generalized Reed-Muller codes: A new construction of information sets"*
(`arXiv:2401.16911v1`):

* Repaired **Proposition 22** (`main.tex` lines 432–444):
  `exists_suitable_and_equiv_reps_secondOrder` ($1, 2 \in \mathcal{U} \subseteq \overline{D^*}$),
  `equivClassO_one_secondOrder` ($\mathcal{O}(1) = \{1\}$ and $M(1) = b$),
  `orbitMultiplicity_two_secondOrder` ($M(2) = b(b + 1)/2$),
  `one_lt_card_equivClassO_two_secondOrder` ($|\mathcal{O}(2)| > 1$, $\mathcal{O}(2) \ne \{2\}$),
  and `orbitMultiplicity_of_ne_one_ne_two_secondOrder` ($M(u) = b^2$).
* **Erratum 2 counterexample**: `counterexample_prop22_part3_example28` (and its joint
  non-vacuity witness `exists_counterexample_prop22_part3_example28`) refuting $\mathcal{O}(2) =
  \{2\}$ on Example 28 parameters $(q, m, n, r_1, r_2, a, b) = (5, 3, 124, 4, 31, 1, 3)$.
* **Lemma 23** (`\label{cardinaldeU}`, `main.tex` lines 452–459):
  `card_equivRepresentatives_secondOrder` ($|\mathcal{U}| = 2 + \lfloor a/2 \rfloor$),
  `sum_card_cyclotomicCoset_equivRepresentatives_secondOrder`, and
  `sum_card_cyclotomicCoset_equivRepresentatives_other_secondOrder`.

## Main declarations

* `Papers.«arxiv-2401.16911».exists_suitable_and_equiv_reps_secondOrder`,
  `Papers.«arxiv-2401.16911».equivClassO_one_secondOrder`,
  `Papers.«arxiv-2401.16911».orbitMultiplicity_two_secondOrder`,
  `Papers.«arxiv-2401.16911».one_lt_card_equivClassO_two_secondOrder`,
  `Papers.«arxiv-2401.16911».orbitMultiplicity_of_ne_one_ne_two_secondOrder`,
  `Papers.«arxiv-2401.16911».counterexample_prop22_part3_example28`,
  `Papers.«arxiv-2401.16911».exists_counterexample_prop22_part3_example28`.
* `Papers.«arxiv-2401.16911».card_equivRepresentatives_secondOrder`,
  `Papers.«arxiv-2401.16911».sum_card_cyclotomicCoset_equivRepresentatives_secondOrder`,
  `Papers.«arxiv-2401.16911».sum_card_cyclotomicCoset_equivRepresentatives_other_secondOrder`.

## Source correspondence

* `main.tex`: Proposition 22 (lines 432–444) and Lemma 23
  (`\label{cardinaldeU}`, lines 452–459).

## Formalization notes

* In Proposition 22(3) (`main.tex` lines 437 and 443–444) and the proof of Theorem 24 (`main.tex`
  lines 483–491), the text states $\mathcal{O}(2) = \{2\}$ and assigns $B_2$-elements with
  $i \equiv j \pmod a$ to $\mathcal{O}(1)$ (giving $M(1) = b(b + 1)/2$ and $M(2) = b$, as in
  the binary case $q = 2$). For $q > 2$ and $r_1 = q^a - 1$, $q^i + q^j \equiv 2 q^{i \bmod a}
  \in C_{r_1}(2)$, so $\mathcal{O}(1) = \{1\}$ with $M(1) = b$ whereas $|\mathcal{O}(2)| > 1$ and
  $M(2) = b(b + 1)/2$. Swapping the labels $1$ and $2$ preserves the sorted multiplicities
  $f_1 > f_2 > f_3$ and cumulative widths $g_1 < g_2 < g_3$, so Theorem 24 and Corollary 25 remain
  valid verbatim. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_16911

open Finset

/-! ### 1. Second-order equivalence representatives and orbit multiplicities -/

section SecondOrderEquivReps

private lemma card_image_snd_filter_fst_eq {n r₁ r₂ : ℕ} (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    (Dstar : Finset (ZMod n)) (y : ZMod r₁) :
    ((Dstar.filter (fun z ↦ (T z).1 = y)).image (fun z ↦ (T z).2)).card =
      (Dstar.filter (fun z ↦ (T z).1 = y)).card :=
  Finset.card_image_of_injOn fun _ hz₁ _ hz₂ h₂ ↦
    T.injective (Prod.ext ((Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm) h₂)

private lemma orbitMultiplicity_eq_card_filter_secondOrder {q a b r₂ : ℕ}
    (hq : 2 < q) (ha : 0 < a) (hb : 1 < b)
    [NeZero (q ^ (a * b) - 1)] [NeZero (q ^ a - 1)] [NeZero r₂]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂)
    {Dbar : Finset (ZMod (q ^ (a * b) - 1))}
    (hSuit : IsSuitableRepresentatives q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T
      (secondOrderDualDefiningSet q (a * b)) Dbar)
    {u : ZMod (q ^ (a * b) - 1)} (hu : u ∈ Dbar) :
    orbitMultiplicity q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T Dbar u =
      ((secondOrderDualDefiningSet q (a * b)).filter (fun z ↦ (T z).1 = (T u).1)).card ∧
    (ZMod.cyclotomicCoset (q ^ a - 1) q (T u).1).card *
      orbitMultiplicity q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T Dbar u =
      ∑ v ∈ equivClassO T Dbar u, (ZMod.cyclotomicCoset (q ^ (a * b) - 1) q v).card := by
  have hm : 1 < a * b := by nlinarith
  have hqn : Nat.Coprime q (q ^ (a * b) - 1) := coprime_pow_sub_one (by omega) (by omega)
  have hq₁ : Nat.Coprime q (q ^ a - 1) := coprime_pow_sub_one (by omega) ha
  have hDstar :
      IsCyclotomicCosetClosed q (q ^ (a * b) - 1) (secondOrderDualDefiningSet q (a * b)) :=
    isCyclotomicCosetClosed_secondOrderDualDefiningSet hq hm
  have hfib := card_fiber_eq_orbitMultiplicity hqn hq₁ T hDstar hSuit hu
  rw [card_image_snd_filter_fst_eq] at hfib
  exact ⟨hfib.1.symm, hfib.2⟩

private lemma fst_apply_mul_natCast_pow {n r₁ r₂ : ℕ} (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    (a : ZMod n) (q i : ℕ) :
    (T (a * (q : ZMod n) ^ i)).1 = (T a).1 * (q : ZMod r₁) ^ i := by
  have hk : a * (q : ZMod n) ^ i = (q ^ i) • a := by
    rw [nsmul_eq_mul, mul_comm, Nat.cast_pow]
  rw [hk, map_nsmul]
  simp [nsmul_eq_mul, mul_comm]

private lemma modCast_two_eq {q a b : ℕ} :
    modCast q a (a * b) ⟨b, rfl⟩ (2 : ZMod (q ^ (a * b) - 1)) = 2 := by
  rw [show (2 : ZMod (q ^ (a * b) - 1)) = ((2 : ℕ) : ZMod (q ^ (a * b) - 1)) from rfl,
    modCast_natCast, Nat.cast_ofNat]

/-- For $2 < q$, $0 < a$, and $1 < b$, there exist a suitable set of representatives
$\overline{D^*} \subseteq D^*$ and an equivalence representative set
$\mathcal{U} \subseteq \overline{D^*}$ such that $1 \in \mathcal{U}$ and $2 \in \mathcal{U}$
(and hence $1 \in \overline{D^*}$ and $2 \in \overline{D^*}$). -/
theorem exists_suitable_and_equiv_reps_secondOrder {q a b r₂ : ℕ} (hq : 2 < q) (ha : 0 < a)
    (hb : 1 < b) [NeZero (q ^ (a * b) - 1)] [NeZero (q ^ a - 1)] [NeZero r₂]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂) :
    ∃ Dbar U : Finset (ZMod (q ^ (a * b) - 1)),
      IsSuitableRepresentatives q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T
        (secondOrderDualDefiningSet q (a * b)) Dbar ∧
      IsEquivRepresentatives T Dbar U ∧
      (1 : ZMod (q ^ (a * b) - 1)) ∈ U ∧
      (2 : ZMod (q ^ (a * b) - 1)) ∈ U := by
  classical
  have hm : 1 < a * b := by nlinarith
  have hqn : Nat.Coprime q (q ^ (a * b) - 1) := coprime_pow_sub_one (by omega) (by omega)
  have hq₁ : Nat.Coprime q (q ^ a - 1) := coprime_pow_sub_one (by omega) ha
  have hDstar :
      IsCyclotomicCosetClosed q (q ^ (a * b) - 1) (secondOrderDualDefiningSet q (a * b)) :=
    isCyclotomicCosetClosed_secondOrderDualDefiningSet hq hm
  obtain ⟨Dbar₀, hSuit₀⟩ := exists_isSuitableRepresentatives hqn hq₁ T hDstar
  rw [isSuitableRepresentatives_iff_isCyclotomicCosetRepresentatives_image_fst,
    isCyclotomicCosetRepresentatives_iff, isCyclotomicCosetRepresentatives_iff] at hSuit₀
  obtain ⟨⟨hD₀_sub, hD₀_cov, hD₀_ind⟩, _, hFst₀_cov, hFst₀_ind⟩ := hSuit₀
  obtain ⟨w₁, hw₁, h1w₁⟩ := hD₀_cov 1 (one_mem_secondOrderDualDefiningSet (by omega) hm)
  obtain ⟨w₂, hw₂, h2w₂⟩ := hD₀_cov 2 (two_mem_secondOrderDualDefiningSet hq hm)
  obtain ⟨j₁, hj₁⟩ := ZMod.mem_cyclotomicCoset.mp h1w₁
  obtain ⟨j₂, hj₂⟩ := ZMod.mem_cyclotomicCoset.mp h2w₂
  have hw₁_ne_w₂ : (T w₁).1 ≠ (T w₂).1 := fun heq ↦ by
    have h1_c :
        (T (1 : ZMod (q ^ (a * b) - 1))).1 ∈
          ZMod.cyclotomicCoset (q ^ a - 1) q (T w₁).1 := by
      rw [← image_fst_cyclotomicCoset_eq T w₁]; exact Finset.mem_image_of_mem _ h1w₁
    have h2_c :
        (T (2 : ZMod (q ^ (a * b) - 1))).1 ∈
          ZMod.cyclotomicCoset (q ^ a - 1) q (T w₂).1 := by
      rw [← image_fst_cyclotomicCoset_eq T w₂]; exact Finset.mem_image_of_mem _ h2w₂
    rw [← heq] at h2_c; rw [ZMod.mem_cyclotomicCoset_comm hq₁] at h1_c h2_c
    exact Finset.disjoint_left.mp (disjoint_cyclotomicCoset_fst_one_fst_two hq ha T) h1_c h2_c
  let g : ZMod (q ^ (a * b) - 1) → ZMod (q ^ (a * b) - 1) := fun w ↦
    if (T w).1 = (T w₁).1 then w * (q : ZMod (q ^ (a * b) - 1)) ^ j₁
    else if (T w).1 = (T w₂).1 then w * (q : ZMod (q ^ (a * b) - 1)) ^ j₂ else w
  let φ : ZMod (q ^ a - 1) → ZMod (q ^ a - 1) := fun y ↦
    if y = (T w₁).1 then (T 1).1 else if y = (T w₂).1 then (T 2).1 else y
  have hg_mem_coset : ∀ w, g w ∈ ZMod.cyclotomicCoset (q ^ (a * b) - 1) q w := fun w ↦ by
    dsimp only [g]; split_ifs <;>
      [exact ZMod.mul_pow_mem_cyclotomicCoset (ZMod.self_mem_cyclotomicCoset _ q w) j₁;
       exact ZMod.mul_pow_mem_cyclotomicCoset (ZMod.self_mem_cyclotomicCoset _ q w) j₂;
       exact ZMod.self_mem_cyclotomicCoset _ q w]
  have hg_coset_eq : ∀ w, ZMod.cyclotomicCoset (q ^ (a * b) - 1) q (g w) =
      ZMod.cyclotomicCoset (q ^ (a * b) - 1) q w := fun w ↦
    ZMod.cyclotomicCoset_eq_of_mem hqn (hg_mem_coset w)
  have hg_fst_coset_eq : ∀ w, ZMod.cyclotomicCoset (q ^ a - 1) q (T (g w)).1 =
      ZMod.cyclotomicCoset (q ^ a - 1) q (T w).1 := fun w ↦ by
    rw [← image_fst_cyclotomicCoset_eq T (g w), ← image_fst_cyclotomicCoset_eq T w, hg_coset_eq w]
  have hg_fst_eq_φ : ∀ w, (T (g w)).1 = φ (T w).1 := fun w ↦ by
    dsimp only [g, φ]; split_ifs with h1 h2
    · rw [fst_apply_mul_natCast_pow, h1, ← fst_apply_mul_natCast_pow, ← hj₁]
    · rw [fst_apply_mul_natCast_pow, h2, ← fst_apply_mul_natCast_pow, ← hj₂]
    · rfl
  let Dbar := Dbar₀.image g
  have h1_Dbar : (1 : ZMod (q ^ (a * b) - 1)) ∈ Dbar := by
    have hgw₁ : g w₁ = 1 := by simp [g, ← hj₁]
    exact hgw₁ ▸ Finset.mem_image_of_mem g hw₁
  have h2_Dbar : (2 : ZMod (q ^ (a * b) - 1)) ∈ Dbar := by
    have hgw₂ : g w₂ = 2 := by simp [g, hw₁_ne_w₂.symm, ← hj₂]
    exact hgw₂ ▸ Finset.mem_image_of_mem g hw₂
  have hSuit : IsSuitableRepresentatives q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T
      (secondOrderDualDefiningSet q (a * b)) Dbar := by
    rw [isSuitableRepresentatives_iff_isCyclotomicCosetRepresentatives_image_fst,
      isCyclotomicCosetRepresentatives_iff, isCyclotomicCosetRepresentatives_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · intro x hx; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      exact isCyclotomicCosetClosed_iff_cyclotomicCoset_subset.mp hDstar w (hD₀_sub hw)
        (hg_mem_coset w)
    · intro x hx; obtain ⟨w, hw, hxw⟩ := hD₀_cov x hx
      exact ⟨g w, Finset.mem_image_of_mem g hw, by rwa [hg_coset_eq w]⟩
    · intro x hx y hy hxy
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hy
      rw [hg_coset_eq u₂] at hxy
      have hu₁₂ : u₁ ∈ ZMod.cyclotomicCoset (q ^ (a * b) - 1) q u₂ := by
        have heq : ZMod.cyclotomicCoset (q ^ (a * b) - 1) q u₁ =
            ZMod.cyclotomicCoset (q ^ (a * b) - 1) q u₂ :=
          (hg_coset_eq u₁).symm.trans (ZMod.cyclotomicCoset_eq_of_mem hqn hxy)
        exact heq ▸ ZMod.self_mem_cyclotomicCoset _ q u₁
      rw [hD₀_ind u₁ hu₁ u₂ hu₂ hu₁₂]
    · intro a₁ ha₁; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha₁
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image_of_mem _
        (isCyclotomicCosetClosed_iff_cyclotomicCoset_subset.mp hDstar w (hD₀_sub hw)
          (hg_mem_coset w))
    · intro a₁ ha₁; obtain ⟨u₁, hu₁, hau₁⟩ := hFst₀_cov a₁ ha₁
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu₁
      exact ⟨(T (g w)).1, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem g hw),
        by rwa [hg_fst_coset_eq w]⟩
    · intro a₁ ha₁ b₁ hb₁ hab
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha₁
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb₁
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hy
      rw [hg_fst_coset_eq u₂] at hab
      have hu₁₂ : (T u₁).1 ∈ ZMod.cyclotomicCoset (q ^ a - 1) q (T u₂).1 := by
        have heq : ZMod.cyclotomicCoset (q ^ a - 1) q (T u₁).1 =
            ZMod.cyclotomicCoset (q ^ a - 1) q (T u₂).1 :=
          (hg_fst_coset_eq u₁).symm.trans (ZMod.cyclotomicCoset_eq_of_mem hq₁ hab)
        exact heq ▸ ZMod.self_mem_cyclotomicCoset _ q (T u₁).1
      have heq := hFst₀_ind (T u₁).1 (Finset.mem_image_of_mem _ hu₁)
        (T u₂).1 (Finset.mem_image_of_mem _ hu₂) hu₁₂
      rw [hg_fst_eq_φ u₁, hg_fst_eq_φ u₂, heq]
  obtain ⟨U₀, hU₀⟩ := exists_isEquivRepresentatives T Dbar
  obtain ⟨hU₀_sub, hU₀_cov, hU₀_ind⟩ := isEquivRepresentatives_iff.mp hU₀
  have h12_ne : (T (1 : ZMod (q ^ (a * b) - 1))).1 ≠ (T (2 : ZMod (q ^ (a * b) - 1))).1 :=
    fst_one_ne_fst_two hq ha T
  let h : ZMod (q ^ (a * b) - 1) → ZMod (q ^ (a * b) - 1) := fun u ↦
    if (T u).1 = (T 1).1 then 1 else if (T u).1 = (T 2).1 then 2 else u
  have hh_mem : ∀ u ∈ U₀, h u ∈ Dbar := fun u hu ↦ by
    dsimp only [h]; split_ifs <;> [exact h1_Dbar; exact h2_Dbar; exact hU₀_sub hu]
  have hh_fst : ∀ u, (T (h u)).1 = (T u).1 := fun u ↦ by
    dsimp only [h]; split_ifs with h1 h2 <;> [exact h1.symm; exact h2.symm; rfl]
  refine ⟨Dbar, U₀.image h, hSuit, isEquivRepresentatives_iff.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; exact hh_mem u hu
  · intro a ha; obtain ⟨u, hu, hau⟩ := hU₀_cov a ha
    exact ⟨h u, Finset.mem_image_of_mem h hu, hau.trans (hh_fst u).symm⟩
  · intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    rw [hh_fst u, hh_fst v] at hxy; rw [hU₀_ind u hu v hv hxy]
  · obtain ⟨u, hu, h1u⟩ := hU₀_cov 1 h1_Dbar
    have hhu : h u = 1 := by simp [h, h1u.symm]
    exact hhu ▸ Finset.mem_image_of_mem h hu
  · obtain ⟨u, hu, h2u⟩ := hU₀_cov 2 h2_Dbar
    have hhu : h u = 2 := by simp [h, h2u.symm, h12_ne.symm]
    exact hhu ▸ Finset.mem_image_of_mem h hu

/-- For any suitable set of representatives $\overline{D^*}$ of $D^*$ containing $1$, the
equivalence class $\mathcal{O}(1)$ is $\{1\}$ and its orbit multiplicity is $M(1) = b$. -/
theorem equivClassO_one_secondOrder {q a b r₂ : ℕ} (hq : 2 < q) (ha : 0 < a) (hb : 1 < b)
    [NeZero (q ^ (a * b) - 1)] [NeZero (q ^ a - 1)] [NeZero r₂]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂)
    {Dbar : Finset (ZMod (q ^ (a * b) - 1))}
    (hSuit : IsSuitableRepresentatives q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T
      (secondOrderDualDefiningSet q (a * b)) Dbar)
    (h1 : (1 : ZMod (q ^ (a * b) - 1)) ∈ Dbar) :
    equivClassO T Dbar 1 = {1} ∧
      orbitMultiplicity q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T Dbar 1 = b := by
  have hSuit' := hSuit
  rw [isSuitableRepresentatives_iff_isCyclotomicCosetRepresentatives_image_fst,
    isCyclotomicCosetRepresentatives_iff, isCyclotomicCosetRepresentatives_iff] at hSuit
  obtain ⟨⟨hDbar_sub, _, hDbar_ind⟩, _⟩ := hSuit
  refine ⟨Finset.Subset.antisymm (fun v hv ↦ ?_)
    (Finset.singleton_subset_iff.mpr (self_mem_equivClassO T h1)), ?_⟩
  · rw [Finset.mem_singleton]
    obtain ⟨hvDbar, hv1⟩ := mem_equivClassO_iff.mp hv
    have hv_mod : modCast q a (a * b) ⟨b, rfl⟩ v = 1 := by
      have h := (fst_apply_eq_iff_modCast_eq T v 1).mp hv1; rwa [map_one] at h
    have hv_filter : v ∈ (secondOrderDualDefiningSet q (a * b)).filter
        (fun z ↦ modCast q a (a * b) ⟨b, rfl⟩ z = 1) :=
      Finset.mem_filter.mpr ⟨hDbar_sub hvDbar, hv_mod⟩
    rw [filter_secondOrderDualDefiningSet_modCast_eq_of_mem_cyclotomicCoset_one hq ha hb
      (ZMod.self_mem_cyclotomicCoset _ q 1)] at hv_filter
    have hv_coset : v ∈ ZMod.cyclotomicCoset (q ^ (a * b) - 1) q 1 := by
      rw [cyclotomicCoset_one_eq_weightOneSet (by omega) (Nat.mul_pos ha (by omega))]
      exact (Finset.mem_filter.mp hv_filter).1
    exact hDbar_ind v hvDbar 1 h1 hv_coset
  · rw [(orbitMultiplicity_eq_card_filter_secondOrder hq ha hb T hSuit' h1).1,
      card_filter_secondOrderDualDefiningSet_fst_eq_fst_one hq ha hb T]

/-- For any suitable set of representatives $\overline{D^*}$ of $D^*$ containing $2$, the orbit
multiplicity of $2$ is $M(2) = b(b + 1)/2$ and
$\sum_{v \in \mathcal{O}(2)} |C_n(v)| = a \cdot b(b + 1)/2$. -/
theorem orbitMultiplicity_two_secondOrder {q a b r₂ : ℕ} (hq : 2 < q) (ha : 0 < a) (hb : 1 < b)
    [NeZero (q ^ (a * b) - 1)] [NeZero (q ^ a - 1)] [NeZero r₂]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂)
    {Dbar : Finset (ZMod (q ^ (a * b) - 1))}
    (hSuit : IsSuitableRepresentatives q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T
      (secondOrderDualDefiningSet q (a * b)) Dbar)
    (h2 : (2 : ZMod (q ^ (a * b) - 1)) ∈ Dbar) :
    orbitMultiplicity q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T Dbar 2 = b * (b + 1) / 2 ∧
      ∑ v ∈ equivClassO T Dbar 2, (ZMod.cyclotomicCoset (q ^ (a * b) - 1) q v).card =
        a * (b * (b + 1) / 2) := by
  have hfib := orbitMultiplicity_eq_card_filter_secondOrder hq ha hb T hSuit h2
  have hM2 : orbitMultiplicity q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T Dbar 2 = b * (b + 1) / 2 := by
    rw [hfib.1, card_filter_secondOrderDualDefiningSet_fst_eq_fst_two hq ha hb T]
  exact ⟨hM2, by rw [← hfib.2, card_cyclotomicCoset_fst_two hq ha T, hM2]⟩

/-- For $2 < q$, $0 < a$, and $1 < b$, any suitable set of representatives $\overline{D^*}$ of
$D^*$ containing $2$ satisfies $1 < |\mathcal{O}(2)|$ and $\mathcal{O}(2) \neq \{2\}$ (because
elements of $B_2(a b)$ with $i \equiv j \pmod a$ reduce into $C_{r_1}(2)$, contributing
$a \cdot b(b - 1)/2 > 0$ additional elements beyond $|C_n(2)| = a b$). -/
theorem one_lt_card_equivClassO_two_secondOrder {q a b r₂ : ℕ} (hq : 2 < q) (ha : 0 < a)
    (hb : 1 < b) [NeZero (q ^ (a * b) - 1)] [NeZero (q ^ a - 1)] [NeZero r₂]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂)
    {Dbar : Finset (ZMod (q ^ (a * b) - 1))}
    (hSuit : IsSuitableRepresentatives q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T
      (secondOrderDualDefiningSet q (a * b)) Dbar)
    (h2 : (2 : ZMod (q ^ (a * b) - 1)) ∈ Dbar) :
    1 < (equivClassO T Dbar 2).card ∧
      equivClassO T Dbar 2 ≠ ({2} : Finset (ZMod (q ^ (a * b) - 1))) := by
  have hne : equivClassO T Dbar 2 ≠ {2} := fun heq ↦ by
    have hsum := (orbitMultiplicity_two_secondOrder hq ha hb T hSuit h2).2
    rw [heq, Finset.sum_singleton, card_cyclotomicCoset_two_pow_sub_one hq
      (Nat.mul_pos ha (by omega))] at hsum
    have hlt_b : b < b * (b + 1) / 2 := by
      have : 2 * b + 2 ≤ b * (b + 1) := by nlinarith
      omega
    have := Nat.mul_lt_mul_of_pos_left hlt_b ha; omega
  refine ⟨?_, hne⟩
  have hpos : 0 < (equivClassO T Dbar 2).card :=
    Finset.card_pos.mpr ⟨2, self_mem_equivClassO T h2⟩
  by_contra! hle
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : (equivClassO T Dbar 2).card = 1)
  have h2x : (2 : ZMod (q ^ (a * b) - 1)) = x :=
    Finset.mem_singleton.mp (hx ▸ self_mem_equivClassO T h2)
  exact hne (h2x ▸ hx)

/-- For any suitable set of representatives $\overline{D^*}$ of $D^*$ and any $u \in
\overline{D^*}$ whose reduction modulo $q^a - 1$ lies in $B_2(a)$ (equivalently,
$(T u)_1 \neq (T 1)_1$ and $(T u)_1 \neq (T 2)_1$ when $1, 2 \in \overline{D^*}$), the orbit
multiplicity is $M(u) = b^2$. -/
theorem orbitMultiplicity_of_ne_one_ne_two_secondOrder {q a b r₂ : ℕ} (hq : 2 < q) (ha : 0 < a)
    (hb : 1 < b) [NeZero (q ^ (a * b) - 1)] [NeZero (q ^ a - 1)] [NeZero r₂]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂)
    {Dbar : Finset (ZMod (q ^ (a * b) - 1))}
    (hSuit : IsSuitableRepresentatives q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T
      (secondOrderDualDefiningSet q (a * b)) Dbar)
    (h1 : (1 : ZMod (q ^ (a * b) - 1)) ∈ Dbar) (h2 : (2 : ZMod (q ^ (a * b) - 1)) ∈ Dbar)
    {u : ZMod (q ^ (a * b) - 1)} (hu : u ∈ Dbar)
    (hu1 : (T u).1 ≠ (T 1).1) (hu2 : (T u).1 ≠ (T 2).1) :
    orbitMultiplicity q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T Dbar u = b ^ 2 := by
  have hSuit' := hSuit
  rw [isSuitableRepresentatives_iff_isCyclotomicCosetRepresentatives_image_fst,
    isCyclotomicCosetRepresentatives_iff, isCyclotomicCosetRepresentatives_iff] at hSuit'
  obtain ⟨⟨hDbar_sub, _, _⟩, _, _, hFst_ind⟩ := hSuit'
  have hu_img : modCast q a (a * b) ⟨b, rfl⟩ u ∈
      (secondOrderDualDefiningSet q (a * b)).image (modCast q a (a * b) ⟨b, rfl⟩) :=
    Finset.mem_image_of_mem _ (hDbar_sub hu)
  rw [image_modCast_secondOrderDualDefiningSet_eq hq ha hb, Finset.mem_union,
    Finset.mem_union] at hu_img
  have hnot1 : modCast q a (a * b) ⟨b, rfl⟩ u ∉ ZMod.cyclotomicCoset (q ^ a - 1) q 1 :=
    fun hmem1 ↦
      hu1 (hFst_ind (T u).1 (Finset.mem_image_of_mem _ hu) (T 1).1 (Finset.mem_image_of_mem _ h1)
        (by rwa [fst_apply_mem_cyclotomicCoset_fst_apply_iff T u 1, map_one]))
  have hnot2 : modCast q a (a * b) ⟨b, rfl⟩ u ∉ ZMod.cyclotomicCoset (q ^ a - 1) q 2 :=
    fun hmem2 ↦
      hu2 (hFst_ind (T u).1 (Finset.mem_image_of_mem _ hu) (T 2).1 (Finset.mem_image_of_mem _ h2)
        (by rwa [fst_apply_mem_cyclotomicCoset_fst_apply_iff T u 2, modCast_two_eq]))
  have hu_B2 : modCast q a (a * b) ⟨b, rfl⟩ u ∈ weightTwoB2 q a := by
    rcases hu_img with (h | h) | h
    · exact False.elim (hnot1 h)
    · exact False.elim (hnot2 h)
    · exact h
  rw [(orbitMultiplicity_eq_card_filter_secondOrder hq ha hb T hSuit hu).1,
    card_filter_secondOrderDualDefiningSet_fst_eq_of_mem_weightTwoB2 hq ha hb T hu_B2]

/-- On parameters $(q, m, n, r_1, r_2, a, b) = (5, 3, 124, 4, 31, 1, 3)$, for every additive
isomorphism $T : \mathbb{Z}_{124} \simeq_+ \mathbb{Z}_4 \times \mathbb{Z}_{31}$ and every
suitable set of representatives $\overline{D^*}$ of `secondOrderDualDefiningSet 5 3` containing
$2$, $\mathcal{O}(2) \neq \{2\}$ and $M(2) = 6$. -/
theorem counterexample_prop22_part3_example28 (T : ZMod 124 ≃+ ZMod 4 × ZMod 31)
    {Dbar : Finset (ZMod 124)}
    (hSuit : IsSuitableRepresentatives 5 124 4 31 T (secondOrderDualDefiningSet 5 3) Dbar)
    (h2 : (2 : ZMod 124) ∈ Dbar) :
    equivClassO T Dbar 2 ≠ ({2} : Finset (ZMod 124)) ∧
      orbitMultiplicity 5 124 4 31 T Dbar 2 = 6 := by
  have : NeZero (5 ^ (1 * 3) - 1) := ⟨by decide⟩
  have : NeZero (5 ^ 1 - 1) := ⟨by decide⟩
  exact ⟨(one_lt_card_equivClassO_two_secondOrder (q := 5) (a := 1) (b := 3) (r₂ := 31)
      (by decide) (by decide) (by decide) T hSuit h2).2,
    (orbitMultiplicity_two_secondOrder (q := 5) (a := 1) (b := 3) (r₂ := 31)
      (by decide) (by decide) (by decide) T hSuit h2).1⟩

/-- Non-vacuity of `counterexample_prop22_part3_example28`: the CRT isomorphism
$T : \mathbb{Z}_{124} \simeq_+ \mathbb{Z}_4 \times \mathbb{Z}_{31}$ and a suitable set of
representatives $\overline{D^*}$ with $1, 2 \in \overline{D^*}$ genuinely exist, yielding
$\mathcal{O}(2) \neq \{2\}$ and $M(2) = 6$. -/
theorem exists_counterexample_prop22_part3_example28 :
    ∃ (T : ZMod 124 ≃+ ZMod 4 × ZMod 31) (Dbar : Finset (ZMod 124)),
      IsSuitableRepresentatives 5 124 4 31 T (secondOrderDualDefiningSet 5 3) Dbar ∧
      (2 : ZMod 124) ∈ Dbar ∧
      equivClassO T Dbar 2 ≠ ({2} : Finset (ZMod 124)) ∧
      orbitMultiplicity 5 124 4 31 T Dbar 2 = 6 := by
  have : NeZero (5 ^ (1 * 3) - 1) := ⟨by decide⟩
  have : NeZero (5 ^ 1 - 1) := ⟨by decide⟩
  let T : ZMod 124 ≃+ ZMod 4 × ZMod 31 :=
    (ZMod.chineseRemainder (by decide : Nat.Coprime 4 31)).toAddEquiv
  obtain ⟨Dbar, U, hSuit, hU, _, h2U⟩ :=
    exists_suitable_and_equiv_reps_secondOrder (q := 5) (a := 1) (b := 3) (r₂ := 31)
      (by decide) (by decide) (by decide) T
  have h2D : (2 : ZMod 124) ∈ Dbar := (isEquivRepresentatives_iff.mp hU).1 h2U
  exact ⟨T, Dbar, hSuit, h2D, counterexample_prop22_part3_example28 T hSuit h2D⟩

end SecondOrderEquivReps

/-! ### 2. Cardinality of $\mathcal{U}$ and total orbit width -/

section SecondOrderOrbitCount

private lemma isCyclotomicCosetRepresentatives_image_modCast_of_suitable_and_equiv
    {q a b r₂ : ℕ} [NeZero (q ^ (a * b) - 1)] [NeZero (q ^ a - 1)] [NeZero r₂]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂)
    {Dstar Dbar U : Finset (ZMod (q ^ (a * b) - 1))}
    (hSuit : IsSuitableRepresentatives q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T Dstar Dbar)
    (hU : IsEquivRepresentatives T Dbar U) :
    IsCyclotomicCosetRepresentatives q (q ^ a - 1)
      (Dstar.image (modCast q a (a * b) ⟨b, rfl⟩))
      (U.image (modCast q a (a * b) ⟨b, rfl⟩)) ∧
    Set.InjOn (modCast q a (a * b) ⟨b, rfl⟩) (U : Set (ZMod (q ^ (a * b) - 1))) := by
  rw [isSuitableRepresentatives_iff_isCyclotomicCosetRepresentatives_image_fst,
    isCyclotomicCosetRepresentatives_iff, isCyclotomicCosetRepresentatives_iff] at hSuit
  obtain ⟨_, hFst_sub, hFst_cov, hFst_ind⟩ := hSuit
  obtain ⟨hU_sub, hU_cov, hU_ind⟩ := isEquivRepresentatives_iff.mp hU
  rw [isCyclotomicCosetRepresentatives_iff]
  refine ⟨⟨?_, ?_, ?_⟩, fun u₁ hu₁ u₂ hu₂ hmod ↦
    hU_ind u₁ hu₁ u₂ hu₂ ((fst_apply_eq_iff_modCast_eq T u₁ u₂).mpr hmod)⟩
  · intro y hy; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z, hz, hzu⟩ := Finset.mem_image.mp (hFst_sub (Finset.mem_image_of_mem _ (hU_sub hu)))
    exact Finset.mem_image.mpr ⟨z, hz, (fst_apply_eq_iff_modCast_eq T z u).mp hzu⟩
  · intro x hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y₁, hy₁, hzy₁⟩ := hFst_cov (T z).1 (Finset.mem_image_of_mem _ hz)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨u, hu, hvu⟩ := hU_cov v hv
    refine ⟨modCast q a (a * b) ⟨b, rfl⟩ u, Finset.mem_image_of_mem _ hu, ?_⟩
    rwa [← fst_apply_mem_cyclotomicCoset_fst_apply_iff T z u, ← hvu]
  · intro x hx y hy hxy
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hy
    rw [← fst_apply_mem_cyclotomicCoset_fst_apply_iff T u₁ u₂] at hxy
    exact (fst_apply_eq_iff_modCast_eq T u₁ u₂).mp (hFst_ind (T u₁).1
      (Finset.mem_image_of_mem _ (hU_sub hu₁)) (T u₂).1 (Finset.mem_image_of_mem _ (hU_sub hu₂))
      hxy)

private lemma image_cyclotomicCoset_eq_of_isCyclotomicCosetRepresentatives {q r : ℕ} [NeZero r]
    (hq : Nat.Coprime q r) {S Sbar : Finset (ZMod r)}
    (h : IsCyclotomicCosetRepresentatives q r S Sbar) :
    Sbar.image (ZMod.cyclotomicCoset r q) = S.image (ZMod.cyclotomicCoset r q) ∧
      Sbar.card = (S.image (ZMod.cyclotomicCoset r q)).card := by
  obtain ⟨hsub, hcov, hind⟩ := isCyclotomicCosetRepresentatives_iff.mp h
  have himg : Sbar.image (ZMod.cyclotomicCoset r q) = S.image (ZMod.cyclotomicCoset r q) := by
    refine Finset.Subset.antisymm (Finset.image_subset_image hsub) fun C hC ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨y, hy, hxy⟩ := hcov x hx
    exact Finset.mem_image.mpr ⟨y, hy, (ZMod.cyclotomicCoset_eq_of_mem hq hxy).symm⟩
  refine ⟨himg, ?_⟩
  rw [← himg, Finset.card_image_of_injOn]
  exact fun x hx y hy hxy ↦ hind x hx y hy (hxy ▸ ZMod.self_mem_cyclotomicCoset r q x)

/-- For $2 < q$, $0 < a$, $1 < b$, any suitable set of representatives $\overline{D^*}$ of $D^*$,
and any equivalence representative set $\mathcal{U}$ of $\overline{D^*}$, one has
$|\mathcal{U}| = 2 + \lfloor a / 2 \rfloor$. -/
theorem card_equivRepresentatives_secondOrder {q a b r₂ : ℕ} (hq : 2 < q) (ha : 0 < a) (hb : 1 < b)
    [NeZero (q ^ (a * b) - 1)] [NeZero (q ^ a - 1)] [NeZero r₂]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂)
    {Dbar U : Finset (ZMod (q ^ (a * b) - 1))}
    (hSuit : IsSuitableRepresentatives q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T
      (secondOrderDualDefiningSet q (a * b)) Dbar)
    (hU : IsEquivRepresentatives T Dbar U) :
    U.card = 2 + a / 2 := by
  have hq₁ : Nat.Coprime q (q ^ a - 1) := coprime_pow_sub_one (by omega) ha
  obtain ⟨hRep, hInj⟩ :=
    isCyclotomicCosetRepresentatives_image_modCast_of_suitable_and_equiv T hSuit hU
  rw [← Finset.card_image_of_injOn hInj,
    (image_cyclotomicCoset_eq_of_isCyclotomicCosetRepresentatives hq₁ hRep).2,
    image_modCast_secondOrderDualDefiningSet_eq hq ha hb]
  have hC1 :
      (ZMod.cyclotomicCoset (q ^ a - 1) q 1).image (ZMod.cyclotomicCoset (q ^ a - 1) q) =
        {ZMod.cyclotomicCoset (q ^ a - 1) q 1} := by
    ext C; simp only [Finset.mem_image, Finset.mem_singleton]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact ZMod.cyclotomicCoset_eq_of_mem hq₁ hx,
      fun h ↦ ⟨1, ZMod.self_mem_cyclotomicCoset (q ^ a - 1) q 1, h.symm⟩⟩
  have hC2 :
      (ZMod.cyclotomicCoset (q ^ a - 1) q 2).image (ZMod.cyclotomicCoset (q ^ a - 1) q) =
        {ZMod.cyclotomicCoset (q ^ a - 1) q 2} := by
    ext C; simp only [Finset.mem_image, Finset.mem_singleton]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact ZMod.cyclotomicCoset_eq_of_mem hq₁ hx,
      fun h ↦ ⟨2, ZMod.self_mem_cyclotomicCoset (q ^ a - 1) q 2, h.symm⟩⟩
  have hCB2 :
      (weightTwoB2 q a).image (ZMod.cyclotomicCoset (q ^ a - 1) q) =
        weightTwoB2Orbits q a := by
    rw [weightTwoB2Orbits_def]
  rw [Finset.image_union, Finset.image_union, hC1, hC2, hCB2]
  have hnot1B2 : ZMod.cyclotomicCoset (q ^ a - 1) q 1 ∉ weightTwoB2Orbits q a := fun hmem ↦ by
    rw [weightTwoB2Orbits_def] at hmem
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hmem
    exact Finset.disjoint_left.mp (disjoint_weightTwoB2_cyclotomicCoset_one hq ha) hx
      (heq ▸ ZMod.self_mem_cyclotomicCoset (q ^ a - 1) q x)
  have hnot2B2 : ZMod.cyclotomicCoset (q ^ a - 1) q 2 ∉ weightTwoB2Orbits q a := fun hmem ↦ by
    rw [weightTwoB2Orbits_def] at hmem
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hmem
    exact Finset.disjoint_left.mp (disjoint_weightTwoB2_cyclotomicCoset_two hq ha) hx
      (heq ▸ ZMod.self_mem_cyclotomicCoset (q ^ a - 1) q x)
  have hnot1_ins :
      ZMod.cyclotomicCoset (q ^ a - 1) q 1 ∉
        insert (ZMod.cyclotomicCoset (q ^ a - 1) q 2) (weightTwoB2Orbits q a) := by
    rw [Finset.mem_insert, not_or]; exact ⟨cyclotomicCoset_one_ne_two_pow_sub_one hq ha, hnot1B2⟩
  rw [Finset.union_assoc, Finset.singleton_union, Finset.singleton_union,
    Finset.card_insert_of_notMem hnot1_ins,
    Finset.card_insert_of_notMem hnot2B2, card_weightTwoB2Orbits hq ha]
  omega

/-- For any suitable set of representatives $\overline{D^*}$ of $D^*$ and any equivalence
representative set $\mathcal{U}$ of $\overline{D^*}$, the total sum of $|C_{r_1}((T u)_1)|$ over
$u \in \mathcal{U}$ is $a + a + a(a - 1)/2$. -/
theorem sum_card_cyclotomicCoset_equivRepresentatives_secondOrder {q a b r₂ : ℕ}
    (hq : 2 < q) (ha : 0 < a) (hb : 1 < b)
    [NeZero (q ^ (a * b) - 1)] [NeZero (q ^ a - 1)] [NeZero r₂]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂)
    {Dbar U : Finset (ZMod (q ^ (a * b) - 1))}
    (hSuit : IsSuitableRepresentatives q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T
      (secondOrderDualDefiningSet q (a * b)) Dbar)
    (hU : IsEquivRepresentatives T Dbar U) :
    ∑ u ∈ U, (ZMod.cyclotomicCoset (q ^ a - 1) q (T u).1).card = a + a + a * (a - 1) / 2 := by
  have hq₁ : Nat.Coprime q (q ^ a - 1) := coprime_pow_sub_one (by omega) ha
  obtain ⟨hRep, hInj⟩ :=
    isCyclotomicCosetRepresentatives_image_modCast_of_suitable_and_equiv T hSuit hU
  obtain ⟨hsub, hcov, hind⟩ := isCyclotomicCosetRepresentatives_iff.mp hRep
  simp_rw [card_cyclotomicCoset_fst_apply T]
  rw [← Finset.sum_image (f := fun y ↦ (ZMod.cyclotomicCoset (q ^ a - 1) q y).card) hInj]
  have hbiUnion :
      (U.image (modCast q a (a * b) ⟨b, rfl⟩)).biUnion (ZMod.cyclotomicCoset (q ^ a - 1) q) =
        (secondOrderDualDefiningSet q (a * b)).image (modCast q a (a * b) ⟨b, rfl⟩) := by
    have hm : 1 < a * b := by nlinarith
    have hDstar := isCyclotomicCosetClosed_secondOrderDualDefiningSet hq hm
    ext x; simp only [Finset.mem_biUnion]
    refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ hcov x hx⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hsub hy)
    obtain ⟨k, rfl⟩ := ZMod.mem_cyclotomicCoset.mp hxy
    refine Finset.mem_image.mpr ⟨z * (q : ZMod (q ^ (a * b) - 1)) ^ k,
      isCyclotomicCosetClosed_iff_cyclotomicCoset_subset.mp hDstar z hz
        (ZMod.mul_pow_mem_cyclotomicCoset (ZMod.self_mem_cyclotomicCoset _ q z) k), ?_⟩
    simp
  have hdisj : Set.PairwiseDisjoint
      (U.image (modCast q a (a * b) ⟨b, rfl⟩) : Set (ZMod (q ^ a - 1)))
      (ZMod.cyclotomicCoset (q ^ a - 1) q) := fun x hx y hy hne ↦
    (ZMod.cyclotomicCoset_eq_or_disjoint hq₁ x y).resolve_left fun heq ↦
      hne (hind x hx y hy (heq ▸ ZMod.self_mem_cyclotomicCoset (q ^ a - 1) q x))
  rw [← Finset.card_biUnion hdisj, hbiUnion, image_modCast_secondOrderDualDefiningSet_eq hq ha hb,
    Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint (disjoint_cyclotomicCoset_one_two_pow_sub_one hq ha),
    card_cyclotomicCoset_one_pow_sub_one (by omega) ha,
    card_cyclotomicCoset_two_pow_sub_one hq ha, card_weightTwoB2 hq]
  rw [Finset.disjoint_union_left]
  exact ⟨(disjoint_weightTwoB2_cyclotomicCoset_one hq ha).symm,
    (disjoint_weightTwoB2_cyclotomicCoset_two hq ha).symm⟩

/-- When $1 \in \mathcal{U}$ and $2 \in \mathcal{U}$, the sum of $|C_{r_1}((T u)_1)|$ over
$u \in \mathcal{U} \setminus \{1, 2\}$ is $a(a - 1)/2$. -/
theorem sum_card_cyclotomicCoset_equivRepresentatives_other_secondOrder {q a b r₂ : ℕ}
    (hq : 2 < q) (ha : 0 < a) (hb : 1 < b)
    [NeZero (q ^ (a * b) - 1)] [NeZero (q ^ a - 1)] [NeZero r₂]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂)
    {Dbar U : Finset (ZMod (q ^ (a * b) - 1))}
    (hSuit : IsSuitableRepresentatives q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T
      (secondOrderDualDefiningSet q (a * b)) Dbar)
    (hU : IsEquivRepresentatives T Dbar U)
    (h1 : (1 : ZMod (q ^ (a * b) - 1)) ∈ U)
    (h2 : (2 : ZMod (q ^ (a * b) - 1)) ∈ U) :
    ∑ u ∈ (U.erase 1).erase 2, (ZMod.cyclotomicCoset (q ^ a - 1) q (T u).1).card =
      a * (a - 1) / 2 := by
  have h12 : (2 : ZMod (q ^ (a * b) - 1)) ≠ 1 := fun h ↦
    fst_one_ne_fst_two hq ha T (congrArg (fun z ↦ (T z).1) h.symm)
  have h2_erase : (2 : ZMod (q ^ (a * b) - 1)) ∈ U.erase 1 :=
    Finset.mem_erase.mpr ⟨h12, h2⟩
  have htot := sum_card_cyclotomicCoset_equivRepresentatives_secondOrder hq ha hb T hSuit hU
  rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2_erase,
    card_cyclotomicCoset_fst_one_pow_sub_one (by omega) ha T,
    card_cyclotomicCoset_fst_two hq ha T] at htot
  omega

end SecondOrderOrbitCount

end Papers.arxiv_2401_16911
