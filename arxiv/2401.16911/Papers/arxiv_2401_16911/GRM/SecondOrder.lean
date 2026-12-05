module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José Joaquín Bernal, "Generalized Reed-Muller codes: A new construction of information sets",
   arXiv:2401.16911 (v1), https://arxiv.org/abs/2401.16911. Original paper copyright (c) 2024
   José Joaquín Bernal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2401_16911.GRM.SecondOrderReps
public import Papers.arxiv_2401_16911.GRM.ParityDuality

/-!
# Information Sets for Second-Order Generalized Reed-Muller Codes

Final part of Section V.B (*Second-order GRM codes*, `main.tex` lines 461–507) of José Joaquín
Bernal, *"Generalized Reed-Muller codes: A new construction of information sets"*
(`arXiv:2401.16911v1`):

* **Theorem 24** (`\label{main2order}`, `main.tex` lines 461–501):
  `secondOrderGamma1`, `secondOrderGamma2`, `secondOrderGamma3`, `secondOrderCheckDiagram`,
  `abelianCheckPositions_secondOrder`, `isCheckPositions_secondOrder`, and
  `isCheckPositions_puncturedGRMCode_dual_secondOrder`.
* **Corollary 25** (`\label{corolario2order}`, `main.tex` lines 505–507):
  `isCheckPositions_parityExtension_secondOrder`,
  `isInformationSet_parityExtension_secondOrder_compl`,
  `isInformationSet_grmCode_secondOrder`, `isInformationSet_grmCode_dual_secondOrder`, and
  literal-$E$ companions `*_field`.

## Main declarations

* `Papers.«arxiv-2401.16911».secondOrderGamma1`, `Papers.«arxiv-2401.16911».secondOrderGamma2`,
  `Papers.«arxiv-2401.16911».secondOrderGamma3`,
  `Papers.«arxiv-2401.16911».secondOrderCheckDiagram`,
  `Papers.«arxiv-2401.16911».isCheckPositions_puncturedGRMCode_dual_secondOrder`,
  `Papers.«arxiv-2401.16911».isInformationSet_grmCode_secondOrder`,
  `Papers.«arxiv-2401.16911».isInformationSet_grmCode_dual_secondOrder`,
  `Papers.«arxiv-2401.16911».isInformationSet_grmCode_secondOrder_field`,
  `Papers.«arxiv-2401.16911».isInformationSet_grmCode_dual_secondOrder_field`.

## Source correspondence

* `main.tex`: Theorem 24 (`\label{main2order}`, lines 461–501)
  and Corollary 25 (`\label{corolario2order}`, lines 505–507).

## Formalization Notes

* In the proof of Theorem 24 (`main.tex` lines 483–491), the text cites Proposition 22(3) with
  $1$ and $2$ exchanged ($M(1) = b(b + 1)/2$ and $M(2) = b$, as in the binary case $q = 2$).
  Because $|C_{r_1}(1)| = |C_{r_1}(2)| = a$, exchanging $1$ and $2$ leaves the sorted
  multiplicities $f_1 > f_2 > f_3$ and cumulative widths $g_1 < g_2 < g_3$ unchanged, so
  Theorem 24 and Corollary 25 hold verbatim. See `GRM/SecondOrderReps.lean` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_16911

open Finset

/-! ### 1. Second-order check diagram and information sets -/

section SecondOrderCheckAndInfoSets

private lemma isCyclotomicCosetRepresentatives_image_modCast_of_suitable_and_equiv'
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

private lemma orbitMultiplicity_eq_card_filter_secondOrder' {q a b r₂ : ℕ}
    (hq : 2 < q) (ha : 0 < a) (hb : 1 < b)
    [NeZero (q ^ (a * b) - 1)] [NeZero (q ^ a - 1)] [NeZero r₂]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂)
    {Dbar : Finset (ZMod (q ^ (a * b) - 1))}
    (hSuit : IsSuitableRepresentatives q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T
      (secondOrderDualDefiningSet q (a * b)) Dbar)
    {u : ZMod (q ^ (a * b) - 1)} (hu : u ∈ Dbar) :
    orbitMultiplicity q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T Dbar u =
      ((secondOrderDualDefiningSet q (a * b)).filter (fun z ↦ (T z).1 = (T u).1)).card := by
  have hm : 1 < a * b := by nlinarith
  have hqn : Nat.Coprime q (q ^ (a * b) - 1) := coprime_pow_sub_one (by omega) (by omega)
  have hq₁ : Nat.Coprime q (q ^ a - 1) := coprime_pow_sub_one (by omega) ha
  have hDstar :
      IsCyclotomicCosetClosed q (q ^ (a * b) - 1) (secondOrderDualDefiningSet q (a * b)) :=
    isCyclotomicCosetClosed_secondOrderDualDefiningSet hq hm
  have hfib := (card_fiber_eq_orbitMultiplicity hqn hq₁ T hDstar hSuit hu).1
  have himg :
      ((secondOrderDualDefiningSet q (a * b)).filter (fun z ↦ (T z).1 = (T u).1)).image
          (fun z ↦ (T z).2) =
        _ := rfl
  have hcard :
      (((secondOrderDualDefiningSet q (a * b)).filter (fun z ↦ (T z).1 = (T u).1)).image
          (fun z ↦ (T z).2)).card =
        ((secondOrderDualDefiningSet q (a * b)).filter (fun z ↦ (T z).1 = (T u).1)).card :=
    Finset.card_image_of_injOn fun _ hz₁ _ hz₂ h₂ ↦
      T.injective (Prod.ext ((Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm)
        h₂)
  rw [hcard] at hfib
  exact hfib.symm

/-- The first vertical block $\gamma_1$ of the second-order check diagram:
$\{(i_1, i_2) \in \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2} \mid 0 \le i_1 < a(a - 1)/2 \text{ and }
0 \le i_2 < b^2\}$. -/
def secondOrderGamma1 (r₁ r₂ a b : ℕ) [NeZero r₁] [NeZero r₂] : Finset (ZMod r₁ × ZMod r₂) :=
  Finset.univ.filter (fun i : ZMod r₁ × ZMod r₂ ↦
    i.1.val < a * (a - 1) / 2 ∧ i.2.val < b ^ 2)

theorem secondOrderGamma1_def (r₁ r₂ a b : ℕ) [NeZero r₁] [NeZero r₂] :
    secondOrderGamma1 r₁ r₂ a b =
      Finset.univ.filter (fun i : ZMod r₁ × ZMod r₂ ↦
        i.1.val < a * (a - 1) / 2 ∧ i.2.val < b ^ 2) := by
  rw [secondOrderGamma1]

@[simp, grind =]
theorem mem_secondOrderGamma1_iff {r₁ r₂ a b : ℕ} [NeZero r₁] [NeZero r₂]
    {i : ZMod r₁ × ZMod r₂} :
    i ∈ secondOrderGamma1 r₁ r₂ a b ↔
      i.1.val < a * (a - 1) / 2 ∧ i.2.val < b ^ 2 := by
  simp [secondOrderGamma1_def]

/-- The middle vertical block $\gamma_2$ of the second-order check diagram:
$\{(i_1, i_2) \in \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2} \mid a(a - 1)/2 \le i_1 < a(a + 1)/2
\text{ and } 0 \le i_2 < b(b + 1)/2\}$. -/
def secondOrderGamma2 (r₁ r₂ a b : ℕ) [NeZero r₁] [NeZero r₂] : Finset (ZMod r₁ × ZMod r₂) :=
  Finset.univ.filter (fun i : ZMod r₁ × ZMod r₂ ↦
    a * (a - 1) / 2 ≤ i.1.val ∧ i.1.val < a * (a + 1) / 2 ∧ i.2.val < b * (b + 1) / 2)

theorem secondOrderGamma2_def (r₁ r₂ a b : ℕ) [NeZero r₁] [NeZero r₂] :
    secondOrderGamma2 r₁ r₂ a b =
      Finset.univ.filter (fun i : ZMod r₁ × ZMod r₂ ↦
        a * (a - 1) / 2 ≤ i.1.val ∧ i.1.val < a * (a + 1) / 2 ∧ i.2.val < b * (b + 1) / 2) := by
  rw [secondOrderGamma2]

@[simp, grind =]
theorem mem_secondOrderGamma2_iff {r₁ r₂ a b : ℕ} [NeZero r₁] [NeZero r₂]
    {i : ZMod r₁ × ZMod r₂} :
    i ∈ secondOrderGamma2 r₁ r₂ a b ↔
      a * (a - 1) / 2 ≤ i.1.val ∧ i.1.val < a * (a + 1) / 2 ∧ i.2.val < b * (b + 1) / 2 := by
  simp [secondOrderGamma2_def]

/-- The third vertical block $\gamma_3$ of the second-order check diagram:
$\{(i_1, i_2) \in \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2} \mid a(a + 1)/2 \le i_1 < a(a + 3)/2
\text{ and } 0 \le i_2 < b\}$. -/
def secondOrderGamma3 (r₁ r₂ a b : ℕ) [NeZero r₁] [NeZero r₂] : Finset (ZMod r₁ × ZMod r₂) :=
  Finset.univ.filter (fun i : ZMod r₁ × ZMod r₂ ↦
    a * (a + 1) / 2 ≤ i.1.val ∧ i.1.val < a * (a + 3) / 2 ∧ i.2.val < b)

theorem secondOrderGamma3_def (r₁ r₂ a b : ℕ) [NeZero r₁] [NeZero r₂] :
    secondOrderGamma3 r₁ r₂ a b =
      Finset.univ.filter (fun i : ZMod r₁ × ZMod r₂ ↦
        a * (a + 1) / 2 ≤ i.1.val ∧ i.1.val < a * (a + 3) / 2 ∧ i.2.val < b) := by
  rw [secondOrderGamma3]

@[simp, grind =]
theorem mem_secondOrderGamma3_iff {r₁ r₂ a b : ℕ} [NeZero r₁] [NeZero r₂]
    {i : ZMod r₁ × ZMod r₂} :
    i ∈ secondOrderGamma3 r₁ r₂ a b ↔
      a * (a + 1) / 2 ≤ i.1.val ∧ i.1.val < a * (a + 3) / 2 ∧ i.2.val < b := by
  simp [secondOrderGamma3_def]

/-- The second-order check-position diagram $\Gamma = \gamma_1 \cup \gamma_2 \cup \gamma_3
\subseteq \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$. -/
def secondOrderCheckDiagram (r₁ r₂ a b : ℕ) [NeZero r₁] [NeZero r₂] :
    Finset (ZMod r₁ × ZMod r₂) :=
  secondOrderGamma1 r₁ r₂ a b ∪ secondOrderGamma2 r₁ r₂ a b ∪ secondOrderGamma3 r₁ r₂ a b

theorem secondOrderCheckDiagram_def (r₁ r₂ a b : ℕ) [NeZero r₁] [NeZero r₂] :
    secondOrderCheckDiagram r₁ r₂ a b =
      secondOrderGamma1 r₁ r₂ a b ∪ secondOrderGamma2 r₁ r₂ a b ∪ secondOrderGamma3 r₁ r₂ a b := by
  rw [secondOrderCheckDiagram]

@[simp, grind =]
theorem mem_secondOrderCheckDiagram_iff {r₁ r₂ a b : ℕ} [NeZero r₁] [NeZero r₂]
    {i : ZMod r₁ × ZMod r₂} :
    i ∈ secondOrderCheckDiagram r₁ r₂ a b ↔
      (i.1.val < a * (a - 1) / 2 ∧ i.2.val < b ^ 2) ∨
      (a * (a - 1) / 2 ≤ i.1.val ∧ i.1.val < a * (a + 1) / 2 ∧ i.2.val < b * (b + 1) / 2) ∨
      (a * (a + 1) / 2 ≤ i.1.val ∧ i.1.val < a * (a + 3) / 2 ∧ i.2.val < b) := by
  simp only [secondOrderCheckDiagram_def, Finset.mem_union, mem_secondOrderGamma1_iff,
    mem_secondOrderGamma2_iff, mem_secondOrderGamma3_iff, or_assoc]

/-- Equivalence between the vertical-strip decomposition of `secondOrderCheckDiagram` and its
horizontal-slice decomposition. -/
theorem mem_secondOrderCheckDiagram_iff_horizontal {r₁ r₂ a b : ℕ} [NeZero r₁] [NeZero r₂]
    (hb : 1 < b) {i : ZMod r₁ × ZMod r₂} :
    i ∈ secondOrderCheckDiagram r₁ r₂ a b ↔
      (i.1.val < a * (a - 1) / 2 ∧ b * (b + 1) / 2 ≤ i.2.val ∧ i.2.val < b ^ 2) ∨
      (i.1.val < a * (a + 1) / 2 ∧ b ≤ i.2.val ∧ i.2.val < b * (b + 1) / 2) ∨
      (i.1.val < a * (a + 3) / 2 ∧ i.2.val < b) := by
  rw [mem_secondOrderCheckDiagram_iff]
  have ha1 : a * (a - 1) / 2 ≤ a * (a + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left a (by omega))
  have ha2 : a * (a + 1) / 2 ≤ a * (a + 3) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left a (by omega))
  have hb1 : b < b * (b + 1) / 2 := by
    have : 2 * b + 2 ≤ b * (b + 1) := by nlinarith
    omega
  have hb2 : b * (b + 1) / 2 < b ^ 2 := by
    have : b * (b + 1) < 2 * b ^ 2 := by nlinarith
    omega
  omega

/-- For $2 < q$, $0 < a$, $1 < b$, any suitable set of representatives $\overline{D^*}$ of $D^*$,
and any equivalence representative set $\mathcal{U}$ of $\overline{D^*}$, the general abelian
check-position set `abelianCheckPositions` coincides with `secondOrderCheckDiagram`. -/
theorem abelianCheckPositions_secondOrder {q a b r₂ : ℕ} (hq : 2 < q) (ha : 0 < a) (hb : 1 < b)
    [NeZero (q ^ (a * b) - 1)] [NeZero (q ^ a - 1)] [NeZero r₂]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂)
    {Dbar U : Finset (ZMod (q ^ (a * b) - 1))}
    (hSuit : IsSuitableRepresentatives q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T
      (secondOrderDualDefiningSet q (a * b)) Dbar)
    (hU : IsEquivRepresentatives T Dbar U) :
    abelianCheckPositions q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T Dbar U =
      secondOrderCheckDiagram (q ^ a - 1) r₂ a b := by
  classical
  obtain ⟨hRep, hInj⟩ :=
    isCyclotomicCosetRepresentatives_image_modCast_of_suitable_and_equiv' T hSuit hU
  obtain ⟨hsub, hcov, hind⟩ := isCyclotomicCosetRepresentatives_iff.mp hRep
  have h1_img : (1 : ZMod (q ^ a - 1)) ∈
      (secondOrderDualDefiningSet q (a * b)).image (modCast q a (a * b) ⟨b, rfl⟩) := by
    rw [image_modCast_secondOrderDualDefiningSet_eq hq ha hb]
    exact Finset.mem_union_left _
      (Finset.mem_union_left _ (ZMod.self_mem_cyclotomicCoset _ q 1))
  have h2_img : (2 : ZMod (q ^ a - 1)) ∈
      (secondOrderDualDefiningSet q (a * b)).image (modCast q a (a * b) ⟨b, rfl⟩) := by
    rw [image_modCast_secondOrderDualDefiningSet_eq hq ha hb]
    exact Finset.mem_union_left _
      (Finset.mem_union_right _ (ZMod.self_mem_cyclotomicCoset _ q 2))
  obtain ⟨y₁, hy₁U, h1_y₁⟩ := hcov 1 h1_img
  obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hy₁U
  obtain ⟨y₂, hy₂U, h2_y₂⟩ := hcov 2 h2_img
  obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hy₂U
  have hq₁ : Nat.Coprime q (q ^ a - 1) := coprime_pow_sub_one (by omega) ha
  have hu₁_orb : modCast q a (a * b) ⟨b, rfl⟩ u₁ ∈ ZMod.cyclotomicCoset (q ^ a - 1) q 1 :=
    (ZMod.mem_cyclotomicCoset_comm hq₁).mp h1_y₁
  have hu₂_orb : modCast q a (a * b) ⟨b, rfl⟩ u₂ ∈ ZMod.cyclotomicCoset (q ^ a - 1) q 2 :=
    (ZMod.mem_cyclotomicCoset_comm hq₁).mp h2_y₂
  have hu₁_ne_u₂ : u₁ ≠ u₂ := fun h ↦
    Finset.disjoint_left.mp (disjoint_cyclotomicCoset_one_two_pow_sub_one hq ha) hu₁_orb
      (h ▸ hu₂_orb)
  have hcard_u₁ : (ZMod.cyclotomicCoset (q ^ a - 1) q (T u₁).1).card = a := by
    rw [card_cyclotomicCoset_fst_apply T u₁,
      ZMod.cyclotomicCoset_eq_of_mem hq₁ hu₁_orb,
      card_cyclotomicCoset_one_pow_sub_one (by omega) ha]
  have hcard_u₂ : (ZMod.cyclotomicCoset (q ^ a - 1) q (T u₂).1).card = a := by
    rw [card_cyclotomicCoset_fst_apply T u₂,
      ZMod.cyclotomicCoset_eq_of_mem hq₁ hu₂_orb, card_cyclotomicCoset_two_pow_sub_one hq ha]
  have hM_val : ∀ u ∈ U,
      (u = u₁ → orbitMultiplicity q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T Dbar u = b) ∧
      (u = u₂ →
        orbitMultiplicity q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T Dbar u = b * (b + 1) / 2) ∧
      (u ≠ u₁ → u ≠ u₂ →
        orbitMultiplicity q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T Dbar u = b ^ 2) :=
    fun u hu ↦ by
    have huD : u ∈ Dbar := (isEquivRepresentatives_iff.mp hU).1 hu
    have hfib := orbitMultiplicity_eq_card_filter_secondOrder' hq ha hb T hSuit huD
    simp_rw [fst_apply_eq_iff_modCast_eq T] at hfib
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun hne₁ hne₂ ↦ ?_⟩
    · subst h1; rw [hfib]
      exact card_filter_secondOrderDualDefiningSet_modCast_eq_of_mem_cyclotomicCoset_one
        hq ha hb hu₁_orb
    · subst h2; rw [hfib]
      exact card_filter_secondOrderDualDefiningSet_modCast_eq_of_mem_cyclotomicCoset_two
        hq ha hb hu₂_orb
    · rw [hfib]
      have hu_img := hsub (Finset.mem_image_of_mem (modCast q a (a * b) ⟨b, rfl⟩) hu)
      rw [image_modCast_secondOrderDualDefiningSet_eq hq ha hb, Finset.mem_union,
        Finset.mem_union] at hu_img
      have hnot₁ : modCast q a (a * b) ⟨b, rfl⟩ u ∉ ZMod.cyclotomicCoset (q ^ a - 1) q 1 :=
        fun hmem ↦
          hne₁ (hInj hu hu₁ (hind _ (Finset.mem_image_of_mem _ hu) _
            (Finset.mem_image_of_mem _ hu₁)
            (by rw [ZMod.cyclotomicCoset_eq_of_mem hq₁ hu₁_orb]; exact hmem)))
      have hnot₂ : modCast q a (a * b) ⟨b, rfl⟩ u ∉ ZMod.cyclotomicCoset (q ^ a - 1) q 2 :=
        fun hmem ↦
          hne₂ (hInj hu hu₂ (hind _ (Finset.mem_image_of_mem _ hu) _
            (Finset.mem_image_of_mem _ hu₂)
            (by rw [ZMod.cyclotomicCoset_eq_of_mem hq₁ hu₂_orb]; exact hmem)))
      rcases hu_img with (h | h) | hB2
      · exact False.elim (hnot₁ h)
      · exact False.elim (hnot₂ h)
      · exact card_filter_secondOrderDualDefiningSet_modCast_eq_of_mem_weightTwoB2 hq ha hb hB2
  have hu₂_erase : u₂ ∈ U.erase u₁ := Finset.mem_erase.mpr ⟨hu₁_ne_u₂.symm, hu₂⟩
  have hsum_tot := sum_card_cyclotomicCoset_equivRepresentatives_secondOrder hq ha hb T hSuit hU
  have hsum_erase₁ :
      ∑ u ∈ U.erase u₁, (ZMod.cyclotomicCoset (q ^ a - 1) q (T u).1).card = a * (a + 1) / 2 := by
    have h1 := Finset.add_sum_erase U
      (fun u ↦ (ZMod.cyclotomicCoset (q ^ a - 1) q (T u).1).card) hu₁
    rw [hcard_u₁, hsum_tot] at h1
    have hmul : a * (a + 1) = a * (a - 1) + 2 * a := by
      rcases a with _ | a'; · omega
      simp only [Nat.add_sub_cancel]; ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]; omega
  have hsum_erase₁₂ :
      ∑ u ∈ (U.erase u₁).erase u₂, (ZMod.cyclotomicCoset (q ^ a - 1) q (T u).1).card =
        a * (a - 1) / 2 := by
    have h1 := Finset.add_sum_erase U
      (fun u ↦ (ZMod.cyclotomicCoset (q ^ a - 1) q (T u).1).card) hu₁
    have h2 := Finset.add_sum_erase (U.erase u₁)
      (fun u ↦ (ZMod.cyclotomicCoset (q ^ a - 1) q (T u).1).card) hu₂_erase
    rw [hcard_u₁, hsum_tot] at h1; rw [hcard_u₂] at h2; omega
  have hsum_U :
      ∑ u ∈ U, (ZMod.cyclotomicCoset (q ^ a - 1) q (T u).1).card = a * (a + 3) / 2 := by
    rw [hsum_tot]
    have hmul : a * (a + 3) = a * (a - 1) + 2 * (a + a) := by
      rcases a with _ | a'; · omega
      simp only [Nat.add_sub_cancel]; ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]; omega
  have hb1 : b < b * (b + 1) / 2 := by
    have : 2 * b + 2 ≤ b * (b + 1) := by nlinarith
    omega
  have hb2 : b * (b + 1) / 2 < b ^ 2 := by
    have : b * (b + 1) < 2 * b ^ 2 := by nlinarith
    omega
  ext i
  rw [mem_abelianCheckPositions_iff_lt_sum_filter, mem_secondOrderCheckDiagram_iff_horizontal hb]
  rcases lt_or_ge i.2.val b with hi₂_lt_b | hi₂_ge_b
  · have hfilter : U.filter (fun u ↦ i.2.val <
        orbitMultiplicity q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T Dbar u) = U := by
      rw [Finset.filter_eq_self]; intro u hu
      by_cases h1 : u = u₁; · rw [(hM_val u hu).1 h1]; exact hi₂_lt_b
      by_cases h2 : u = u₂; · rw [(hM_val u hu).2.1 h2]; omega
      rw [(hM_val u hu).2.2 h1 h2]; omega
    rw [hfilter, hsum_U]; omega
  · rcases lt_or_ge i.2.val (b * (b + 1) / 2) with hi₂_lt_m | hi₂_ge_m
    · have hfilter : U.filter (fun u ↦ i.2.val <
          orbitMultiplicity q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T Dbar u) = U.erase u₁ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun ⟨hu, hlt⟩ ↦ ⟨fun h1 ↦ ?_, hu⟩, fun ⟨hne₁, hu⟩ ↦ ⟨hu, ?_⟩⟩
        · rw [(hM_val u hu).1 h1] at hlt; omega
        · by_cases h2 : u = u₂; · rw [(hM_val u hu).2.1 h2]; exact hi₂_lt_m
          rw [(hM_val u hu).2.2 hne₁ h2]; omega
      rw [hfilter, hsum_erase₁]; omega
    · rcases lt_or_ge i.2.val (b ^ 2) with hi₂_lt_sq | hi₂_ge_sq
      · have hfilter : U.filter (fun u ↦ i.2.val <
            orbitMultiplicity q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T Dbar u) =
            (U.erase u₁).erase u₂ := by
          ext u; simp only [Finset.mem_filter, Finset.mem_erase]
          refine ⟨fun ⟨hu, hlt⟩ ↦ ⟨fun h2 ↦ ?_, fun h1 ↦ ?_, hu⟩,
            fun ⟨hne₂, hne₁, hu⟩ ↦ ⟨hu, ?_⟩⟩
          · rw [(hM_val u hu).2.1 h2] at hlt; omega
          · rw [(hM_val u hu).1 h1] at hlt; omega
          · rw [(hM_val u hu).2.2 hne₁ hne₂]; exact hi₂_lt_sq
        rw [hfilter, hsum_erase₁₂]; omega
      · have hfilter : U.filter (fun u ↦ i.2.val <
            orbitMultiplicity q (q ^ (a * b) - 1) (q ^ a - 1) r₂ T Dbar u) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro u hu
          by_cases h1 : u = u₁; · rw [(hM_val u hu).1 h1]; omega
          by_cases h2 : u = u₂; · rw [(hM_val u hu).2.1 h2]; omega
          rw [(hM_val u hu).2.2 h1 h2]; omega
        rw [hfilter, Finset.sum_empty]; omega

/-- Over a finite field $F$ of cardinality $q > 2$, for $0 < a$, $1 < b$, any additive
isomorphism $T : \mathbb{Z}_{q^{a b} - 1} \simeq_+ \mathbb{Z}_{q^a - 1} \times \mathbb{Z}_{r_2}$,
and any primitive $(q^{a b} - 1)$-th root of unity $\alpha \in E$, the preimage $T^{-1}(\Gamma)$
of $\Gamma = \gamma_1 \cup \gamma_2 \cup \gamma_3$ is a set of check positions for the punctured
GRM code $R_q^*(m(q - 1) - 3, m) = \mathrm{cyclicCodeOfDefiningSet}\ F\ \alpha\ D^*$. -/
theorem isCheckPositions_secondOrder {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {a b r₂ : ℕ} (hq : 2 < Fintype.card F) (ha : 0 < a) (hb : 1 < b)
    [NeZero (Fintype.card F ^ (a * b) - 1)] [NeZero (Fintype.card F ^ a - 1)] [NeZero r₂]
    (T : ZMod (Fintype.card F ^ (a * b) - 1) ≃+ ZMod (Fintype.card F ^ a - 1) × ZMod r₂)
    {α : E} (hα : IsPrimitiveRoot α (Fintype.card F ^ (a * b) - 1)) :
    IsCheckPositions
      (cyclicCodeOfDefiningSet F α (secondOrderDualDefiningSet (Fintype.card F) (a * b)))
      (T ⁻¹' (secondOrderCheckDiagram (Fintype.card F ^ a - 1) r₂ a b :
        Set (ZMod (Fintype.card F ^ a - 1) × ZMod r₂))) := by
  have hm : 1 < a * b := by nlinarith
  obtain ⟨Dbar, U, hSuit, hU, _, _⟩ := exists_suitable_and_equiv_reps_secondOrder hq ha hb T
  have hcheck := isCheckPositions_preimage_abelianCheckPositions (F := F)
    (coprime_pow_sub_one (by omega) (by omega)) (coprime_pow_sub_one (by omega) ha) T hα
    (isCyclotomicCosetClosed_secondOrderDualDefiningSet hq hm) hSuit hU
  rwa [abelianCheckPositions_secondOrder hq ha hb T hSuit hU] at hcheck

/-- Check-position theorem for second-order GRM codes stated directly on `puncturedGRMCode`:
$T^{-1}(\Gamma)$ is a set of check positions for
$R_q^*(m(q - 1) - 3, m) = \mathrm{puncturedGRMCode}\ F\ q\ (a b)\ (a b (q - 1) - 3)\ \alpha$. -/
theorem isCheckPositions_puncturedGRMCode_dual_secondOrder {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {a b r₂ : ℕ} (hq : 2 < Fintype.card F) (ha : 0 < a) (hb : 1 < b)
    [NeZero (Fintype.card F ^ (a * b) - 1)] [NeZero (Fintype.card F ^ a - 1)] [NeZero r₂]
    (T : ZMod (Fintype.card F ^ (a * b) - 1) ≃+ ZMod (Fintype.card F ^ a - 1) × ZMod r₂)
    {α : E} (hα : IsPrimitiveRoot α (Fintype.card F ^ (a * b) - 1)) :
    IsCheckPositions
      (puncturedGRMCode F (Fintype.card F) (a * b) (a * b * (Fintype.card F - 1) - 3) α)
      (T ⁻¹' (secondOrderCheckDiagram (Fintype.card F ^ a - 1) r₂ a b :
        Set (ZMod (Fintype.card F ^ a - 1) × ZMod r₂))) := by
  have hm : 1 < a * b := by nlinarith
  rw [puncturedGRMCode_def, ← secondOrderDualDefiningSet_eq_puncturedGRMDefiningSet hq hm]
  exact isCheckPositions_secondOrder hq ha hb T hα

/-- For the parity-extended code $R_q(m(q - 1) - 3, m)$, the set
$\{\mathrm{none}\} \cup \mathrm{some}'' T^{-1}(\Gamma)$ is a set of check positions for
$R_q(m(q - 1) - 3, m)$ and an information set for its Euclidean dual $R_q(2, m)$. -/
theorem isCheckPositions_parityExtension_secondOrder {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {a b r₂ : ℕ} (hq : 2 < Fintype.card F) (ha : 0 < a) (hb : 1 < b)
    [NeZero (Fintype.card F ^ (a * b) - 1)] [NeZero (Fintype.card F ^ a - 1)] [NeZero r₂]
    (T : ZMod (Fintype.card F ^ (a * b) - 1) ≃+ ZMod (Fintype.card F ^ a - 1) × ZMod r₂)
    {α : E} (hα : IsPrimitiveRoot α (Fintype.card F ^ (a * b) - 1)) :
    IsCheckPositions (TauCeti.parityExtension
      (cyclicCodeOfDefiningSet F α (secondOrderDualDefiningSet (Fintype.card F) (a * b))))
      (insert none (some '' (T ⁻¹' (secondOrderCheckDiagram (Fintype.card F ^ a - 1) r₂ a b :
        Set (ZMod (Fintype.card F ^ a - 1) × ZMod r₂))))) ∧
    TauCeti.IsInformationSet (TauCeti.parityExtension
      (cyclicCodeOfDefiningSet F α
        (secondOrderDualDefiningSet (Fintype.card F) (a * b)))).euclideanDual
      (insert none (some '' (T ⁻¹' (secondOrderCheckDiagram (Fintype.card F ^ a - 1) r₂ a b :
        Set (ZMod (Fintype.card F ^ a - 1) × ZMod r₂))))) := by
  have h := (isCheckPositions_secondOrder (F := F) hq ha hb T hα).parityExtension
  exact ⟨h, h.isInformationSet_euclideanDual⟩

/-- The complement $\mathrm{some}'' (T^{-1}(\Gamma))^c$ is an information set for the
parity-extended code $R_q(m(q - 1) - 3, m)$. -/
theorem isInformationSet_parityExtension_secondOrder_compl {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {a b r₂ : ℕ} (hq : 2 < Fintype.card F) (ha : 0 < a) (hb : 1 < b)
    [NeZero (Fintype.card F ^ (a * b) - 1)] [NeZero (Fintype.card F ^ a - 1)] [NeZero r₂]
    (T : ZMod (Fintype.card F ^ (a * b) - 1) ≃+ ZMod (Fintype.card F ^ a - 1) × ZMod r₂)
    {α : E} (hα : IsPrimitiveRoot α (Fintype.card F ^ (a * b) - 1)) :
    TauCeti.IsInformationSet (TauCeti.parityExtension
      (cyclicCodeOfDefiningSet F α (secondOrderDualDefiningSet (Fintype.card F) (a * b))))
      (some '' (T ⁻¹' (secondOrderCheckDiagram (Fintype.card F ^ a - 1) r₂ a b :
        Set (ZMod (Fintype.card F ^ a - 1) × ZMod r₂)))ᶜ) :=
  (isCheckPositions_secondOrder (F := F) hq ha hb T hα).isInformationSet_parityExtension_compl

/-- Stated directly on `grmCode`: $\{\mathrm{none}\} \cup \mathrm{some}'' T^{-1}(\Gamma)$ is an
information set for the second-order Generalized Reed-Muller code
$R_q(2, a b) = \mathrm{grmCode}\ F\ q\ (a b)\ 2\ \alpha$. -/
theorem isInformationSet_grmCode_secondOrder {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {a b r₂ : ℕ} (hq : 2 < Fintype.card F) (ha : 0 < a) (hb : 1 < b)
    [NeZero (Fintype.card F ^ (a * b) - 1)] [NeZero (Fintype.card F ^ a - 1)] [NeZero r₂]
    (T : ZMod (Fintype.card F ^ (a * b) - 1) ≃+ ZMod (Fintype.card F ^ a - 1) × ZMod r₂)
    {α : E} (hα : IsPrimitiveRoot α (Fintype.card F ^ (a * b) - 1)) :
    TauCeti.IsInformationSet (grmCode F (Fintype.card F) (a * b) 2 α)
      (insert none (some '' (T ⁻¹' (secondOrderCheckDiagram (Fintype.card F ^ a - 1) r₂ a b :
        Set (ZMod (Fintype.card F ^ a - 1) × ZMod r₂))))) := by
  have hm : 1 < a * b := by nlinarith
  have h4 : 2 * 2 ≤ (a * b) * (Fintype.card F - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hdual := euclideanDual_grmCode_two (F := F) rfl (by omega) (by omega) hα
  have hcheck := (isCheckPositions_puncturedGRMCode_dual_secondOrder (F := F) hq ha hb T
    hα).parityExtension.isInformationSet_euclideanDual
  rwa [← grmCode_eq_parityExtension_puncturedGRMCode (by omega) α, ← hdual,
    Submodule.euclideanDual_euclideanDual] at hcheck

/-- Stated directly on `grmCode`: $\mathrm{some}'' (T^{-1}(\Gamma))^c$ is an information set for
the dual second-order Generalized Reed-Muller code $R_q(a b (q - 1) - 3, a b)$. -/
theorem isInformationSet_grmCode_dual_secondOrder {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {a b r₂ : ℕ} (hq : 2 < Fintype.card F) (ha : 0 < a) (hb : 1 < b)
    [NeZero (Fintype.card F ^ (a * b) - 1)] [NeZero (Fintype.card F ^ a - 1)] [NeZero r₂]
    (T : ZMod (Fintype.card F ^ (a * b) - 1) ≃+ ZMod (Fintype.card F ^ a - 1) × ZMod r₂)
    {α : E} (hα : IsPrimitiveRoot α (Fintype.card F ^ (a * b) - 1)) :
    TauCeti.IsInformationSet
      (grmCode F (Fintype.card F) (a * b) (a * b * (Fintype.card F - 1) - 3) α)
      (some '' (T ⁻¹' (secondOrderCheckDiagram (Fintype.card F ^ a - 1) r₂ a b :
        Set (ZMod (Fintype.card F ^ a - 1) × ZMod r₂)))ᶜ) := by
  have hm : 1 < a * b := by nlinarith
  have hlt : a * b * (Fintype.card F - 1) - 3 < a * b * (Fintype.card F - 1) := by
    have h4 : 2 * 2 ≤ (a * b) * (Fintype.card F - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  rw [grmCode_eq_parityExtension_puncturedGRMCode hlt α]
  exact (isCheckPositions_puncturedGRMCode_dual_secondOrder (F := F) hq ha hb T
    hα).isInformationSet_parityExtension_compl

/-- On the extension field $E$ under `hcard : Fintype.card E = (Fintype.card F ^ (a * b) - 1) + 1`,
the set $\{0\} \cup \{\alpha^i \mid i \in T^{-1}(\Gamma)\} \subseteq E$ is literally an
information set for `grmCode F (Fintype.card F) (a * b) 2 α` transferred onto `E`. -/
theorem isInformationSet_grmCode_secondOrder_field {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] {a b r₂ : ℕ} (hq : 2 < Fintype.card F) (ha : 0 < a) (hb : 1 < b)
    [NeZero (Fintype.card F ^ (a * b) - 1)] [NeZero (Fintype.card F ^ a - 1)] [NeZero r₂]
    (T : ZMod (Fintype.card F ^ (a * b) - 1) ≃+ ZMod (Fintype.card F ^ a - 1) × ZMod r₂)
    {α : E} (hα : IsPrimitiveRoot α (Fintype.card F ^ (a * b) - 1))
    (hcard : Fintype.card E = (Fintype.card F ^ (a * b) - 1) + 1) :
    TauCeti.IsInformationSet
      (TauCeti.reindex (grmCode F (Fintype.card F) (a * b) 2 α)
        (fieldExpEnum (Fintype.card F ^ (a * b) - 1) hα hcard).symm)
      (insert (0 : E) ((fun i : ZMod (Fintype.card F ^ (a * b) - 1) ↦ α ^ i.val) ''
        (T ⁻¹' (secondOrderCheckDiagram (Fintype.card F ^ a - 1) r₂ a b :
          Set (ZMod (Fintype.card F ^ a - 1) × ZMod r₂))))) := by
  let S := T ⁻¹' (secondOrderCheckDiagram (Fintype.card F ^ a - 1) r₂ a b :
    Set (ZMod (Fintype.card F ^ a - 1) × ZMod r₂))
  rw [← fieldExpEnum_image_insert_none hα hcard S,
    Equiv.image_eq_preimage_symm (fieldExpEnum (Fintype.card F ^ (a * b) - 1) hα hcard),
    TauCeti.isInformationSet_reindex_iff]
  exact isInformationSet_grmCode_secondOrder hq ha hb T hα

/-- On the extension field $E$ under `hcard : Fintype.card E = (Fintype.card F ^ (a * b) - 1) + 1`,
the set $\{\alpha^i \mid i \notin T^{-1}(\Gamma)\} \subseteq E$ is literally an information set
for `grmCode F (Fintype.card F) (a * b) (a * b * (Fintype.card F - 1) - 3) α` transferred onto
`E`. -/
theorem isInformationSet_grmCode_dual_secondOrder_field {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {a b r₂ : ℕ} (hq : 2 < Fintype.card F) (ha : 0 < a)
    (hb : 1 < b) [NeZero (Fintype.card F ^ (a * b) - 1)] [NeZero (Fintype.card F ^ a - 1)]
    [NeZero r₂]
    (T : ZMod (Fintype.card F ^ (a * b) - 1) ≃+ ZMod (Fintype.card F ^ a - 1) × ZMod r₂)
    {α : E} (hα : IsPrimitiveRoot α (Fintype.card F ^ (a * b) - 1))
    (hcard : Fintype.card E = (Fintype.card F ^ (a * b) - 1) + 1) :
    TauCeti.IsInformationSet
      (TauCeti.reindex
        (grmCode F (Fintype.card F) (a * b) (a * b * (Fintype.card F - 1) - 3) α)
        (fieldExpEnum (Fintype.card F ^ (a * b) - 1) hα hcard).symm)
      ((fun i : ZMod (Fintype.card F ^ (a * b) - 1) ↦ α ^ i.val) ''
        (T ⁻¹' (secondOrderCheckDiagram (Fintype.card F ^ a - 1) r₂ a b :
          Set (ZMod (Fintype.card F ^ a - 1) × ZMod r₂)))ᶜ) := by
  let S := (T ⁻¹' (secondOrderCheckDiagram (Fintype.card F ^ a - 1) r₂ a b :
    Set (ZMod (Fintype.card F ^ a - 1) × ZMod r₂)))ᶜ
  rw [← fieldExpEnum_image_some hα hcard S,
    Equiv.image_eq_preimage_symm (fieldExpEnum (Fintype.card F ^ (a * b) - 1) hα hcard),
    TauCeti.isInformationSet_reindex_iff]
  exact isInformationSet_grmCode_dual_secondOrder hq ha hb T hα

end SecondOrderCheckAndInfoSets

end Papers.arxiv_2401_16911
