module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00078.ExtensionProcess

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite Interval Fibers, Slope Polygonality, and Case Balance on `A_∞`

Part 1 of Section 5 of `arXiv:2404.00078` (*Irreversible and dissipative systems*, J. Beck,
W. W. L. Chen, Y. Yang):

- **Finite-interval-union invariance & polygonality** (`HasFiniteIntervalUnionFibers`,
  `extStepSet_isFiniteIntervalUnion`, `firstReturnStrip_isExactSlopePolygonUnion`): closure of
  finite interval unions under `origamiEdgeMap`, `origamiEdgeInv`, and `inducedAB` images and
  preimages, proving every `extStepSet P α i` is a finite union of intervals in `[0, 1)` and every
  `firstReturnStrip P α E` on finite-interval-union fibers is an exact finite slope-`α` polygon
  union.
- **Case 1 balance and limit fiber `A_∞`** (`yCoord`, `case1_extStepSet_ae_eq`,
  `extInfSet_eq_yCoord_union`): characterization of `extInfSet P α` as
  `y(T*(A_∞) ∩ A) ∪ y(T*(A_∞) ∩ B)` and Case 1 stabilization when those projections have null
  intersection.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

section FiniteIntervalFibersAndPolygonality

/-- A subset `S ⊆ Sq × ℝ` has finite-interval-union fibers if every square slice `Prod.mk c ⁻¹' S`
is an `IsFiniteIntervalUnion` in `[0, 1)`. -/
def HasFiniteIntervalUnionFibers {Sq : Type*} (_P : DissipativeSystem Sq)
    (S : Set (Sq × ℝ)) : Prop :=
  ∀ c : Sq, IsFiniteIntervalUnion (Prod.mk c ⁻¹' S)

lemma hasFiniteIntervalUnionFibers_def {Sq : Type*} (P : DissipativeSystem Sq)
    (S : Set (Sq × ℝ)) :
    HasFiniteIntervalUnionFibers P S ↔
      ∀ c : Sq, IsFiniteIntervalUnion (Prod.mk c ⁻¹' S) := by rfl

@[simp]
lemma hasFiniteIntervalUnionFibers_iff {Sq : Type*} {P : DissipativeSystem Sq}
    {S : Set (Sq × ℝ)} :
    HasFiniteIntervalUnionFibers P S ↔
      ∀ c : Sq, IsFiniteIntervalUnion (Prod.mk c ⁻¹' S) := by rfl

lemma HasFiniteIntervalUnionFibers.subset_Ico {Sq : Type*} {P : DissipativeSystem Sq}
    {S : Set (Sq × ℝ)} (hS : HasFiniteIntervalUnionFibers P S) :
    S ⊆ univ ×ˢ Ico 0 1 := fun ⟨c, _⟩ hcy ↦
  ⟨trivial, ((hasFiniteIntervalUnionFibers_def P S).mp hS c).subset_Ico hcy⟩

lemma HasFiniteIntervalUnionFibers.measurableSet {Sq : Type*} [Countable Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] {P : DissipativeSystem Sq}
    {S : Set (Sq × ℝ)} (hS : HasFiniteIntervalUnionFibers P S) :
    MeasurableSet S := by
  classical
  rw [show S = ⋃ c : Sq, {c} ×ˢ (Prod.mk c ⁻¹' S) from by ext ⟨c, y⟩; simp]
  exact MeasurableSet.iUnion fun c ↦
    (measurableSet_singleton c).prod ((hasFiniteIntervalUnionFibers_def P S).mp hS c).measurableSet

lemma HasFiniteIntervalUnionFibers.empty {Sq : Type*} (P : DissipativeSystem Sq) :
    HasFiniteIntervalUnionFibers P ∅ := by
  rw [hasFiniteIntervalUnionFibers_iff (P := P)]
  exact fun _ ↦ by simpa using IsFiniteIntervalUnion.empty

lemma HasFiniteIntervalUnionFibers.singleton_prod {Sq : Type*} {P : DissipativeSystem Sq}
    (c₀ : Sq) {B : Set ℝ} (hB : IsFiniteIntervalUnion B) :
    HasFiniteIntervalUnionFibers P ({c₀} ×ˢ B) := fun c ↦ by
  classical
  by_cases hcc : c = c₀
  · rw [show Prod.mk c ⁻¹' ({c₀} ×ˢ B) = B from by ext y; simp [hcc]]; exact hB
  · rw [show Prod.mk c ⁻¹' ({c₀} ×ˢ B) = ∅ from by ext y; simp [hcc]]
    exact IsFiniteIntervalUnion.empty

lemma HasFiniteIntervalUnionFibers.union {Sq : Type*} {P : DissipativeSystem Sq}
    {S₁ S₂ : Set (Sq × ℝ)} (h₁ : HasFiniteIntervalUnionFibers P S₁)
    (h₂ : HasFiniteIntervalUnionFibers P S₂) : HasFiniteIntervalUnionFibers P (S₁ ∪ S₂) :=
  fun c ↦ ((hasFiniteIntervalUnionFibers_def P S₁).mp h₁ c).union
    ((hasFiniteIntervalUnionFibers_def P S₂).mp h₂ c)

lemma HasFiniteIntervalUnionFibers.inter {Sq : Type*} {P : DissipativeSystem Sq}
    {S₁ S₂ : Set (Sq × ℝ)} (h₁ : HasFiniteIntervalUnionFibers P S₁)
    (h₂ : HasFiniteIntervalUnionFibers P S₂) : HasFiniteIntervalUnionFibers P (S₁ ∩ S₂) :=
  fun c ↦ ((hasFiniteIntervalUnionFibers_def P S₁).mp h₁ c).inter
    ((hasFiniteIntervalUnionFibers_def P S₂).mp h₂ c)

lemma HasFiniteIntervalUnionFibers.sdiff {Sq : Type*} {P : DissipativeSystem Sq}
    {S₁ S₂ : Set (Sq × ℝ)} (h₁ : HasFiniteIntervalUnionFibers P S₁)
    (h₂ : HasFiniteIntervalUnionFibers P S₂) : HasFiniteIntervalUnionFibers P (S₁ \ S₂) :=
  fun c ↦ ((hasFiniteIntervalUnionFibers_def P S₁).mp h₁ c).sdiff
    ((hasFiniteIntervalUnionFibers_def P S₂).mp h₂ c)

lemma HasFiniteIntervalUnionFibers.biUnion_finset {Sq : Type*} {P : DissipativeSystem Sq}
    {ι : Type*} (s : Finset ι) {f : ι → Set (Sq × ℝ)}
    (hf : ∀ i ∈ s, HasFiniteIntervalUnionFibers P (f i)) :
    HasFiniteIntervalUnionFibers P (⋃ i ∈ s, f i) := fun c ↦ by
  rw [preimage_iUnion₂]
  exact IsFiniteIntervalUnion.biUnion_finset s fun i hi ↦
    (hasFiniteIntervalUnionFibers_def P (f i)).mp (hf i hi) c

lemma hasFiniteIntervalUnionFibers_edgeSetA {Sq : Type*} (P : DissipativeSystem Sq) :
    HasFiniteIntervalUnionFibers P (edgeSetA P) := by
  rw [edgeSetA_def]; exact HasFiniteIntervalUnionFibers.singleton_prod _ P.barrierFiniteUnion

lemma hasFiniteIntervalUnionFibers_edgeSetB {Sq : Type*} (P : DissipativeSystem Sq) :
    HasFiniteIntervalUnionFibers P (edgeSetB P) := by
  rw [edgeSetB_def]; exact HasFiniteIntervalUnionFibers.singleton_prod _ P.barrierFiniteUnion

lemma hasFiniteIntervalUnionFibers_edgeSetAB {Sq : Type*} (P : DissipativeSystem Sq) :
    HasFiniteIntervalUnionFibers P (edgeSetAB P) := by
  rw [edgeSetAB_def]
  exact (hasFiniteIntervalUnionFibers_edgeSetA P).union (hasFiniteIntervalUnionFibers_edgeSetB P)

private lemma origamiEdgeInv_iterate_piece_ordConnected {Sq : Type*} (P : DissipativeSystem Sq)
    (α : ℝ) (m : ℕ) (c₀ c₁ : Sq) {J : Set ℝ} (hJ : J.OrdConnected) (hJI : J ⊆ Ico 0 1) :
    IsFiniteIntervalUnion ({ y ∈ Ico (0 : ℝ) 1 |
      (origamiEdgeInv P.origami α)^[m] (c₀, y) ∈ ({c₁} : Set _) ×ˢ J }) := by
  classical
  induction m generalizing c₀ with
  | zero =>
    by_cases hcc : c₀ = c₁
    · rw [show { y ∈ Ico (0 : ℝ) 1 |
          (origamiEdgeInv P.origami α)^[0] (c₀, y) ∈ ({c₁} : Set _) ×ˢ J } = J from by
        ext y; simp only [Function.iterate_zero_apply, mem_ofPred_eq, mem_prod, mem_singleton_iff,
          hcc, true_and]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hJI h, h⟩⟩]
      exact IsFiniteIntervalUnion.single hJ hJI
    · rw [show { y ∈ Ico (0 : ℝ) 1 |
          (origamiEdgeInv P.origami α)^[0] (c₀, y) ∈ ({c₁} : Set _) ×ˢ J } = ∅ from by
        ext y; simp [hcc]]
      exact IsFiniteIntervalUnion.empty
  | succ m ih =>
    let β' := Int.fract (-α); have hβ0 : 0 ≤ β' := Int.fract_nonneg (-α)
    have hβ1 : β' < 1 := Int.fract_lt_one (-α)
    have hα_eq : (⌊-α⌋ : ℝ) + β' = -α := Int.floor_add_fract (-α)
    let c_lo := (P.origami.σb ^ (-⌊-α⌋).toNat)⁻¹ (P.origami.σa⁻¹ c₀)
    let c_hi := (P.origami.σb ^ (-(⌊-α⌋ + 1)).toNat)⁻¹ (P.origami.σa⁻¹ c₀)
    let S_lo := { z ∈ Ico (0 : ℝ) 1 |
      (origamiEdgeInv P.origami α)^[m] (c_lo, z) ∈ ({c₁} : Set _) ×ˢ J }
    let S_hi := { z ∈ Ico (0 : ℝ) 1 |
      (origamiEdgeInv P.origami α)^[m] (c_hi, z) ∈ ({c₁} : Set _) ×ˢ J }
    rw [show { y ∈ Ico (0 : ℝ) 1 |
          (origamiEdgeInv P.origami α)^[m + 1] (c₀, y) ∈ ({c₁} : Set _) ×ˢ J } =
        ((fun y ↦ Int.fract (y + (-α))) ⁻¹' S_lo ∩ Ico 0 1 ∩ Ico 0 (1 - β')) ∪
        ((fun y ↦ Int.fract (y + (-α))) ⁻¹' S_hi ∩ Ico 0 1 ∩ Ico (1 - β') 1) from by
      ext y; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_Ico,
        Function.iterate_succ_apply]
      have hfl_lo (hy0 : 0 ≤ y) (hyb : y < 1 - β') : ⌊y - α⌋ = ⌊-α⌋ :=
        Int.floor_eq_iff.mpr ⟨by linarith [Int.floor_le (-α)], by linarith⟩
      have hfl_hi (hyb : 1 - β' ≤ y) (hy1 : y < 1) : ⌊y - α⌋ = ⌊-α⌋ + 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      constructor
      · rintro ⟨⟨hy0, hy1⟩, hmem⟩; rw [origamiEdgeInv_def] at hmem; dsimp only at hmem
        have hfrI : Int.fract (y + (-α)) ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        by_cases hyb : y < 1 - β'
        · exact Or.inl ⟨⟨⟨hfrI, by rwa [hfl_lo hy0 hyb, sub_eq_add_neg] at hmem⟩, hy0, hy1⟩,
            hy0, hyb⟩
        · push Not at hyb
          exact Or.inr ⟨⟨⟨hfrI, by rwa [hfl_hi hyb hy1, sub_eq_add_neg] at hmem⟩, hy0, hy1⟩,
            hyb, hy1⟩
      · rintro (⟨⟨⟨_, hmem⟩, hy0, hy1⟩, _, hyb⟩ | ⟨⟨⟨_, hmem⟩, hy0, hy1⟩, hyb, _⟩) <;>
          refine ⟨⟨hy0, hy1⟩, ?_⟩ <;> rw [origamiEdgeInv_def] <;> dsimp only
        · rwa [hfl_lo hy0 hyb, sub_eq_add_neg]
        · rwa [hfl_hi hyb hy1, sub_eq_add_neg]]
    exact ((preimage_fract_add_isFiniteIntervalUnion (ih c_lo)).inter
      (IsFiniteIntervalUnion.single ordConnected_Ico fun _ h ↦ ⟨h.1, by linarith [h.2, hβ0]⟩)).union
      ((preimage_fract_add_isFiniteIntervalUnion (ih c_hi)).inter
      (IsFiniteIntervalUnion.single ordConnected_Ico fun _ h ↦ ⟨by linarith [h.1, hβ1], h.2⟩))

private lemma origamiEdgeInv_iterate_piece {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (m : ℕ)
    (c₀ c₁ : Sq) {S : Set ℝ} (hS : IsFiniteIntervalUnion S) :
    IsFiniteIntervalUnion ({ y ∈ Ico (0 : ℝ) 1 |
      (origamiEdgeInv P.origami α)^[m] (c₀, y) ∈ ({c₁} : Set _) ×ˢ S }) := by
  classical
  rcases (isFiniteIntervalUnion_def S).mp hS with ⟨n, I, hI, rfl⟩
  rw [show { y ∈ Ico (0 : ℝ) 1 |
        (origamiEdgeInv P.origami α)^[m] (c₀, y) ∈ ({c₁} : Set _) ×ˢ ⋃ k : Fin n, I k } =
      ⋃ k ∈ (Finset.univ : Finset (Fin n)), { y ∈ Ico (0 : ℝ) 1 |
        (origamiEdgeInv P.origami α)^[m] (c₀, y) ∈ ({c₁} : Set _) ×ˢ I k } from by
      ext y; simp [mem_iUnion]]
  exact IsFiniteIntervalUnion.biUnion_finset _ fun k _ ↦
    origamiEdgeInv_iterate_piece_ordConnected P α m c₀ c₁ (hI k).1 (hI k).2

private lemma preimage_fibers_helper {Sq : Type*} [Finite Sq] {P : DissipativeSystem Sq}
    (T : Sq × ℝ → Sq × ℝ)
    (hT : ∀ c₀ c₁ {S : Set ℝ}, IsFiniteIntervalUnion S →
      IsFiniteIntervalUnion ({ y ∈ Ico (0 : ℝ) 1 | T (c₀, y) ∈ ({c₁} : Set _) ×ˢ S }))
    {S : Set (Sq × ℝ)} (hS : HasFiniteIntervalUnionFibers P S) :
    HasFiniteIntervalUnionFibers P (T ⁻¹' S ∩ (univ ×ˢ Ico 0 1)) := by
  classical
  let _ : Fintype Sq := Fintype.ofFinite Sq
  intro c₀
  rw [show Prod.mk c₀ ⁻¹' (T ⁻¹' S ∩ (univ ×ˢ Ico 0 1)) =
      ⋃ c₁ ∈ (Finset.univ : Finset Sq),
        { y ∈ Ico (0 : ℝ) 1 | T (c₀, y) ∈ ({c₁} : Set _) ×ˢ (Prod.mk c₁ ⁻¹' S) } from by
      ext y; simp [and_comm]]
  exact IsFiniteIntervalUnion.biUnion_finset _ fun c₁ _ ↦
    hT c₀ c₁ ((hasFiniteIntervalUnionFibers_def P S).mp hS c₁)

lemma HasFiniteIntervalUnionFibers.preimage_origamiEdgeMap {Sq : Type*} [Finite Sq]
    {P : DissipativeSystem Sq} (α : ℝ) (m : ℕ) {S : Set (Sq × ℝ)}
    (hS : HasFiniteIntervalUnionFibers P S) :
    HasFiniteIntervalUnionFibers P
      ((origamiEdgeMap P.origami α)^[m] ⁻¹' S ∩ (univ ×ˢ Ico 0 1)) :=
  preimage_fibers_helper _ (fun c₀ c₁ _ h ↦ origamiEdgeMap_iterate_piece P α m c₀ c₁ h) hS

lemma HasFiniteIntervalUnionFibers.preimage_origamiEdgeInv {Sq : Type*} [Finite Sq]
    {P : DissipativeSystem Sq} (α : ℝ) (m : ℕ) {S : Set (Sq × ℝ)}
    (hS : HasFiniteIntervalUnionFibers P S) :
    HasFiniteIntervalUnionFibers P
      ((origamiEdgeInv P.origami α)^[m] ⁻¹' S ∩ (univ ×ˢ Ico 0 1)) :=
  preimage_fibers_helper _ (fun c₀ c₁ _ h ↦ origamiEdgeInv_iterate_piece P α m c₀ c₁ h) hS

private lemma iterate_inv_pair {Sq : Type*} (f g : Sq × ℝ → Sq × ℝ)
    (hfg : ∀ {p : Sq × ℝ}, p.2 ∈ Ico 0 1 → f (g p) = p)
    (hgsnd : ∀ p : Sq × ℝ, (g p).2 ∈ Ico 0 1) :
    ∀ k : ℕ, ∀ {p : Sq × ℝ}, p.2 ∈ Ico 0 1 → f^[k] (g^[k] p) = p
  | 0, _, _ => rfl
  | k + 1, p, hp => by
    rw [Function.iterate_succ_apply f k, Function.iterate_succ_apply' g k,
      hfg (p := g^[k] p) (Nat.casesOn k hp fun j ↦ by
        rw [Function.iterate_succ_apply']; exact hgsnd _),
      iterate_inv_pair f g hfg hgsnd k hp]

lemma origamiEdgeInv_iterate_origamiEdgeMap_iterate {Sq : Type*}
    (O : Dynamics.Origami Sq) (α : ℝ) (k : ℕ) {p : Sq × ℝ} (hp : p.2 ∈ Ico 0 1) :
    (origamiEdgeInv O α)^[k] ((origamiEdgeMap O α)^[k] p) = p :=
  iterate_inv_pair _ _ (origamiEdgeInv_origamiEdgeMap O α) (origamiEdgeMap_snd_mem_Ico O α) k hp

lemma origamiEdgeMap_iterate_origamiEdgeInv_iterate {Sq : Type*}
    (O : Dynamics.Origami Sq) (α : ℝ) (k : ℕ) {p : Sq × ℝ} (hp : p.2 ∈ Ico 0 1) :
    (origamiEdgeMap O α)^[k] ((origamiEdgeInv O α)^[k] p) = p :=
  iterate_inv_pair _ _ (origamiEdgeMap_origamiEdgeInv O α) (origamiEdgeInv_snd_mem_Ico O α) k hp

lemma image_origamiEdgeMap_iterate_eq {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (k : ℕ)
    {S : Set (Sq × ℝ)} (hS : S ⊆ univ ×ˢ Ico 0 1) :
    (origamiEdgeMap P.origami α)^[k] '' S =
      (origamiEdgeInv P.origami α)^[k] ⁻¹' S ∩ (univ ×ˢ Ico 0 1) := by
  ext r; simp only [mem_image, mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and]
  refine ⟨fun ⟨q, hqS, hrq⟩ ↦ ?_, fun ⟨hqS, hrI⟩ ↦ ⟨_, hqS,
    origamiEdgeMap_iterate_origamiEdgeInv_iterate P.origami α k hrI⟩⟩
  rw [← hrq]
  have hrI : ((origamiEdgeMap P.origami α)^[k] q).2 ∈ Ico 0 1 := Nat.casesOn k (hS hqS).2
    fun j ↦ by rw [Function.iterate_succ_apply']; exact origamiEdgeMap_snd_mem_Ico P.origami α _
  exact ⟨by rwa [origamiEdgeInv_iterate_origamiEdgeMap_iterate P.origami α k (hS hqS).2], hrI⟩

private lemma hasFiniteIntervalUnionFibers_returnLevelSet {Sq : Type*} (P : DissipativeSystem Sq)
    (T : Sq × ℝ → Sq × ℝ)
    (hpre : ∀ m, HasFiniteIntervalUnionFibers P (T^[m] ⁻¹' edgeSetAB P ∩ (univ ×ˢ Ico 0 1)))
    (n : ℕ) : HasFiniteIntervalUnionFibers P (returnLevelSet T (edgeSetAB P) n) := by
  cases n with
  | zero =>
    have hz : returnLevelSet T (edgeSetAB P) 0 = ∅ := by
      ext p; simp [mem_returnLevelSet_iff]
    rw [hz]
    exact HasFiniteIntervalUnionFibers.empty P
  | succ k =>
    have hpiece (m : ℕ) : HasFiniteIntervalUnionFibers P (edgeSetAB P ∩ T^[m] ⁻¹' edgeSetAB P) := by
      rw [show edgeSetAB P ∩ T^[m] ⁻¹' edgeSetAB P =
          edgeSetAB P ∩ (T^[m] ⁻¹' edgeSetAB P ∩ (univ ×ˢ Ico 0 1)) from by
        ext p; simp only [mem_inter_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, edgeSetAB_subset_Ico P h1⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩]
      exact (hasFiniteIntervalUnionFibers_edgeSetAB P).inter (hpre m)
    have hset : returnLevelSet T (edgeSetAB P) (k + 1) =
        (edgeSetAB P ∩ T^[k + 1] ⁻¹' edgeSetAB P) \
          ⋃ m ∈ Finset.Ico 1 (k + 1), (edgeSetAB P ∩ T^[m] ⁻¹' edgeSetAB P) := by
      ext p
      simp only [mem_returnLevelSet_iff, Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_iUnion,
        Finset.mem_Ico, not_exists, not_and]
      refine ⟨fun ⟨_, h1, h2, hno⟩ ↦ ⟨⟨h1, h2⟩, fun m hm _ ↦ hno m hm.1 hm.2⟩,
        fun ⟨⟨h1, h2⟩, hno⟩ ↦ ⟨Nat.succ_pos k, h1, h2, fun m hm1 hmk hm ↦ hno m ⟨hm1, hmk⟩ h1 hm⟩⟩
    rw [hset]
    exact (hpiece (k + 1)).sdiff (HasFiniteIntervalUnionFibers.biUnion_finset (Finset.Ico 1 (k + 1))
      fun m _ ↦ hpiece m)

lemma hasFiniteIntervalUnionFibers_returnLevelSet_map {Sq : Type*} [Finite Sq]
    (P : DissipativeSystem Sq) (α : ℝ) (n : ℕ) :
    HasFiniteIntervalUnionFibers P
      (returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) n) :=
  hasFiniteIntervalUnionFibers_returnLevelSet P _
    (fun m ↦ (hasFiniteIntervalUnionFibers_edgeSetAB P).preimage_origamiEdgeMap α m) n

lemma hasFiniteIntervalUnionFibers_returnLevelSet_inv {Sq : Type*} [Finite Sq]
    (P : DissipativeSystem Sq) (α : ℝ) (n : ℕ) :
    HasFiniteIntervalUnionFibers P
      (returnLevelSet (origamiEdgeInv P.origami α) (edgeSetAB P) n) :=
  hasFiniteIntervalUnionFibers_returnLevelSet P _
    (fun m ↦ (hasFiniteIntervalUnionFibers_edgeSetAB P).preimage_origamiEdgeInv α m) n

/-- Inverse of `inducedAB P α` on `edgeSetAB P`, given by `inducedMap (origamiEdgeInv P.origami α)`.
-/
noncomputable def inducedABInv {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) :
    Sq × ℝ → Sq × ℝ :=
  inducedMap (origamiEdgeInv P.origami α) (edgeSetAB P)

lemma inducedABInv_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (q : Sq × ℝ) :
    inducedABInv P α q =
      (origamiEdgeInv P.origami α)^[
        firstReturnTime (origamiEdgeInv P.origami α) (edgeSetAB P) q] q := by rfl

lemma inducedAB_inducedABInv {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ q ∈ edgeSetAB P,
      1 ≤ firstReturnTime (origamiEdgeInv P.origami α) (edgeSetAB P) q ∧
      firstReturnTime (origamiEdgeInv P.origami α) (edgeSetAB P) q ≤ N₀ ∧
      inducedABInv P α q ∈ edgeSetAB P ∧ inducedAB P α (inducedABInv P α q) = q := by
  obtain ⟨N₀, hN₀, _, hinv⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
  refine ⟨N₀, hN₀, fun q hq ↦ ?_⟩
  have hqI := (edgeSetAB_subset_Ico P hq).2
  obtain ⟨m, hm1, hmN₀, hhit⟩ := hinv q hqI
  have hsInf := Nat.sInf_mem (⟨m, hm1, hhit⟩ :
    { k : ℕ | 1 ≤ k ∧ (origamiEdgeInv P.origami α)^[k] q ∈ edgeSetAB P }.Nonempty)
  let k := firstReturnTime (origamiEdgeInv P.origami α) (edgeSetAB P) q
  have hk1 : 1 ≤ k := hsInf.1
  have hsub_eq (j : ℕ) (hjk : j ≤ k) :
      (origamiEdgeMap P.origami α)^[j] (inducedABInv P α q) =
        (origamiEdgeInv P.origami α)^[k - j] q := by
    rw [inducedABInv_def, show (origamiEdgeInv P.origami α)^[k] q =
        (origamiEdgeInv P.origami α)^[j] ((origamiEdgeInv P.origami α)^[k - j] q) from by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hjk]]
    exact origamiEdgeMap_iterate_origamiEdgeInv_iterate P.origami α j
      (Nat.casesOn (k - j) hqI fun r ↦ by
        rw [Function.iterate_succ_apply']; exact origamiEdgeInv_snd_mem_Ico _ _ _)
  have hk_hit : (origamiEdgeMap P.origami α)^[k] (inducedABInv P α q) = q := by
    rw [hsub_eq k le_rfl, Nat.sub_self, Function.iterate_zero_apply]
  have hfr_eq :
      firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) (inducedABInv P α q) = k := by
    refine le_antisymm (Nat.sInf_le ⟨hk1, hk_hit.symm ▸ hq⟩) ?_
    by_contra! hlt
    have hmem := Nat.sInf_mem (⟨k, hk1, hk_hit.symm ▸ hq⟩ :
      { n : ℕ | 1 ≤ n ∧
        (origamiEdgeMap P.origami α)^[n] (inducedABInv P α q) ∈ edgeSetAB P }.Nonempty)
    have hfr_pos : 1 ≤ firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P)
        (inducedABInv P α q) := hmem.1
    change _ ∧ (origamiEdgeMap P.origami α)^[
      firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) (inducedABInv P α q)]
        (inducedABInv P α q) ∈ edgeSetAB P at hmem
    rw [hsub_eq _ hlt.le] at hmem
    have hle : k ≤ k - firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P)
        (inducedABInv P α q) := Nat.sInf_le
      (s := { n : ℕ | 1 ≤ n ∧ (origamiEdgeInv P.origami α)^[n] q ∈ edgeSetAB P })
      ⟨by omega, hmem.2⟩
    omega
  refine ⟨hk1, (Nat.sInf_le
    (s := { n : ℕ | 1 ≤ n ∧ (origamiEdgeInv P.origami α)^[n] q ∈ edgeSetAB P })
    ⟨hm1, hhit⟩).trans hmN₀, hsInf.2, ?_⟩
  rw [inducedAB_def, hfr_eq, hk_hit]

lemma image_inducedAB_eq_biUnion {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) {E : Set (Sq × ℝ)}
    (hE : E ⊆ edgeSetAB P) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ (inducedAB P α) '' E = ⋃ n ∈ Finset.Icc 1 N₀,
      returnLevelSet (origamiEdgeInv P.origami α) (edgeSetAB P) n ∩
        ((origamiEdgeInv P.origami α)^[n] ⁻¹' E ∩ (univ ×ˢ Ico 0 1)) := by
  obtain ⟨N₀, hN₀, hinv⟩ := inducedAB_inducedABInv P hα0 hα hne
  have hbij := bijOn_inducedAB P hα0 hα hne
  refine ⟨N₀, hN₀, ?_⟩
  ext q; simp only [mem_image, mem_iUnion, Finset.mem_Icc, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨p, hpE, rfl⟩
    have hqAB : inducedAB P α p ∈ edgeSetAB P := hbij.mapsTo (hE hpE)
    obtain ⟨hk1, hkN₀, hp'AB, hind⟩ := hinv _ hqAB
    have hp_eq : inducedABInv P α (inducedAB P α p) = p := hbij.injOn hp'AB (hE hpE) hind
    let k := firstReturnTime (origamiEdgeInv P.origami α) (edgeSetAB P) (inducedAB P α p)
    have hp'AB' : (origamiEdgeInv P.origami α)^[k] (inducedAB P α p) ∈ edgeSetAB P := by
      rw [← inducedABInv_def]; exact hp'AB
    exact ⟨k, ⟨hk1, hkN₀⟩, mem_returnLevelSet_firstReturnTime hqAB ⟨k, hk1, hp'AB'⟩,
      by rwa [← inducedABInv_def, hp_eq], edgeSetAB_subset_Ico P hqAB⟩
  · rintro ⟨n, _, hret, hpE, _⟩
    obtain ⟨_, _, _, hind⟩ := hinv q (returnLevelSet_subset n hret)
    exact ⟨(origamiEdgeInv P.origami α)^[n] q, hpE,
      by rwa [← firstReturnTime_eq_of_mem_returnLevelSet hret, ← inducedABInv_def]⟩

lemma HasFiniteIntervalUnionFibers.image_inducedAB {Sq : Type*} [Finite Sq]
    {P : DissipativeSystem Sq} {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (hne : P.openBarrierSet.Nonempty) {E : Set (Sq × ℝ)} (hE : E ⊆ edgeSetAB P)
    (hEf : HasFiniteIntervalUnionFibers P E) :
    HasFiniteIntervalUnionFibers P ((inducedAB P α) '' E) := by
  obtain ⟨N₀, _, heq⟩ := image_inducedAB_eq_biUnion P hα0 hα hne hE; rw [heq]
  exact HasFiniteIntervalUnionFibers.biUnion_finset (Finset.Icc 1 N₀) fun n _ ↦
    (hasFiniteIntervalUnionFibers_returnLevelSet_inv P α n).inter (hEf.preimage_origamiEdgeInv α n)

/-- Every iterative extension step `extStepSet P α i` is a finite union of intervals in `[0, 1)`.
-/
theorem extStepSet_isFiniteIntervalUnion {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) (i : ℕ) :
    IsFiniteIntervalUnion (extStepSet P α i) := by
  induction i with
  | zero => rw [extStepSet_zero]; exact P.barrierFiniteUnion
  | succ i ih =>
    have him := (HasFiniteIntervalUnionFibers.singleton_prod P.jumpTargetSquare ih).image_inducedAB
      hα0 hα hne fun ⟨_, _⟩ ⟨hc, hy⟩ ↦ edgeSetA_subset_edgeSetAB P
        (mem_edgeSetA_iff.mpr ⟨hc, extStepSet_subset_barrierSet P α i hy⟩)
    rw [show extStepSet P α (i + 1) = extStepSet P α i ∩
        ((Prod.mk P.jumpTargetSquare ⁻¹'
            ((inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α i))) ∪
         (Prod.mk (P.origami.σa P.barrierSquare) ⁻¹'
            ((inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α i)))) from by
      ext y; simp [mem_extStepSet_succ_iff]]
    exact ih.inter ((him P.jumpTargetSquare).union (him (P.origami.σa P.barrierSquare)))

lemma isExactSlopePolygonUnion_backwardStep_preimage {Sq : Type*} [Finite Sq]
    (P : DissipativeSystem Sq) (α : ℝ) {T : Set (Sq × ℝ)}
    (hT : HasFiniteIntervalUnionFibers P T) :
    P.IsExactSlopePolygonUnion α
      { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ T } := by
  classical
  let _ : Fintype Sq := Fintype.ofFinite Sq
  rw [show { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ T } =
      ⋃ c' ∈ (Finset.univ : Finset Sq), { p : P.SystemDomain |
        origamiBackwardStep P.origami α p.1 ∈ ({c'} : Set _) ×ˢ (Prod.mk c' ⁻¹' T) } from by
      ext p; simp]
  refine DissipativeSystem.IsExactSlopePolygonUnion.biUnion_finset _ fun c' _ ↦ ?_
  rcases (isFiniteIntervalUnion_def (Prod.mk c' ⁻¹' T)).mp
    ((hasFiniteIntervalUnionFibers_def P T).mp hT c') with ⟨n, I, hI, hIeq⟩
  rw [show { p : P.SystemDomain |
        origamiBackwardStep P.origami α p.1 ∈ ({c'} : Set _) ×ˢ (Prod.mk c' ⁻¹' T) } =
      ⋃ k ∈ (Finset.univ : Finset (Fin n)), P.slopeStrip α c' univ (I k) from by
      ext p; rw [hIeq]; simp]
  exact DissipativeSystem.IsExactSlopePolygonUnion.biUnion_finset _ fun k _ ↦
    P.isExactSlopePolygonUnion_single α c' ordConnected_univ (hI k).1

/-- For any `E` with finite-interval-union fibers, `firstReturnStrip P α E` is an exact finite
union of slope-`α` polygons. -/
theorem firstReturnStrip_isExactSlopePolygonUnion {Sq : Type*} [Finite Sq]
    (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (hne : P.openBarrierSet.Nonempty) {E : Set (Sq × ℝ)}
    (hE : HasFiniteIntervalUnionFibers P E) :
    P.IsExactSlopePolygonUnion α (firstReturnStrip P α E) := by
  obtain ⟨N₀, _, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
  let T := ⋃ n ∈ Finset.Icc 1 N₀, ⋃ k ∈ Finset.range n, (origamiEdgeMap P.origami α)^[k] ''
    ((E ∩ edgeSetAB P) ∩ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) n)
  rw [show firstReturnStrip P α E =
      { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ T } from by
    ext p; rw [mem_firstReturnStrip_iff_backward hα0.le]
    simp only [mem_ofPred_eq, T, mem_iUnion, Finset.mem_Icc, Finset.mem_range, mem_image,
      mem_inter_iff]
    constructor
    · rintro ⟨q, hq, k, hk_lt, hback⟩
      have hret := hfwd q (edgeSetAB_subset_Ico P hq.2).2
      let n := firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q
      exact ⟨n, ⟨hret.1, hret.2.1⟩, k, hk_lt, q,
        ⟨hq, mem_returnLevelSet_firstReturnTime hq.2 ⟨n, hret.1, hret.2.2⟩⟩, hback.symm⟩
    · rintro ⟨n, _, k, hk_lt, q, ⟨hq, hret⟩, hback⟩
      exact ⟨q, hq, k, (firstReturnTime_eq_of_mem_returnLevelSet hret).symm ▸ hk_lt, hback.symm⟩]
  refine isExactSlopePolygonUnion_backwardStep_preimage P α
    (HasFiniteIntervalUnionFibers.biUnion_finset (Finset.Icc 1 N₀) fun n _ ↦
      HasFiniteIntervalUnionFibers.biUnion_finset (Finset.range n) fun k _ ↦ ?_)
  rw [image_origamiEdgeMap_iterate_eq P α k
    (inter_subset_left.trans (inter_subset_right.trans (edgeSetAB_subset_Ico P)))]
  exact ((hE.inter (hasFiniteIntervalUnionFibers_edgeSetAB P)).inter
    (hasFiniteIntervalUnionFibers_returnLevelSet_map P α n)).preimage_origamiEdgeInv α k

theorem firstReturnStrip_isSlopePolygonUnion {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (hne : P.openBarrierSet.Nonempty) {E : Set (Sq × ℝ)}
    (hE : HasFiniteIntervalUnionFibers P E) :
    P.IsSlopePolygonUnion α (firstReturnStrip P α E) :=
  (firstReturnStrip_isExactSlopePolygonUnion P hα0 hα hne hE).isSlopePolygonUnion

end FiniteIntervalFibersAndPolygonality

section CaseBalanceAndInfInvariantFlow

lemma measurable_nat_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℕ → α → β} (hf : ∀ k, Measurable (f k)) {n : α → ℕ} (hn : Measurable n) :
    Measurable fun x ↦ f (n x) x := fun U hU ↦ by
  rw [show (fun x ↦ f (n x) x) ⁻¹' U = ⋃ k : ℕ, n ⁻¹' {k} ∩ f k ⁻¹' U from by ext x; simp]
  exact MeasurableSet.iUnion fun k ↦ (hn (measurableSet_singleton k)).inter (hU.preimage (hf k))

/-- Vertical `y`-coordinate projection `y(H) = Prod.snd '' H`. -/
def yCoord {Sq : Type*} (H : Set (Sq × ℝ)) : Set ℝ := Prod.snd '' H

lemma yCoord_def {Sq : Type*} (H : Set (Sq × ℝ)) : yCoord H = Prod.snd '' H := by rfl

@[simp]
lemma mem_yCoord_iff {Sq : Type*} {H : Set (Sq × ℝ)} {y : ℝ} :
    y ∈ yCoord H ↔ ∃ c : Sq, (c, y) ∈ H := by simp [yCoord_def]

lemma yCoord_inter_edgeSetA_eq {Sq : Type*} (P : DissipativeSystem Sq) {S : Set (Sq × ℝ)}
    (hS : S ⊆ edgeSetAB P) : yCoord (S ∩ edgeSetA P) = Prod.mk P.jumpTargetSquare ⁻¹' S := by
  ext y; simp only [mem_yCoord_iff, mem_inter_iff, mem_edgeSetA_iff, mem_preimage]
  exact ⟨fun ⟨_, hS', hc, _⟩ ↦ hc ▸ hS',
    fun hS' ↦ ⟨P.jumpTargetSquare, hS', rfl, (mem_edgeSetAB_iff.mp (hS hS')).2⟩⟩

lemma yCoord_inter_edgeSetB_eq {Sq : Type*} (P : DissipativeSystem Sq) {S : Set (Sq × ℝ)}
    (hS : S ⊆ edgeSetAB P) :
    yCoord (S ∩ edgeSetB P) = Prod.mk (P.origami.σa P.barrierSquare) ⁻¹' S := by
  ext y; simp only [mem_yCoord_iff, mem_inter_iff, mem_edgeSetB_iff, mem_preimage]
  exact ⟨fun ⟨_, hS', hc, _⟩ ↦ hc ▸ hS',
    fun hS' ↦ ⟨P.origami.σa P.barrierSquare, hS', rfl, (mem_edgeSetAB_iff.mp (hS hS')).2⟩⟩

lemma count_prod_singleton_prod {Sq : Type*} [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (_P : DissipativeSystem Sq) (c : Sq) {B : Set ℝ} :
    (Measure.count.prod volume) ({c} ×ˢ B) = volume B := by
  rw [Measure.prod_prod, Measure.count_singleton, one_mul]

lemma count_prod_inter_edgeSetA {Sq : Type*} [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (P : DissipativeSystem Sq) {S : Set (Sq × ℝ)} (hS : S ⊆ edgeSetAB P) :
    (Measure.count.prod volume) (S ∩ edgeSetA P) = volume (yCoord (S ∩ edgeSetA P)) := by
  conv_lhs =>
    rw [show S ∩ edgeSetA P = {P.jumpTargetSquare} ×ˢ yCoord (S ∩ edgeSetA P) from by
      ext ⟨c, y⟩; simp only [mem_inter_iff, mem_edgeSetA_iff, mem_prod, mem_singleton_iff,
        yCoord_inter_edgeSetA_eq P hS, mem_preimage]
      exact ⟨fun ⟨hS', hc, _⟩ ↦ ⟨hc, hc ▸ hS'⟩,
        fun ⟨hc, hS'⟩ ↦ ⟨hc ▸ hS', hc, (mem_edgeSetAB_iff.mp (hS hS')).2⟩⟩]
  rw [count_prod_singleton_prod P]

lemma count_prod_inter_edgeSetB {Sq : Type*} [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (P : DissipativeSystem Sq) {S : Set (Sq × ℝ)} (hS : S ⊆ edgeSetAB P) :
    (Measure.count.prod volume) (S ∩ edgeSetB P) = volume (yCoord (S ∩ edgeSetB P)) := by
  conv_lhs =>
    rw [show S ∩ edgeSetB P = {P.origami.σa P.barrierSquare} ×ˢ yCoord (S ∩ edgeSetB P) from by
      ext ⟨c, y⟩; simp only [mem_inter_iff, mem_edgeSetB_iff, mem_prod, mem_singleton_iff,
        yCoord_inter_edgeSetB_eq P hS, mem_preimage]
      exact ⟨fun ⟨hS', hc, _⟩ ↦ ⟨hc, hc ▸ hS'⟩,
        fun ⟨hc, hS'⟩ ↦ ⟨hc ▸ hS', hc, (mem_edgeSetAB_iff.mp (hS hS')).2⟩⟩]
  rw [count_prod_singleton_prod P]

lemma measurable_origamiEdgeInv {Sq : Type*} [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] [Countable Sq] (O : Dynamics.Origami Sq) (α : ℝ) :
    Measurable (origamiEdgeInv O α) := by
  have hg : Measurable fun p : Sq × ℝ ↦ (O.σa⁻¹ p.1, (1 : ℝ), p.2) :=
    ((measurable_of_countable ⇑O.σa⁻¹).comp measurable_fst).prodMk
      (measurable_const.prodMk measurable_snd)
  have hfn : origamiEdgeInv O α =
      origamiBackwardStep ⟨1, O.σb⟩ α ∘ fun p : Sq × ℝ ↦ (O.σa⁻¹ p.1, (1 : ℝ), p.2) := by
    ext p <;> rw [Function.comp_apply, origamiBackwardStep_def, origamiEdgeInv_def] <;> simp
  exact hfn ▸ (measurable_origamiBackwardStep ⟨1, O.σb⟩ α).comp hg

lemma measurableSet_image_inducedAB {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty)
    {E : Set (Sq × ℝ)} (hEm : MeasurableSet E) (hE : E ⊆ edgeSetAB P) :
    MeasurableSet ((inducedAB P α) '' E) := by
  obtain ⟨N₀, _, heq⟩ := image_inducedAB_eq_biUnion P hα0 hα hne hE; rw [heq]
  exact MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦
    (measurableSet_returnLevelSet (measurable_origamiEdgeInv P.origami α)
      (measurableSet_edgeSetAB P) n).inter
      ((hEm.preimage ((measurable_origamiEdgeInv P.origami α).iterate n)).inter
        (MeasurableSet.univ.prod measurableSet_Ico))

lemma volume_diff_eq_zero_of_subset_ae_eq {A B : Set ℝ} (hAB : A ⊆ B)
    (hae : A =ᵐ[volume] B) : volume (B \ A) = 0 := by
  rw [show B \ A = symmDiff A B from by
    ext y; exact ⟨Or.inr, fun h ↦ h.elim (fun h1 ↦ (h1.2 (hAB h1.1)).elim) id⟩]
  exact measure_symmDiff_eq_zero_iff.mpr hae

private lemma ae_eq_of_subset_diff_null {A B : Set ℝ} (hAB : A ⊆ B)
    (h0 : volume (B \ A) = 0) : A =ᵐ[volume] B :=
  measure_symmDiff_eq_zero_iff.mp <| by
    rwa [show symmDiff A B = B \ A from by
      ext y; exact ⟨fun h ↦ h.elim (fun h1 ↦ (h1.2 (hAB h1.1)).elim) id, Or.inr⟩]

private lemma extStepSet_succ_diff_null {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) {i : ℕ}
    (h0 : volume (extStepSet P α i \ extStepSet P α (i + 1)) = 0) :
    volume (extStepSet P α (i + 1) \ extStepSet P α (i + 2)) = 0 := by
  let _ : MeasurableSpace Sq := ⊤
  have : DiscreteMeasurableSpace Sq := ⟨fun _ ↦ trivial⟩
  have hbij := bijOn_inducedAB P hα0 hα hne
  let E_i : Set (Sq × ℝ) := {P.jumpTargetSquare} ×ˢ extStepSet P α i
  let E_s : Set (Sq × ℝ) := {P.jumpTargetSquare} ×ˢ extStepSet P α (i + 1)
  have hEs_sub : E_s ⊆ E_i := Set.prod_mono Subset.rfl (extStepSet_succ_subset P α i)
  have hEi_subAB : E_i ⊆ edgeSetAB P := fun ⟨_, _⟩ ⟨hc, hy⟩ ↦
    edgeSetA_subset_edgeSetAB P (mem_edgeSetA_iff.mpr ⟨hc, extStepSet_subset_barrierSet P α i hy⟩)
  have hEs_subAB : E_s ⊆ edgeSetAB P := hEs_sub.trans hEi_subAB
  have him_diff : ((inducedAB P α) '' E_i) \ ((inducedAB P α) '' E_s) =
      (inducedAB P α) '' (E_i \ E_s) := by
    ext q; simp only [Set.mem_sdiff, mem_image]
    exact ⟨fun ⟨⟨p, hpE, hpq⟩, hnot⟩ ↦ ⟨p, ⟨hpE, fun hpS ↦ hnot ⟨p, hpS, hpq⟩⟩, hpq⟩,
      fun ⟨p, ⟨hpE, hpS⟩, hpq⟩ ↦ ⟨⟨p, hpE, hpq⟩, fun ⟨p', hp'S, hp'q⟩ ↦
        hpS ((hbij.injOn (hEs_subAB hp'S) (hEi_subAB hpE) (hp'q.trans hpq.symm)) ▸ hp'S)⟩⟩
  have hdiff_m : MeasurableSet (E_i \ E_s) :=
    ((measurableSet_singleton _).prod
      (extStepSet_isFiniteIntervalUnion P hα0 hα hne i).measurableSet).diff
      ((measurableSet_singleton _).prod
        (extStepSet_isFiniteIntervalUnion P hα0 hα hne (i + 1)).measurableSet)
  have hdiff_null :
      (Measure.count.prod volume) (((inducedAB P α) '' E_i) \ ((inducedAB P α) '' E_s)) = 0 := by
    rw [him_diff, measure_image_inducedAB P hα0 hα hne hdiff_m (Set.sdiff_subset.trans hEi_subAB),
      show E_i \ E_s = {P.jumpTargetSquare} ×ˢ (extStepSet P α i \ extStepSet P α (i + 1)) from by
        ext ⟨c, y⟩; simp only [Set.mem_sdiff, E_i, E_s, mem_prod, mem_singleton_iff]; tauto,
      count_prod_singleton_prod P, h0]
  have hpre_null (c : Sq) :
      volume (Prod.mk c ⁻¹' (((inducedAB P α) '' E_i) \ ((inducedAB P α) '' E_s))) = 0 := by
    rw [← count_prod_singleton_prod P c]
    exact measure_mono_null (fun ⟨_, y⟩ ⟨hc, hy⟩ ↦ by rcases hc; exact hy) hdiff_null
  refine measure_mono_null (fun y ⟨hy1, hnot⟩ ↦ ?_)
    (measure_union_null (measure_union_null h0 (hpre_null P.jumpTargetSquare))
      (hpre_null (P.origami.σa P.barrierSquare)))
  rcases mem_extStepSet_succ_iff.mp hy1 with ⟨hyi, hA | hB⟩ <;>
    by_cases hys : y ∈ extStepSet P α (i + 1)
  · exact Or.inl (Or.inr ⟨hA, fun h ↦ hnot (mem_extStepSet_succ_iff.mpr ⟨hys, Or.inl h⟩)⟩)
  · exact Or.inl (Or.inl ⟨hyi, hys⟩)
  · exact Or.inr ⟨hB, fun h ↦ hnot (mem_extStepSet_succ_iff.mpr ⟨hys, Or.inr h⟩)⟩
  · exact Or.inl (Or.inl ⟨hyi, hys⟩)

lemma extInfSet_ae_eq_of_step_ae_eq {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) (N : ℕ)
    (hN : extStepSet P α N =ᵐ[volume] extStepSet P α (N + 1)) :
    (∀ k : ℕ, extStepSet P α (N + k) =ᵐ[volume] extStepSet P α N) ∧
      extInfSet P α =ᵐ[volume] extStepSet P α N := by
  have hstep : ∀ k : ℕ, volume (extStepSet P α (N + k) \ extStepSet P α (N + k + 1)) = 0 := by
    intro k; induction k with
    | zero =>
      exact volume_diff_eq_zero_of_subset_ae_eq (extStepSet_succ_subset P α N) hN.symm
    | succ k ih => exact extStepSet_succ_diff_null P hα0 hα hne ih
  have hdiffN : ∀ k : ℕ, volume (extStepSet P α N \ extStepSet P α (N + k)) = 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      exact measure_mono_null (fun y ⟨hN, hnot⟩ ↦ by
        by_cases hk : y ∈ extStepSet P α (N + k)
        exacts [Or.inr ⟨hk, hnot⟩, Or.inl ⟨hN, hk⟩]) (measure_union_null ih (hstep k))
  refine ⟨fun k ↦ ae_eq_of_subset_diff_null (extStepSet_antitone P α (Nat.le_add_right N k))
      (hdiffN k), ae_eq_of_subset_diff_null (extInfSet_subset_extStepSet P α N) ?_⟩
  rw [show extStepSet P α N \ extInfSet P α =
      ⋃ k : ℕ, (extStepSet P α N \ extStepSet P α (N + k)) from by
    ext y; simp only [Set.mem_sdiff, mem_extInfSet_iff, mem_iUnion, not_forall]
    exact ⟨fun ⟨hN, i, hi⟩ ↦
        ⟨i, hN, fun hNi ↦ hi (extStepSet_antitone P α (Nat.le_add_left i N) hNi)⟩,
      fun ⟨k, hN, hk⟩ ↦ ⟨hN, N + k, hk⟩⟩]
  exact measure_iUnion_null hdiffN

/-- Equation (5.13) and Case 1 stabilization: when `T*(A) ∩ A` and `T*(A) ∩ B` have
disjoint `y`-coordinates up to measure `0`, every `extStepSet P α i` equals `P.barrierSet` a.e.,
and hence `extInfSet P α =ᵐ[volume] P.barrierSet`. -/
theorem case1_extStepSet_ae_eq {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty)
    (hbal : volume (yCoord ((inducedAB P α) '' edgeSetA P ∩ edgeSetA P) ∩
      yCoord ((inducedAB P α) '' edgeSetA P ∩ edgeSetB P)) = 0) :
    (∀ i : ℕ, extStepSet P α i =ᵐ[volume] P.barrierSet) ∧
      extInfSet P α =ᵐ[volume] P.barrierSet := by
  let _ : MeasurableSpace Sq := ⊤
  have : DiscreteMeasurableSpace Sq := ⟨fun _ ↦ trivial⟩
  have hbij := bijOn_inducedAB P hα0 hα hne
  let im₀ := (inducedAB P α) '' edgeSetA P
  have him_sub : im₀ ⊆ edgeSetAB P :=
    (image_mono (edgeSetA_subset_edgeSetAB P)).trans hbij.mapsTo.image_subset
  let Y_A := yCoord (im₀ ∩ edgeSetA P); let Y_B := yCoord (im₀ ∩ edgeSetB P)
  have him₀_m : MeasurableSet im₀ := measurableSet_image_inducedAB P hα0 hα hne
    (measurableSet_edgeSetA P) (edgeSetA_subset_edgeSetAB P)
  have hA1_eq : extStepSet P α 1 = Y_A ∪ Y_B := by
    ext y; simp only [mem_extStepSet_succ_iff, extStepSet_zero, mem_union,
      yCoord_inter_edgeSetA_eq P him_sub, yCoord_inter_edgeSetB_eq P him_sub, mem_preimage,
      Y_A, Y_B, im₀, edgeSetA_def]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rcases h with h | h <;>
      exact (mem_edgeSetAB_iff.mp (him_sub (by simpa [im₀, edgeSetA_def] using h))).2, h⟩⟩
  have hYB_m : MeasurableSet Y_B := by
    dsimp only [Y_B]; rw [yCoord_inter_edgeSetB_eq P him_sub]; exact measurable_prodMk_left him₀_m
  have him_meas : volume (Y_A ∪ Y_B) = volume P.barrierSet := by
    have h1 := measure_union_add_inter (μ := volume) Y_A hYB_m
    rw [show Y_A ∩ Y_B = _ from rfl, hbal, add_zero] at h1
    rw [h1, ← count_prod_inter_edgeSetA P him_sub, ← count_prod_inter_edgeSetB P him_sub,
      ← measure_union (Disjoint.mono inter_subset_right inter_subset_right
        (disjoint_edgeSetA_edgeSetB P)) (him₀_m.inter (measurableSet_edgeSetB P)),
      show (im₀ ∩ edgeSetA P) ∪ (im₀ ∩ edgeSetB P) = im₀ from by
        rw [← inter_union_distrib_left, ← edgeSetAB_def, inter_eq_left.mpr him_sub],
      show im₀ = (inducedAB P α) '' edgeSetA P from rfl,
      measure_image_inducedAB P hα0 hα hne (measurableSet_edgeSetA P)
        (edgeSetA_subset_edgeSetAB P), edgeSetA_def, count_prod_singleton_prod P]
  have h1_ae : extStepSet P α 1 =ᵐ[volume] P.barrierSet := by
    have hfin : volume P.barrierSet ≠ ⊤ :=
      (measure_mono P.barrierFiniteUnion.subset_Ico).trans_lt
        (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top) |>.ne
    exact ae_eq_of_subset_of_measure_ge (extStepSet_subset_barrierSet P α 1)
      (by rw [hA1_eq, him_meas])
      (extStepSet_isFiniteIntervalUnion P hα0 hα hne 1).measurableSet.nullMeasurableSet hfin
  obtain ⟨hstep, hinf⟩ := extInfSet_ae_eq_of_step_ae_eq P hα0 hα hne 0
    ((extStepSet_zero P α).symm ▸ h1_ae.symm)
  exact ⟨fun i ↦ by simpa [extStepSet_zero] using hstep i, by simpa [extStepSet_zero] using hinf⟩

/-- Left-edge limit set `{P.jumpTargetSquare} ×ˢ extInfSet P α` on `A`. -/
noncomputable def infEdgeA {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) : Set (Sq × ℝ) :=
  {P.jumpTargetSquare} ×ˢ extInfSet P α

lemma infEdgeA_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) :
    infEdgeA P α = {P.jumpTargetSquare} ×ˢ extInfSet P α := by rfl

/-- Induced image `(inducedAB P α) '' infEdgeA P α`. -/
noncomputable def infIm {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) : Set (Sq × ℝ) :=
  (inducedAB P α) '' infEdgeA P α

lemma infIm_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) :
    infIm P α = (inducedAB P α) '' infEdgeA P α := by rfl

/-- Dissipative return map on `edgeSetA`: returns `(P.jumpTargetSquare, (inducedAB P α q).2)`. -/
noncomputable def dissipativeInducedA {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (q : Sq × ℝ) : Sq × ℝ :=
  (P.jumpTargetSquare, (inducedAB P α q).2)

lemma dissipativeInducedA_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (q : Sq × ℝ) :
    dissipativeInducedA P α q = (P.jumpTargetSquare, (inducedAB P α q).2) := by rfl

/-- Limit invariant strip `firstReturnStrip P α (infEdgeA P α)` (`F(A_∞)`). -/
noncomputable def infStrip {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) : Set P.SystemDomain :=
  firstReturnStrip P α (infEdgeA P α)

lemma infStrip_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) :
    infStrip P α = firstReturnStrip P α (infEdgeA P α) := by rfl

/-- Skyscraper union on `Sq × [0, 1)` generating `infStrip P α`. -/
noncomputable def infSkyscraper {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) : Set (Sq × ℝ) :=
  ⋃ p : Σ n : ℕ, Fin (n + 1),
    (origamiEdgeMap P.origami α)^[p.2.1] ''
      (infEdgeA P α ∩ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (p.1 + 1))

lemma infSkyscraper_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) :
    infSkyscraper P α = ⋃ p : Σ n : ℕ, Fin (n + 1),
      (origamiEdgeMap P.origami α)^[p.2.1] ''
        (infEdgeA P α ∩ returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) (p.1 + 1)) := by
  have _ := P
  rfl

lemma measurableSet_extInfSet {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    MeasurableSet (extInfSet P α) := by
  rw [extInfSet_def]
  exact MeasurableSet.iInter fun i ↦ (extStepSet_isFiniteIntervalUnion P hα0 hα hne i).measurableSet

lemma measurableSet_infEdgeA {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) : MeasurableSet (infEdgeA P α) := by
  rw [infEdgeA_def]; exact (measurableSet_singleton _).prod (measurableSet_extInfSet P hα0 hα hne)

lemma infEdgeA_subset_edgeSetA {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) :
    infEdgeA P α ⊆ edgeSetA P := by
  rw [infEdgeA_def, edgeSetA_def]; exact Set.prod_mono Subset.rfl (extInfSet_subset_barrierSet P α)

private lemma infIm_eq_iInter {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    infIm P α = ⋂ i : ℕ, (inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α i) := by
  have hbij := bijOn_inducedAB P hα0 hα hne
  ext r; simp only [infIm_def, infEdgeA_def, mem_image, mem_iInter, mem_prod, mem_singleton_iff]
  refine ⟨fun ⟨q, ⟨hc, hy⟩, hqr⟩ i ↦ ⟨q, ⟨hc, extInfSet_subset_extStepSet P α i hy⟩, hqr⟩,
    fun h ↦ ?_⟩
  obtain ⟨q₀, ⟨hc₀, hy₀⟩, hq₀⟩ := h 0
  have hq₀AB : q₀ ∈ edgeSetAB P :=
    edgeSetA_subset_edgeSetAB P (mem_edgeSetA_iff.mpr ⟨hc₀, extStepSet_zero P α ▸ hy₀⟩)
  refine ⟨q₀, ⟨hc₀, mem_extInfSet_iff.mpr fun i ↦ ?_⟩, hq₀⟩
  obtain ⟨q_i, ⟨hc_i, hy_i⟩, hq_i⟩ := h i
  exact (hbij.injOn (edgeSetA_subset_edgeSetAB P (mem_edgeSetA_iff.mpr ⟨hc_i,
    extStepSet_subset_barrierSet P α i hy_i⟩)) hq₀AB (hq_i.trans hq₀.symm)) ▸ hy_i

/-- Exact fixed-point identity `A_∞ = y(T*(A_∞) ∩ A) ∪ y(T*(A_∞) ∩ B)`. -/
theorem extInfSet_eq_yCoord_union {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq) {α : ℝ}
    (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    extInfSet P α = yCoord (infIm P α ∩ edgeSetA P) ∪ yCoord (infIm P α ∩ edgeSetB P) := by
  have him_sub : infIm P α ⊆ edgeSetAB P :=
    (image_mono ((infEdgeA_subset_edgeSetA P α).trans (edgeSetA_subset_edgeSetAB P))).trans
      (bijOn_inducedAB P hα0 hα hne).mapsTo.image_subset
  ext y; rw [mem_union, yCoord_inter_edgeSetA_eq P him_sub, yCoord_inter_edgeSetB_eq P him_sub,
    mem_preimage, mem_preimage, infIm_eq_iInter P hα0 hα hne, mem_iInter, mem_iInter]
  constructor
  · intro hy
    have hyB (i : ℕ) : (P.jumpTargetSquare, y) ∈
          (inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α i) ∨
        (P.origami.σa P.barrierSquare, y) ∈
          (inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α i) :=
      (mem_extStepSet_succ_iff.mp (mem_extInfSet_iff.mp hy (i + 1))).2
    by_cases hA : ∀ i, (P.jumpTargetSquare, y) ∈
        (inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α i)
    · exact Or.inl hA
    · push Not at hA; obtain ⟨i₀, hi₀⟩ := hA; refine Or.inr fun i ↦ ?_
      have hge (j : ℕ) (hj : i₀ ≤ j) := (hyB j).resolve_left fun hmem ↦
        hi₀ (image_mono (Set.prod_mono Subset.rfl (extStepSet_antitone P α hj)) hmem)
      rcases le_or_gt i₀ i with hij | hij
      · exact hge i hij
      · exact image_mono (Set.prod_mono Subset.rfl (extStepSet_antitone P α hij.le)) (hge i₀ le_rfl)
  · intro h; rw [mem_extInfSet_iff]; intro i; induction i with
    | zero =>
      rw [extStepSet_zero]
      have h0 : (P.jumpTargetSquare, y) ∈ infIm P α ∨
          (P.origami.σa P.barrierSquare, y) ∈ infIm P α := by
        simpa [infIm_eq_iInter P hα0 hα hne] using h
      rcases h0 with h0 | h0 <;> exact (mem_edgeSetAB_iff.mp (him_sub h0)).2
    | succ i ih =>
      refine mem_extStepSet_succ_iff.mpr ⟨ih, ?_⟩
      rcases h with hA | hB; exacts [Or.inl (hA i), Or.inr (hB i)]

end CaseBalanceAndInfInvariantFlow

end Papers.arxiv_2404_00078
